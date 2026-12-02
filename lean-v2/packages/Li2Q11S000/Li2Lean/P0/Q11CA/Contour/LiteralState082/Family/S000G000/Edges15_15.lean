/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
import N3IntBridge
public import Li2Lean.P0.Q11CA.Contour.LiteralState082.S000G000.Coordinates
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
def q11EdgeS000G000082E2U : Rat := ((81279936754698802649 : Rat) / 200000029413683005000)
def q11EdgeS000G000082E2LogArgument : Rat := ((6606458968506846630844983647834249417201 : Rat) / 40000011765474067164747918625830025000000)
def q11EdgeS000G000082E2AtanArgument : Rat := ((81279936754698802649 : Rat) / 175640710000000000)
theorem q11EdgeS000G000082E2U_exact : q11EdgeS000G000082X - 2 = q11EdgeS000G000082E2U := by
  have hBridge1 : q11EdgeS000G000082X = N3.frac (481279995582064812649) (200000029413683005000) := rfl
  have hBridge2 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt3 : (200000029413683005000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (200000029413683005000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((481279995582064812649 : Int) * 1 - (2 : Int) * 200000029413683005000) * (200000029413683005000 : Int) = (81279936754698802649 : Int) * 200000029413683005000 * 1 := rfl
  have hBridge7 : (q11EdgeS000G000082X - (2 : Rat)) = N3.frac (81279936754698802649) (200000029413683005000) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS000G000082E2U = N3.frac (81279936754698802649) (200000029413683005000) := rfl
  have hInt9 : (200000029413683005000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (200000029413683005000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (81279936754698802649 : Int) * 200000029413683005000 = (81279936754698802649 : Int) * 200000029413683005000 := rfl
  have hBridge12 : (q11EdgeS000G000082X - (2 : Rat)) = q11EdgeS000G000082E2U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS000G000082E2LogArgument_exact : q11EdgeS000G000082E2U ^ 2 + q11EdgeS000G000082Y ^ 2 = q11EdgeS000G000082E2LogArgument := by
  have hBridge1 : q11EdgeS000G000082E2U = N3.frac (81279936754698802649) (200000029413683005000) := rfl
  have hInt2 : (200000029413683005000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (200000029413683005000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (40000011765474067164747918625830025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (81279936754698802649 : Int) * (81279936754698802649 : Int) * (40000011765474067164747918625830025000000 : Int) = (6606428118847837326744983647834249417201 : Int) * 200000029413683005000 * 200000029413683005000 := rfl
  have hBridge6 : (q11EdgeS000G000082E2U * q11EdgeS000G000082E2U) = N3.frac (6606428118847837326744983647834249417201) (40000011765474067164747918625830025000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G000082E2U ^ 2) = (q11EdgeS000G000082E2U * q11EdgeS000G000082E2U) := pow_two q11EdgeS000G000082E2U
  have hBridge8 : (q11EdgeS000G000082E2U ^ 2) = N3.frac (6606428118847837326744983647834249417201) (40000011765474067164747918625830025000000) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G000082Y = N3.frac (35128142000000) (40000005882736601) := rfl
  have hInt10 : (40000005882736601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (40000005882736601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1600000470618962686589916745033201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (35128142000000 : Int) * (35128142000000 : Int) * (1600000470618962686589916745033201 : Int) = (1233986360372164000000000000 : Int) * 40000005882736601 * 40000005882736601 := rfl
  have hBridge14 : (q11EdgeS000G000082Y * q11EdgeS000G000082Y) = N3.frac (1233986360372164000000000000) (1600000470618962686589916745033201) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge9).trans (N3.mul hInt10 hInt11 hInt12 hInt13)
  have hBridge15 : (q11EdgeS000G000082Y ^ 2) = (q11EdgeS000G000082Y * q11EdgeS000G000082Y) := pow_two q11EdgeS000G000082Y
  have hBridge16 : (q11EdgeS000G000082Y ^ 2) = N3.frac (1233986360372164000000000000) (1600000470618962686589916745033201) := hBridge15.trans hBridge14
  have hInt17 : (40000011765474067164747918625830025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1600000470618962686589916745033201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (40000011765474067164747918625830025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : ((6606428118847837326744983647834249417201 : Int) * 1600000470618962686589916745033201 + (1233986360372164000000000000 : Int) * 40000011765474067164747918625830025000000) * (40000011765474067164747918625830025000000 : Int) = (6606458968506846630844983647834249417201 : Int) * 40000011765474067164747918625830025000000 * 1600000470618962686589916745033201 := rfl
  have hBridge21 : ((q11EdgeS000G000082E2U ^ 2) + (q11EdgeS000G000082Y ^ 2)) = N3.frac (6606458968506846630844983647834249417201) (40000011765474067164747918625830025000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS000G000082E2LogArgument = N3.frac (6606458968506846630844983647834249417201) (40000011765474067164747918625830025000000) := rfl
  have hInt23 : (40000011765474067164747918625830025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (40000011765474067164747918625830025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (6606458968506846630844983647834249417201 : Int) * 40000011765474067164747918625830025000000 = (6606458968506846630844983647834249417201 : Int) * 40000011765474067164747918625830025000000 := rfl
  have hBridge26 : ((q11EdgeS000G000082E2U ^ 2) + (q11EdgeS000G000082Y ^ 2)) = q11EdgeS000G000082E2LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS000G000082E2AtanArgument_exact : q11EdgeS000G000082E2U / q11EdgeS000G000082Y = q11EdgeS000G000082E2AtanArgument := by
  have hBridge1 : q11EdgeS000G000082E2U = N3.frac (81279936754698802649) (200000029413683005000) := rfl
  have hBridge2 : q11EdgeS000G000082Y = N3.frac (35128142000000) (40000005882736601) := rfl
  have hInt3 : (200000029413683005000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (40000005882736601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (175640710000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (35128142000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (81279936754698802649 : Int) * 40000005882736601 * (175640710000000000 : Int) = (81279936754698802649 : Int) * 200000029413683005000 * (35128142000000 : Int) := rfl
  have hBridge8 : (q11EdgeS000G000082E2U / q11EdgeS000G000082Y) = N3.frac (81279936754698802649) (175640710000000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS000G000082E2AtanArgument = N3.frac (81279936754698802649) (175640710000000000) := rfl
  have hInt10 : (175640710000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (175640710000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (81279936754698802649 : Int) * 175640710000000000 = (81279936754698802649 : Int) * 175640710000000000 := rfl
  have hBridge13 : (q11EdgeS000G000082E2U / q11EdgeS000G000082Y) = q11EdgeS000G000082E2AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS000G000082E2LogK : Int := -3
def q11EdgeS000G000082E2LogDown : Rat := ((181596907943 : Rat) / 137438953472)
def q11EdgeS000G000082E2LogUp : Rat := ((1452775263545 : Rat) / 1099511627776)
def q11EdgeS000G000082E2LogY : Rat := ((44157954471 : Rat) / 319035861415)
theorem q11EdgeS000G000082E2LogK_exact : logRed q11EdgeS000G000082E2LogArgument = q11EdgeS000G000082E2LogK := by
  have hBridge1 : q11EdgeS000G000082E2LogArgument = N3.frac (6606458968506846630844983647834249417201) (40000011765474067164747918625830025000000) := rfl
  have hInt2 : (40000011765474067164747918625830025000000 : Nat) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.natNe0 _ rfl
  have hInt3 : (-18811477139441877003924688542550391577199 : Int) * 6606458968506846630844983647834249417201 + (3106930382605461590646705616632514370598 : Int) * 40000011765474067164747918625830025000000 = 1 := rfl
  have hBridge4 : q11EdgeS000G000082E2LogArgument.num = (6606458968506846630844983647834249417201 : Int) ∧ q11EdgeS000G000082E2LogArgument.den = (40000011765474067164747918625830025000000 : Nat) := N3.canonical hInt2 (-18811477139441877003924688542550391577199) (3106930382605461590646705616632514370598) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 132 ≤ 6606458968506846630844983647834249417201 := Nat.le_of_ble_eq_true rfl
  have hInt6 : (6606458968506846630844983647834249417201 : Nat) < 2 ^ (132 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge7 : Nat.log2 6606458968506846630844983647834249417201 = 132 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 134 ≤ 40000011765474067164747918625830025000000 := Nat.le_of_ble_eq_true rfl
  have hInt9 : (40000011765474067164747918625830025000000 : Nat) < 2 ^ (134 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge10 : Nat.log2 40000011765474067164747918625830025000000 = 134 := N3.log2 hInt8 hInt9
  have hInt11 : (-2 : Int) < 0 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1 rfl
  have hInt12 : ((2 : Int) ^ 2) = 4 := rfl
  have hBridge13 : ((2 : Rat) ^ 2) = 4 := by exact_mod_cast hInt12
  have hBridge14 : ((1 : Rat) / 4) = N3.frac (1) (4) := by simp only [N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge15 : pow2z (-2 : Int) = ((1 : Rat) / 4) := by rw [root129_pow2z_neg _ hInt11]; change 1 / (2 : Rat) ^ 2 = ((1 : Rat) / 4); rw [hBridge13]
  have hBridge16 : pow2z (-2 : Int) = ((1 : Rat) / 4) := hBridge15
  have hBridge17 : pow2z (-2 : Int) = N3.frac (1) (4) := hBridge16.trans hBridge14
  have hInt18 : (40000011765474067164747918625830025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (10000002941368516791186979656457506250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (6606458968506846630844983647834249417201 : Int) * 4 * (10000002941368516791186979656457506250000 : Int) = (6606458968506846630844983647834249417201 : Int) * 40000011765474067164747918625830025000000 * (1 : Int) := rfl
  have hBridge23 : (q11EdgeS000G000082E2LogArgument / pow2z (-2 : Int)) = N3.frac (6606458968506846630844983647834249417201) (10000002941368516791186979656457506250000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge17).trans (N3.div hInt18 hInt21 hInt19 hInt20 hInt22)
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
  have hInt40 : 0 < (10000002941368516791186979656457506250000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 10000002941368516791186979656457506249999 rfl
  have hInt41 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt42 : (6606458968506846630844983647834249417201 : Int) * 3 ≤ (4 : Int) * 10000002941368516791186979656457506250000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 20180634859953527272212967682327276748397 rfl
  have hBridge43 : (q11EdgeS000G000082E2LogArgument / pow2z (-2 : Int)) ≤ ((4 : Rat) / (3 : Rat)) := by simpa only [hBridge23, hBridge31] using N3.le hInt40 hInt41 hInt42
  have hInt44 : 0 < (10000002941368516791186979656457506250000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 10000002941368516791186979656457506249999 rfl
  have hInt45 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt46 : (6606458968506846630844983647834249417201 : Int) * 3 < (2 : Int) * 10000002941368516791186979656457506250000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 180628977216493689839008369412264248396 rfl
  have hBridge47 : (q11EdgeS000G000082E2LogArgument / pow2z (-2 : Int)) < ((2 : Rat) / (3 : Rat)) := by simpa only [hBridge23, hBridge39] using N3.lt hInt44 hInt45 hInt46
  have hInt48 : (132 : Int) - 134 = -2 := rfl
  have he : (Nat.log2 q11EdgeS000G000082E2LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS000G000082E2LogArgument.den : Int) = -2 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 6606458968506846630844983647834249417201 : Int) - (Nat.log2 40000011765474067164747918625830025000000 : Int)) = -2
    rw [hBridge7, hBridge10]
    exact hInt48
  exact root129_logRed_lower q11EdgeS000G000082E2LogArgument (-2) he hBridge43 hBridge47
theorem q11EdgeS000G000082E2LogDown_exact : rdn (q11EdgeS000G000082E2LogArgument / pow2z q11EdgeS000G000082E2LogK) = q11EdgeS000G000082E2LogDown := by
  have hInt1 : (-3 : Int) < 0 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt2 : ((2 : Int) ^ 3) = 8 := rfl
  have hBridge3 : ((2 : Rat) ^ 3) = 8 := by exact_mod_cast hInt2
  have hBridge4 : ((1 : Rat) / 8) = N3.frac (1) (8) := by simp only [N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge5 : pow2z (-3 : Int) = ((1 : Rat) / 8) := by rw [root129_pow2z_neg _ hInt1]; change 1 / (2 : Rat) ^ 3 = ((1 : Rat) / 8); rw [hBridge3]
  have hBridge6 : pow2z (-3 : Int) = ((1 : Rat) / 8) := hBridge5
  have hBridge7 : pow2z (-3 : Int) = N3.frac (1) (8) := hBridge6.trans hBridge4
  have hBridge8 : pow2z q11EdgeS000G000082E2LogK = pow2z (-3 : Int) := by simp only [q11EdgeS000G000082E2LogK]
  have hBridge9 : pow2z q11EdgeS000G000082E2LogK = N3.frac (1) (8) := hBridge8.trans hBridge7
  have hBridge10 : q11EdgeS000G000082E2LogArgument = N3.frac (6606458968506846630844983647834249417201) (40000011765474067164747918625830025000000) := rfl
  have hInt11 : (40000011765474067164747918625830025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (5000001470684258395593489828228753125000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (6606458968506846630844983647834249417201 : Int) * 8 * (5000001470684258395593489828228753125000 : Int) = (6606458968506846630844983647834249417201 : Int) * 40000011765474067164747918625830025000000 * (1 : Int) := rfl
  have hBridge16 : (q11EdgeS000G000082E2LogArgument / pow2z q11EdgeS000G000082E2LogK) = N3.frac (6606458968506846630844983647834249417201) (5000001470684258395593489828228753125000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge9).trans (N3.div hInt11 hInt14 hInt12 hInt13 hInt15)
  have hInt17 : 0 < (5000001470684258395593489828228753125000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt18 : (1452775263544 : Int) * 5000001470684258395593489828228753125000 ≤ (6606458968506846630844983647834249417201 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 4605778610622547458627801859462268774976 rfl
  have hInt19 : (6606458968506846630844983647834249417201 : Int) * 1099511627776 < ((1452775263544 : Int)+1) * 5000001470684258395593489828228753125000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 394222860061710936965687968766484350023 rfl
  have hBridge20 : (rdn (q11EdgeS000G000082E2LogArgument / pow2z q11EdgeS000G000082E2LogK)) = N3.frac (1452775263544) 1099511627776 := root129_rdn_cert (1452775263544 : Int) hInt17 hBridge16 hInt18 hInt19
  have hBridge21 : q11EdgeS000G000082E2LogDown = N3.frac (181596907943) (137438953472) := rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1452775263544 : Int) * 137438953472 = (181596907943 : Int) * 1099511627776 := rfl
  have hBridge25 : (rdn (q11EdgeS000G000082E2LogArgument / pow2z q11EdgeS000G000082E2LogK)) = q11EdgeS000G000082E2LogDown := by simpa only [hBridge20, hBridge21] using N3.eq hInt22 hInt23 hInt24
  exact hBridge25
theorem q11EdgeS000G000082E2LogUp_exact : rup (q11EdgeS000G000082E2LogArgument / pow2z q11EdgeS000G000082E2LogK) = q11EdgeS000G000082E2LogUp := by
  have hBridge1 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge2 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge8 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hInt9 : (-3 : Int) < 0 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt10 : (-(-3 : Int)).toNat = 3 := by decide +kernel
  have hInt11 : (2 : Nat) ^ 3 = 8 := rfl
  have hBridge12 : (2 : Rat) ^ 3 = 8 := by exact_mod_cast hInt11
  have hBridge13 : pow2z (-3 : Int) = ((1 : Rat) / (8 : Rat)) := by rw [root129_pow2z_neg _ hInt9, hInt10, hBridge12]
  have hBridge14 : pow2z (-3 : Int) = N3.frac (1) (8) := hBridge13.trans hBridge8
  have hBridge15 : pow2z q11EdgeS000G000082E2LogK = pow2z (-3 : Int) := by simp only [q11EdgeS000G000082E2LogK]
  have hBridge16 : pow2z q11EdgeS000G000082E2LogK = N3.frac (1) (8) := hBridge15.trans hBridge14
  have hBridge17 : q11EdgeS000G000082E2LogArgument = N3.frac (6606458968506846630844983647834249417201) (40000011765474067164747918625830025000000) := rfl
  have hInt18 : (40000011765474067164747918625830025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (5000001470684258395593489828228753125000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (6606458968506846630844983647834249417201 : Int) * 8 * (5000001470684258395593489828228753125000 : Int) = (6606458968506846630844983647834249417201 : Int) * 40000011765474067164747918625830025000000 * (1 : Int) := rfl
  have hBridge23 : (q11EdgeS000G000082E2LogArgument / pow2z q11EdgeS000G000082E2LogK) = N3.frac (6606458968506846630844983647834249417201) (5000001470684258395593489828228753125000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge17 hBridge16).trans (N3.div hInt18 hInt21 hInt19 hInt20 hInt22)
  have hInt24 : 0 < (5000001470684258395593489828228753125000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt25 : ((1452775263545 : Int)-1) * 5000001470684258395593489828228753125000 < (6606458968506846630844983647834249417201 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 4605778610622547458627801859462268774975 rfl
  have hInt26 : (6606458968506846630844983647834249417201 : Int) * 1099511627776 ≤ (1452775263545 : Int) * 5000001470684258395593489828228753125000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 394222860061710936965687968766484350024 rfl
  have hBridge27 : (rup (q11EdgeS000G000082E2LogArgument / pow2z q11EdgeS000G000082E2LogK)) = N3.frac (1452775263545) 1099511627776 := root129_rup_cert (1452775263545 : Int) hInt24 hBridge23 hInt25 hInt26
  have hBridge28 : q11EdgeS000G000082E2LogUp = N3.frac (1452775263545) (1099511627776) := rfl
  have hInt29 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1452775263545 : Int) * 1099511627776 = (1452775263545 : Int) * 1099511627776 := rfl
  have hBridge32 : (rup (q11EdgeS000G000082E2LogArgument / pow2z q11EdgeS000G000082E2LogK)) = q11EdgeS000G000082E2LogUp := by simpa only [hBridge27, hBridge28] using N3.eq hInt29 hInt30 hInt31
  exact hBridge32
theorem q11EdgeS000G000082E2LogY_exact : logCoordinate q11EdgeS000G000082E2LogDown = q11EdgeS000G000082E2LogY := by
  have hBridge1 : q11EdgeS000G000082E2LogDown = N3.frac (181596907943) (137438953472) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((181596907943 : Int) * 1 - (1 : Int) * 137438953472) * (137438953472 : Int) = (44157954471 : Int) * 137438953472 * 1 := rfl
  have hBridge7 : (q11EdgeS000G000082E2LogDown - (1 : Rat)) = N3.frac (44157954471) (137438953472) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : ((181596907943 : Int) * 1 + (1 : Int) * 137438953472) * (137438953472 : Int) = (319035861415 : Int) * 137438953472 * 1 := rfl
  have hBridge13 : (q11EdgeS000G000082E2LogDown + (1 : Rat)) = N3.frac (319035861415) (137438953472) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (319035861415 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (319035861415 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (44157954471 : Int) * 137438953472 * (319035861415 : Int) = (44157954471 : Int) * 137438953472 * (319035861415 : Int) := rfl
  have hBridge19 : ((q11EdgeS000G000082E2LogDown - (1 : Rat)) / (q11EdgeS000G000082E2LogDown + (1 : Rat))) = N3.frac (44157954471) (319035861415) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS000G000082E2LogDown = ((q11EdgeS000G000082E2LogDown - (1 : Rat)) / (q11EdgeS000G000082E2LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS000G000082E2LogDown = N3.frac (44157954471) (319035861415) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS000G000082E2LogY = N3.frac (44157954471) (319035861415) := rfl
  have hInt23 : (319035861415 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (319035861415 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (44157954471 : Int) * 319035861415 = (44157954471 : Int) * 319035861415 := rfl
  have hBridge26 : logCoordinate q11EdgeS000G000082E2LogDown = q11EdgeS000G000082E2LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS000G000082E2LogH0 : Rat := ((846608031388811462744482132004967571871523317765184446079481450355814086468846867525250543417055065496707865544442332 : Rat) / 841173833299809400316780548972603038392527301041307520933970131264070142755648881963011313886600634359088843486328125)
def q11EdgeS000G000082E2LogH1 : Rat := ((8360626558988650030260981806401053364056926737248755612008891440198184721241345362328106545581 : Rat) / 24792938512061520665731854520920609960316452581627288393725889861295928526473735160644402734375)
def q11EdgeS000G000082E2LogH2 : Rat := ((16464517771561308543152237847562647607424291634550288289687148347176672 : Rat) / 81194711449504330214847487980431310652496960941224799203578370540828125)
def q11EdgeS000G000082E2LogH3 : Rat := ((115684186954453936850469253922842165592375783767 : Rat) / 797716797163157206316477579070770164829751198125)
def q11EdgeS000G000082E2LogH4 : Rat := ((1137172014044488123833044 : Rat) / 10076604206012297494420275)
def q11EdgeS000G000082E2LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS000G000082E2LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS000G000082E2LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS000G000082E2LogP1 : Rat := ((1949924943062908889841 : Rat) / 101783880868811085802225)
def q11EdgeS000G000082E2LogP2 : Rat := ((3802207283578888475878767936547027073005281 : Rat) / 10359958404716327354759449078841170971814950625)
def q11EdgeS000G000082E2LogP3 : Rat := ((7414018820945941586486575586943971179940319196675716887240250321 : Rat) / 1054476772071484807985032311434172865616843648587335054591926890140625)
def q11EdgeS000G000082E2LogP4 : Rat := ((14456780227300350047397154414317219305063147853777647370134132821540757028945053888961 : Rat) / 107328738147452470414423612644677965196175119400983932440371817581367655958760758271187890625)
def q11EdgeS000G000082E2LogP5 : Rat := ((28189636361591622104825728281652148953170907012669607524764892438513201336906903550389857097765456194945201 : Rat) / 10924335497400122082036111025618221277825029883653344427713897808624287568255180285233913167358449796871283681640625)
def q11EdgeS000G000082E2LogP6 : Rat := ((54967675077340649850559063642955036788312343785914036787465640707673124419454358550528170052262339911064576999071461670740603041 : Rat) / 1111921262838298123147303469926267526964838294358014188806570583419897309145548388582028224685029953161028456319969547209051537832275390625)
theorem q11EdgeS000G000082E2LogH6_exact : hsum (q11EdgeS000G000082E2LogY ^ 2) 6 0 = q11EdgeS000G000082E2LogH6 := by
  have hBridge1 : q11EdgeS000G000082E2LogY = N3.frac (44157954471) (319035861415) := rfl
  have hInt2 : (319035861415 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (319035861415 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (101783880868811085802225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (44157954471 : Int) * (44157954471 : Int) * (101783880868811085802225 : Int) = (1949924943062908889841 : Int) * 319035861415 * 319035861415 := rfl
  have hBridge6 : (q11EdgeS000G000082E2LogY * q11EdgeS000G000082E2LogY) = N3.frac (1949924943062908889841) (101783880868811085802225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G000082E2LogY ^ 2) = (q11EdgeS000G000082E2LogY * q11EdgeS000G000082E2LogY) := pow_two q11EdgeS000G000082E2LogY
  have hBridge8 : (q11EdgeS000G000082E2LogY ^ 2) = N3.frac (1949924943062908889841) (101783880868811085802225) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G000082E2LogH6 = N3.frac (0) (1) := rfl
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge14 : (0 : Rat) = q11EdgeS000G000082E2LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS000G000082E2LogH5_exact : hsum (q11EdgeS000G000082E2LogY ^ 2) 5 1 = q11EdgeS000G000082E2LogH5 := by
  have hBridge1 : q11EdgeS000G000082E2LogY = N3.frac (44157954471) (319035861415) := rfl
  have hInt2 : (319035861415 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (319035861415 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (101783880868811085802225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (44157954471 : Int) * (44157954471 : Int) * (101783880868811085802225 : Int) = (1949924943062908889841 : Int) * 319035861415 * 319035861415 := rfl
  have hBridge6 : (q11EdgeS000G000082E2LogY * q11EdgeS000G000082E2LogY) = N3.frac (1949924943062908889841) (101783880868811085802225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G000082E2LogY ^ 2) = (q11EdgeS000G000082E2LogY * q11EdgeS000G000082E2LogY) := pow_two q11EdgeS000G000082E2LogY
  have hBridge8 : (q11EdgeS000G000082E2LogY ^ 2) = N3.frac (1949924943062908889841) (101783880868811085802225) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G000082E2LogH5 = N3.frac (1) (11) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G000082E2LogH6 = N3.frac (0) (1) := rfl
  have hInt19 : (101783880868811085802225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1949924943062908889841 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 101783880868811085802225 * 1 := rfl
  have hBridge23 : ((q11EdgeS000G000082E2LogY ^ 2) * q11EdgeS000G000082E2LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS000G000082E2LogY ^ 2) * q11EdgeS000G000082E2LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS000G000082E2LogY ^ 2) * q11EdgeS000G000082E2LogH6)) = q11EdgeS000G000082E2LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G000082E2LogY ^ 2) 5 0 q11EdgeS000G000082E2LogH6 q11EdgeS000G000082E2LogH5 q11EdgeS000G000082E2LogH6_exact hBridge32
theorem q11EdgeS000G000082E2LogH4_exact : hsum (q11EdgeS000G000082E2LogY ^ 2) 4 2 = q11EdgeS000G000082E2LogH4 := by
  have hBridge1 : q11EdgeS000G000082E2LogY = N3.frac (44157954471) (319035861415) := rfl
  have hInt2 : (319035861415 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (319035861415 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (101783880868811085802225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (44157954471 : Int) * (44157954471 : Int) * (101783880868811085802225 : Int) = (1949924943062908889841 : Int) * 319035861415 * 319035861415 := rfl
  have hBridge6 : (q11EdgeS000G000082E2LogY * q11EdgeS000G000082E2LogY) = N3.frac (1949924943062908889841) (101783880868811085802225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G000082E2LogY ^ 2) = (q11EdgeS000G000082E2LogY * q11EdgeS000G000082E2LogY) := pow_two q11EdgeS000G000082E2LogY
  have hBridge8 : (q11EdgeS000G000082E2LogY ^ 2) = N3.frac (1949924943062908889841) (101783880868811085802225) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G000082E2LogH4 = N3.frac (1137172014044488123833044) (10076604206012297494420275) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G000082E2LogH5 = N3.frac (1) (11) := rfl
  have hInt19 : (101783880868811085802225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1119622689556921943824475 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1949924943062908889841 : Int) * (1 : Int) * (1119622689556921943824475 : Int) = (1949924943062908889841 : Int) * 101783880868811085802225 * 11 := rfl
  have hBridge23 : ((q11EdgeS000G000082E2LogY ^ 2) * q11EdgeS000G000082E2LogH5) = N3.frac (1949924943062908889841) (1119622689556921943824475) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1119622689556921943824475 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (10076604206012297494420275 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1119622689556921943824475 + (1949924943062908889841 : Int) * 9) * (10076604206012297494420275 : Int) = (1137172014044488123833044 : Int) * 9 * 1119622689556921943824475 := rfl
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS000G000082E2LogY ^ 2) * q11EdgeS000G000082E2LogH5)) = N3.frac (1137172014044488123833044) (10076604206012297494420275) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (10076604206012297494420275 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (10076604206012297494420275 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1137172014044488123833044 : Int) * 10076604206012297494420275 = (1137172014044488123833044 : Int) * 10076604206012297494420275 := rfl
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS000G000082E2LogY ^ 2) * q11EdgeS000G000082E2LogH5)) = q11EdgeS000G000082E2LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G000082E2LogY ^ 2) 4 1 q11EdgeS000G000082E2LogH5 q11EdgeS000G000082E2LogH4 q11EdgeS000G000082E2LogH5_exact hBridge32
theorem q11EdgeS000G000082E2LogH3_exact : hsum (q11EdgeS000G000082E2LogY ^ 2) 3 3 = q11EdgeS000G000082E2LogH3 := by
  have hBridge1 : q11EdgeS000G000082E2LogY = N3.frac (44157954471) (319035861415) := rfl
  have hInt2 : (319035861415 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (319035861415 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (101783880868811085802225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (44157954471 : Int) * (44157954471 : Int) * (101783880868811085802225 : Int) = (1949924943062908889841 : Int) * 319035861415 * 319035861415 := rfl
  have hBridge6 : (q11EdgeS000G000082E2LogY * q11EdgeS000G000082E2LogY) = N3.frac (1949924943062908889841) (101783880868811085802225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G000082E2LogY ^ 2) = (q11EdgeS000G000082E2LogY * q11EdgeS000G000082E2LogY) := pow_two q11EdgeS000G000082E2LogY
  have hBridge8 : (q11EdgeS000G000082E2LogY ^ 2) = N3.frac (1949924943062908889841) (101783880868811085802225) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G000082E2LogH3 = N3.frac (115684186954453936850469253922842165592375783767) (797716797163157206316477579070770164829751198125) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G000082E2LogH4 = N3.frac (1137172014044488123833044) (10076604206012297494420275) := rfl
  have hInt19 : (101783880868811085802225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (10076604206012297494420275 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (113959542451879600902353939867252880689964456875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1949924943062908889841 : Int) * (1137172014044488123833044 : Int) * (113959542451879600902353939867252880689964456875 : Int) = (246377786082047992587902007941326414630189556 : Int) * 101783880868811085802225 * 10076604206012297494420275 := rfl
  have hBridge23 : ((q11EdgeS000G000082E2LogY ^ 2) * q11EdgeS000G000082E2LogH4) = N3.frac (246377786082047992587902007941326414630189556) (113959542451879600902353939867252880689964456875) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (113959542451879600902353939867252880689964456875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (797716797163157206316477579070770164829751198125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 113959542451879600902353939867252880689964456875 + (246377786082047992587902007941326414630189556 : Int) * 7) * (797716797163157206316477579070770164829751198125 : Int) = (115684186954453936850469253922842165592375783767 : Int) * 7 * 113959542451879600902353939867252880689964456875 := rfl
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS000G000082E2LogY ^ 2) * q11EdgeS000G000082E2LogH4)) = N3.frac (115684186954453936850469253922842165592375783767) (797716797163157206316477579070770164829751198125) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (797716797163157206316477579070770164829751198125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (797716797163157206316477579070770164829751198125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (115684186954453936850469253922842165592375783767 : Int) * 797716797163157206316477579070770164829751198125 = (115684186954453936850469253922842165592375783767 : Int) * 797716797163157206316477579070770164829751198125 := rfl
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS000G000082E2LogY ^ 2) * q11EdgeS000G000082E2LogH4)) = q11EdgeS000G000082E2LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G000082E2LogY ^ 2) 3 2 q11EdgeS000G000082E2LogH4 q11EdgeS000G000082E2LogH3 q11EdgeS000G000082E2LogH4_exact hBridge32
theorem q11EdgeS000G000082E2LogH2_exact : hsum (q11EdgeS000G000082E2LogY ^ 2) 2 4 = q11EdgeS000G000082E2LogH2 := by
  have hBridge1 : q11EdgeS000G000082E2LogY = N3.frac (44157954471) (319035861415) := rfl
  have hInt2 : (319035861415 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (319035861415 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (101783880868811085802225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (44157954471 : Int) * (44157954471 : Int) * (101783880868811085802225 : Int) = (1949924943062908889841 : Int) * 319035861415 * 319035861415 := rfl
  have hBridge6 : (q11EdgeS000G000082E2LogY * q11EdgeS000G000082E2LogY) = N3.frac (1949924943062908889841) (101783880868811085802225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G000082E2LogY ^ 2) = (q11EdgeS000G000082E2LogY * q11EdgeS000G000082E2LogY) := pow_two q11EdgeS000G000082E2LogY
  have hBridge8 : (q11EdgeS000G000082E2LogY ^ 2) = N3.frac (1949924943062908889841) (101783880868811085802225) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G000082E2LogH2 = N3.frac (16464517771561308543152237847562647607424291634550288289687148347176672) (81194711449504330214847487980431310652496960941224799203578370540828125) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G000082E2LogH3 = N3.frac (115684186954453936850469253922842165592375783767) (797716797163157206316477579070770164829751198125) := rfl
  have hInt19 : (101783880868811085802225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (797716797163157206316477579070770164829751198125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (81194711449504330214847487980431310652496960941224799203578370540828125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1949924943062908889841 : Int) * (115684186954453936850469253922842165592375783767 : Int) * (81194711449504330214847487980431310652496960941224799203578370540828125 : Int) = (225575481660442500182740251476385476924899446305328448971474239011047 : Int) * 101783880868811085802225 * 797716797163157206316477579070770164829751198125 := rfl
  have hBridge23 : ((q11EdgeS000G000082E2LogY ^ 2) * q11EdgeS000G000082E2LogH3) = N3.frac (225575481660442500182740251476385476924899446305328448971474239011047) (81194711449504330214847487980431310652496960941224799203578370540828125) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (81194711449504330214847487980431310652496960941224799203578370540828125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (81194711449504330214847487980431310652496960941224799203578370540828125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 81194711449504330214847487980431310652496960941224799203578370540828125 + (225575481660442500182740251476385476924899446305328448971474239011047 : Int) * 5) * (81194711449504330214847487980431310652496960941224799203578370540828125 : Int) = (16464517771561308543152237847562647607424291634550288289687148347176672 : Int) * 5 * 81194711449504330214847487980431310652496960941224799203578370540828125 := rfl
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS000G000082E2LogY ^ 2) * q11EdgeS000G000082E2LogH3)) = N3.frac (16464517771561308543152237847562647607424291634550288289687148347176672) (81194711449504330214847487980431310652496960941224799203578370540828125) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (81194711449504330214847487980431310652496960941224799203578370540828125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (81194711449504330214847487980431310652496960941224799203578370540828125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (16464517771561308543152237847562647607424291634550288289687148347176672 : Int) * 81194711449504330214847487980431310652496960941224799203578370540828125 = (16464517771561308543152237847562647607424291634550288289687148347176672 : Int) * 81194711449504330214847487980431310652496960941224799203578370540828125 := rfl
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS000G000082E2LogY ^ 2) * q11EdgeS000G000082E2LogH3)) = q11EdgeS000G000082E2LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G000082E2LogY ^ 2) 2 3 q11EdgeS000G000082E2LogH3 q11EdgeS000G000082E2LogH2 q11EdgeS000G000082E2LogH3_exact hBridge32
theorem q11EdgeS000G000082E2LogH1_exact : hsum (q11EdgeS000G000082E2LogY ^ 2) 1 5 = q11EdgeS000G000082E2LogH1 := by
  have hBridge1 : q11EdgeS000G000082E2LogY = N3.frac (44157954471) (319035861415) := rfl
  have hInt2 : (319035861415 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (319035861415 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (101783880868811085802225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (44157954471 : Int) * (44157954471 : Int) * (101783880868811085802225 : Int) = (1949924943062908889841 : Int) * 319035861415 * 319035861415 := rfl
  have hBridge6 : (q11EdgeS000G000082E2LogY * q11EdgeS000G000082E2LogY) = N3.frac (1949924943062908889841) (101783880868811085802225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G000082E2LogY ^ 2) = (q11EdgeS000G000082E2LogY * q11EdgeS000G000082E2LogY) := pow_two q11EdgeS000G000082E2LogY
  have hBridge8 : (q11EdgeS000G000082E2LogY ^ 2) = N3.frac (1949924943062908889841) (101783880868811085802225) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G000082E2LogH1 = N3.frac (8360626558988650030260981806401053364056926737248755612008891440198184721241345362328106545581) (24792938512061520665731854520920609960316452581627288393725889861295928526473735160644402734375) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G000082E2LogH2 = N3.frac (16464517771561308543152237847562647607424291634550288289687148347176672) (81194711449504330214847487980431310652496960941224799203578370540828125) := rfl
  have hInt19 : (101783880868811085802225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (81194711449504330214847487980431310652496960941224799203578370540828125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (8264312837353840221910618173640203320105484193875762797908629953765309508824578386881467578125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1949924943062908889841 : Int) * (16464517771561308543152237847562647607424291634550288289687148347176672 : Int) * (8264312837353840221910618173640203320105484193875762797908629953765309508824578386881467578125 : Int) = (32104573878269936116787877586950014650480847790997604700087162144291737472255658482212989152 : Int) * 101783880868811085802225 * 81194711449504330214847487980431310652496960941224799203578370540828125 := rfl
  have hBridge23 : ((q11EdgeS000G000082E2LogY ^ 2) * q11EdgeS000G000082E2LogH2) = N3.frac (32104573878269936116787877586950014650480847790997604700087162144291737472255658482212989152) (8264312837353840221910618173640203320105484193875762797908629953765309508824578386881467578125) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (8264312837353840221910618173640203320105484193875762797908629953765309508824578386881467578125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (24792938512061520665731854520920609960316452581627288393725889861295928526473735160644402734375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 8264312837353840221910618173640203320105484193875762797908629953765309508824578386881467578125 + (32104573878269936116787877586950014650480847790997604700087162144291737472255658482212989152 : Int) * 3) * (24792938512061520665731854520920609960316452581627288393725889861295928526473735160644402734375 : Int) = (8360626558988650030260981806401053364056926737248755612008891440198184721241345362328106545581 : Int) * 3 * 8264312837353840221910618173640203320105484193875762797908629953765309508824578386881467578125 := rfl
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS000G000082E2LogY ^ 2) * q11EdgeS000G000082E2LogH2)) = N3.frac (8360626558988650030260981806401053364056926737248755612008891440198184721241345362328106545581) (24792938512061520665731854520920609960316452581627288393725889861295928526473735160644402734375) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (24792938512061520665731854520920609960316452581627288393725889861295928526473735160644402734375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (24792938512061520665731854520920609960316452581627288393725889861295928526473735160644402734375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (8360626558988650030260981806401053364056926737248755612008891440198184721241345362328106545581 : Int) * 24792938512061520665731854520920609960316452581627288393725889861295928526473735160644402734375 = (8360626558988650030260981806401053364056926737248755612008891440198184721241345362328106545581 : Int) * 24792938512061520665731854520920609960316452581627288393725889861295928526473735160644402734375 := rfl
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS000G000082E2LogY ^ 2) * q11EdgeS000G000082E2LogH2)) = q11EdgeS000G000082E2LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G000082E2LogY ^ 2) 1 4 q11EdgeS000G000082E2LogH2 q11EdgeS000G000082E2LogH1 q11EdgeS000G000082E2LogH2_exact hBridge32
theorem q11EdgeS000G000082E2LogH0_exact : hsum (q11EdgeS000G000082E2LogY ^ 2) 0 6 = q11EdgeS000G000082E2LogH0 := by
  have hBridge1 : q11EdgeS000G000082E2LogY = N3.frac (44157954471) (319035861415) := rfl
  have hInt2 : (319035861415 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (319035861415 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (101783880868811085802225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (44157954471 : Int) * (44157954471 : Int) * (101783880868811085802225 : Int) = (1949924943062908889841 : Int) * 319035861415 * 319035861415 := rfl
  have hBridge6 : (q11EdgeS000G000082E2LogY * q11EdgeS000G000082E2LogY) = N3.frac (1949924943062908889841) (101783880868811085802225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G000082E2LogY ^ 2) = (q11EdgeS000G000082E2LogY * q11EdgeS000G000082E2LogY) := pow_two q11EdgeS000G000082E2LogY
  have hBridge8 : (q11EdgeS000G000082E2LogY ^ 2) = N3.frac (1949924943062908889841) (101783880868811085802225) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G000082E2LogH0 = N3.frac (846608031388811462744482132004967571871523317765184446079481450355814086468846867525250543417055065496707865544442332) (841173833299809400316780548972603038392527301041307520933970131264070142755648881963011313886600634359088843486328125) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G000082E2LogH1 = N3.frac (8360626558988650030260981806401053364056926737248755612008891440198184721241345362328106545581) (24792938512061520665731854520920609960316452581627288393725889861295928526473735160644402734375) := rfl
  have hInt19 : (101783880868811085802225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (24792938512061520665731854520920609960316452581627288393725889861295928526473735160644402734375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (841173833299809400316780548972603038392527301041307520933970131264070142755648881963011313886600634359088843486328125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1949924943062908889841 : Int) * (8360626558988650030260981806401053364056926737248755612008891440198184721241345362328106545581 : Int) * (841173833299809400316780548972603038392527301041307520933970131264070142755648881963011313886600634359088843486328125 : Int) = (5434198089002062427701583032364533478996016723876925145511319091743943713197985562239229530454431137619022058114207 : Int) * 101783880868811085802225 * 24792938512061520665731854520920609960316452581627288393725889861295928526473735160644402734375 := rfl
  have hBridge23 : ((q11EdgeS000G000082E2LogY ^ 2) * q11EdgeS000G000082E2LogH1) = N3.frac (5434198089002062427701583032364533478996016723876925145511319091743943713197985562239229530454431137619022058114207) (841173833299809400316780548972603038392527301041307520933970131264070142755648881963011313886600634359088843486328125) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (841173833299809400316780548972603038392527301041307520933970131264070142755648881963011313886600634359088843486328125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (841173833299809400316780548972603038392527301041307520933970131264070142755648881963011313886600634359088843486328125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 841173833299809400316780548972603038392527301041307520933970131264070142755648881963011313886600634359088843486328125 + (5434198089002062427701583032364533478996016723876925145511319091743943713197985562239229530454431137619022058114207 : Int) * 1) * (841173833299809400316780548972603038392527301041307520933970131264070142755648881963011313886600634359088843486328125 : Int) = (846608031388811462744482132004967571871523317765184446079481450355814086468846867525250543417055065496707865544442332 : Int) * 1 * 841173833299809400316780548972603038392527301041307520933970131264070142755648881963011313886600634359088843486328125 := rfl
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS000G000082E2LogY ^ 2) * q11EdgeS000G000082E2LogH1)) = N3.frac (846608031388811462744482132004967571871523317765184446079481450355814086468846867525250543417055065496707865544442332) (841173833299809400316780548972603038392527301041307520933970131264070142755648881963011313886600634359088843486328125) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (841173833299809400316780548972603038392527301041307520933970131264070142755648881963011313886600634359088843486328125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (841173833299809400316780548972603038392527301041307520933970131264070142755648881963011313886600634359088843486328125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (846608031388811462744482132004967571871523317765184446079481450355814086468846867525250543417055065496707865544442332 : Int) * 841173833299809400316780548972603038392527301041307520933970131264070142755648881963011313886600634359088843486328125 = (846608031388811462744482132004967571871523317765184446079481450355814086468846867525250543417055065496707865544442332 : Int) * 841173833299809400316780548972603038392527301041307520933970131264070142755648881963011313886600634359088843486328125 := rfl
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS000G000082E2LogY ^ 2) * q11EdgeS000G000082E2LogH1)) = q11EdgeS000G000082E2LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G000082E2LogY ^ 2) 0 5 q11EdgeS000G000082E2LogH1 q11EdgeS000G000082E2LogH0 q11EdgeS000G000082E2LogH1_exact hBridge32
theorem q11EdgeS000G000082E2LogP0_exact : (q11EdgeS000G000082E2LogY ^ 2) ^ (0 : Nat) = q11EdgeS000G000082E2LogP0 := by
  have hBridge1 : q11EdgeS000G000082E2LogP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS000G000082E2LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS000G000082E2LogP1_exact : (q11EdgeS000G000082E2LogY ^ 2) ^ (1 : Nat) = q11EdgeS000G000082E2LogP1 := by
  have hBridge1 : q11EdgeS000G000082E2LogP1 = N3.frac (1949924943062908889841) (101783880868811085802225) := rfl
  have hBridge2 : q11EdgeS000G000082E2LogP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS000G000082E2LogY = N3.frac (44157954471) (319035861415) := rfl
  have hInt4 : (319035861415 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (319035861415 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (101783880868811085802225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (44157954471 : Int) * (44157954471 : Int) * (101783880868811085802225 : Int) = (1949924943062908889841 : Int) * 319035861415 * 319035861415 := rfl
  have hBridge8 : (q11EdgeS000G000082E2LogY * q11EdgeS000G000082E2LogY) = N3.frac (1949924943062908889841) (101783880868811085802225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G000082E2LogY ^ 2) = (q11EdgeS000G000082E2LogY * q11EdgeS000G000082E2LogY) := pow_two q11EdgeS000G000082E2LogY
  have hBridge10 : (q11EdgeS000G000082E2LogY ^ 2) = N3.frac (1949924943062908889841) (101783880868811085802225) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (101783880868811085802225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (101783880868811085802225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) * (1949924943062908889841 : Int) * (101783880868811085802225 : Int) = (1949924943062908889841 : Int) * 1 * 101783880868811085802225 := rfl
  have hBridge15 : (q11EdgeS000G000082E2LogP0 * (q11EdgeS000G000082E2LogY ^ 2)) = N3.frac (1949924943062908889841) (101783880868811085802225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (101783880868811085802225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (101783880868811085802225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1949924943062908889841 : Int) * 101783880868811085802225 = (1949924943062908889841 : Int) * 101783880868811085802225 := rfl
  have hBridge19 : (q11EdgeS000G000082E2LogP0 * (q11EdgeS000G000082E2LogY ^ 2)) = q11EdgeS000G000082E2LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G000082E2LogY ^ 2) 0 q11EdgeS000G000082E2LogP0 q11EdgeS000G000082E2LogP1 q11EdgeS000G000082E2LogP0_exact hBridge19
theorem q11EdgeS000G000082E2LogP2_exact : (q11EdgeS000G000082E2LogY ^ 2) ^ (2 : Nat) = q11EdgeS000G000082E2LogP2 := by
  have hBridge1 : q11EdgeS000G000082E2LogP2 = N3.frac (3802207283578888475878767936547027073005281) (10359958404716327354759449078841170971814950625) := rfl
  have hBridge2 : q11EdgeS000G000082E2LogP1 = N3.frac (1949924943062908889841) (101783880868811085802225) := rfl
  have hBridge3 : q11EdgeS000G000082E2LogY = N3.frac (44157954471) (319035861415) := rfl
  have hInt4 : (319035861415 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (319035861415 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (101783880868811085802225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (44157954471 : Int) * (44157954471 : Int) * (101783880868811085802225 : Int) = (1949924943062908889841 : Int) * 319035861415 * 319035861415 := rfl
  have hBridge8 : (q11EdgeS000G000082E2LogY * q11EdgeS000G000082E2LogY) = N3.frac (1949924943062908889841) (101783880868811085802225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G000082E2LogY ^ 2) = (q11EdgeS000G000082E2LogY * q11EdgeS000G000082E2LogY) := pow_two q11EdgeS000G000082E2LogY
  have hBridge10 : (q11EdgeS000G000082E2LogY ^ 2) = N3.frac (1949924943062908889841) (101783880868811085802225) := hBridge9.trans hBridge8
  have hInt11 : (101783880868811085802225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (101783880868811085802225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (10359958404716327354759449078841170971814950625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1949924943062908889841 : Int) * (1949924943062908889841 : Int) * (10359958404716327354759449078841170971814950625 : Int) = (3802207283578888475878767936547027073005281 : Int) * 101783880868811085802225 * 101783880868811085802225 := rfl
  have hBridge15 : (q11EdgeS000G000082E2LogP1 * (q11EdgeS000G000082E2LogY ^ 2)) = N3.frac (3802207283578888475878767936547027073005281) (10359958404716327354759449078841170971814950625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (10359958404716327354759449078841170971814950625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (10359958404716327354759449078841170971814950625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (3802207283578888475878767936547027073005281 : Int) * 10359958404716327354759449078841170971814950625 = (3802207283578888475878767936547027073005281 : Int) * 10359958404716327354759449078841170971814950625 := rfl
  have hBridge19 : (q11EdgeS000G000082E2LogP1 * (q11EdgeS000G000082E2LogY ^ 2)) = q11EdgeS000G000082E2LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G000082E2LogY ^ 2) 1 q11EdgeS000G000082E2LogP1 q11EdgeS000G000082E2LogP2 q11EdgeS000G000082E2LogP1_exact hBridge19
theorem q11EdgeS000G000082E2LogP3_exact : (q11EdgeS000G000082E2LogY ^ 2) ^ (3 : Nat) = q11EdgeS000G000082E2LogP3 := by
  have hBridge1 : q11EdgeS000G000082E2LogP3 = N3.frac (7414018820945941586486575586943971179940319196675716887240250321) (1054476772071484807985032311434172865616843648587335054591926890140625) := rfl
  have hBridge2 : q11EdgeS000G000082E2LogP2 = N3.frac (3802207283578888475878767936547027073005281) (10359958404716327354759449078841170971814950625) := rfl
  have hBridge3 : q11EdgeS000G000082E2LogY = N3.frac (44157954471) (319035861415) := rfl
  have hInt4 : (319035861415 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (319035861415 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (101783880868811085802225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (44157954471 : Int) * (44157954471 : Int) * (101783880868811085802225 : Int) = (1949924943062908889841 : Int) * 319035861415 * 319035861415 := rfl
  have hBridge8 : (q11EdgeS000G000082E2LogY * q11EdgeS000G000082E2LogY) = N3.frac (1949924943062908889841) (101783880868811085802225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G000082E2LogY ^ 2) = (q11EdgeS000G000082E2LogY * q11EdgeS000G000082E2LogY) := pow_two q11EdgeS000G000082E2LogY
  have hBridge10 : (q11EdgeS000G000082E2LogY ^ 2) = N3.frac (1949924943062908889841) (101783880868811085802225) := hBridge9.trans hBridge8
  have hInt11 : (10359958404716327354759449078841170971814950625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (101783880868811085802225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1054476772071484807985032311434172865616843648587335054591926890140625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3802207283578888475878767936547027073005281 : Int) * (1949924943062908889841 : Int) * (1054476772071484807985032311434172865616843648587335054591926890140625 : Int) = (7414018820945941586486575586943971179940319196675716887240250321 : Int) * 10359958404716327354759449078841170971814950625 * 101783880868811085802225 := rfl
  have hBridge15 : (q11EdgeS000G000082E2LogP2 * (q11EdgeS000G000082E2LogY ^ 2)) = N3.frac (7414018820945941586486575586943971179940319196675716887240250321) (1054476772071484807985032311434172865616843648587335054591926890140625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1054476772071484807985032311434172865616843648587335054591926890140625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1054476772071484807985032311434172865616843648587335054591926890140625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (7414018820945941586486575586943971179940319196675716887240250321 : Int) * 1054476772071484807985032311434172865616843648587335054591926890140625 = (7414018820945941586486575586943971179940319196675716887240250321 : Int) * 1054476772071484807985032311434172865616843648587335054591926890140625 := rfl
  have hBridge19 : (q11EdgeS000G000082E2LogP2 * (q11EdgeS000G000082E2LogY ^ 2)) = q11EdgeS000G000082E2LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G000082E2LogY ^ 2) 2 q11EdgeS000G000082E2LogP2 q11EdgeS000G000082E2LogP3 q11EdgeS000G000082E2LogP2_exact hBridge19
theorem q11EdgeS000G000082E2LogP4_exact : (q11EdgeS000G000082E2LogY ^ 2) ^ (4 : Nat) = q11EdgeS000G000082E2LogP4 := by
  have hBridge1 : q11EdgeS000G000082E2LogP4 = N3.frac (14456780227300350047397154414317219305063147853777647370134132821540757028945053888961) (107328738147452470414423612644677965196175119400983932440371817581367655958760758271187890625) := rfl
  have hBridge2 : q11EdgeS000G000082E2LogP3 = N3.frac (7414018820945941586486575586943971179940319196675716887240250321) (1054476772071484807985032311434172865616843648587335054591926890140625) := rfl
  have hBridge3 : q11EdgeS000G000082E2LogY = N3.frac (44157954471) (319035861415) := rfl
  have hInt4 : (319035861415 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (319035861415 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (101783880868811085802225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (44157954471 : Int) * (44157954471 : Int) * (101783880868811085802225 : Int) = (1949924943062908889841 : Int) * 319035861415 * 319035861415 := rfl
  have hBridge8 : (q11EdgeS000G000082E2LogY * q11EdgeS000G000082E2LogY) = N3.frac (1949924943062908889841) (101783880868811085802225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G000082E2LogY ^ 2) = (q11EdgeS000G000082E2LogY * q11EdgeS000G000082E2LogY) := pow_two q11EdgeS000G000082E2LogY
  have hBridge10 : (q11EdgeS000G000082E2LogY ^ 2) = N3.frac (1949924943062908889841) (101783880868811085802225) := hBridge9.trans hBridge8
  have hInt11 : (1054476772071484807985032311434172865616843648587335054591926890140625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (101783880868811085802225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (107328738147452470414423612644677965196175119400983932440371817581367655958760758271187890625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7414018820945941586486575586943971179940319196675716887240250321 : Int) * (1949924943062908889841 : Int) * (107328738147452470414423612644677965196175119400983932440371817581367655958760758271187890625 : Int) = (14456780227300350047397154414317219305063147853777647370134132821540757028945053888961 : Int) * 1054476772071484807985032311434172865616843648587335054591926890140625 * 101783880868811085802225 := rfl
  have hBridge15 : (q11EdgeS000G000082E2LogP3 * (q11EdgeS000G000082E2LogY ^ 2)) = N3.frac (14456780227300350047397154414317219305063147853777647370134132821540757028945053888961) (107328738147452470414423612644677965196175119400983932440371817581367655958760758271187890625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (107328738147452470414423612644677965196175119400983932440371817581367655958760758271187890625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (107328738147452470414423612644677965196175119400983932440371817581367655958760758271187890625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (14456780227300350047397154414317219305063147853777647370134132821540757028945053888961 : Int) * 107328738147452470414423612644677965196175119400983932440371817581367655958760758271187890625 = (14456780227300350047397154414317219305063147853777647370134132821540757028945053888961 : Int) * 107328738147452470414423612644677965196175119400983932440371817581367655958760758271187890625 := rfl
  have hBridge19 : (q11EdgeS000G000082E2LogP3 * (q11EdgeS000G000082E2LogY ^ 2)) = q11EdgeS000G000082E2LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G000082E2LogY ^ 2) 3 q11EdgeS000G000082E2LogP3 q11EdgeS000G000082E2LogP4 q11EdgeS000G000082E2LogP3_exact hBridge19
theorem q11EdgeS000G000082E2LogP5_exact : (q11EdgeS000G000082E2LogY ^ 2) ^ (5 : Nat) = q11EdgeS000G000082E2LogP5 := by
  have hBridge1 : q11EdgeS000G000082E2LogP5 = N3.frac (28189636361591622104825728281652148953170907012669607524764892438513201336906903550389857097765456194945201) (10924335497400122082036111025618221277825029883653344427713897808624287568255180285233913167358449796871283681640625) := rfl
  have hBridge2 : q11EdgeS000G000082E2LogP4 = N3.frac (14456780227300350047397154414317219305063147853777647370134132821540757028945053888961) (107328738147452470414423612644677965196175119400983932440371817581367655958760758271187890625) := rfl
  have hBridge3 : q11EdgeS000G000082E2LogY = N3.frac (44157954471) (319035861415) := rfl
  have hInt4 : (319035861415 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (319035861415 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (101783880868811085802225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (44157954471 : Int) * (44157954471 : Int) * (101783880868811085802225 : Int) = (1949924943062908889841 : Int) * 319035861415 * 319035861415 := rfl
  have hBridge8 : (q11EdgeS000G000082E2LogY * q11EdgeS000G000082E2LogY) = N3.frac (1949924943062908889841) (101783880868811085802225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G000082E2LogY ^ 2) = (q11EdgeS000G000082E2LogY * q11EdgeS000G000082E2LogY) := pow_two q11EdgeS000G000082E2LogY
  have hBridge10 : (q11EdgeS000G000082E2LogY ^ 2) = N3.frac (1949924943062908889841) (101783880868811085802225) := hBridge9.trans hBridge8
  have hInt11 : (107328738147452470414423612644677965196175119400983932440371817581367655958760758271187890625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (101783880868811085802225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (10924335497400122082036111025618221277825029883653344427713897808624287568255180285233913167358449796871283681640625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (14456780227300350047397154414317219305063147853777647370134132821540757028945053888961 : Int) * (1949924943062908889841 : Int) * (10924335497400122082036111025618221277825029883653344427713897808624287568255180285233913167358449796871283681640625 : Int) = (28189636361591622104825728281652148953170907012669607524764892438513201336906903550389857097765456194945201 : Int) * 107328738147452470414423612644677965196175119400983932440371817581367655958760758271187890625 * 101783880868811085802225 := rfl
  have hBridge15 : (q11EdgeS000G000082E2LogP4 * (q11EdgeS000G000082E2LogY ^ 2)) = N3.frac (28189636361591622104825728281652148953170907012669607524764892438513201336906903550389857097765456194945201) (10924335497400122082036111025618221277825029883653344427713897808624287568255180285233913167358449796871283681640625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (10924335497400122082036111025618221277825029883653344427713897808624287568255180285233913167358449796871283681640625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (10924335497400122082036111025618221277825029883653344427713897808624287568255180285233913167358449796871283681640625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (28189636361591622104825728281652148953170907012669607524764892438513201336906903550389857097765456194945201 : Int) * 10924335497400122082036111025618221277825029883653344427713897808624287568255180285233913167358449796871283681640625 = (28189636361591622104825728281652148953170907012669607524764892438513201336906903550389857097765456194945201 : Int) * 10924335497400122082036111025618221277825029883653344427713897808624287568255180285233913167358449796871283681640625 := rfl
  have hBridge19 : (q11EdgeS000G000082E2LogP4 * (q11EdgeS000G000082E2LogY ^ 2)) = q11EdgeS000G000082E2LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G000082E2LogY ^ 2) 4 q11EdgeS000G000082E2LogP4 q11EdgeS000G000082E2LogP5 q11EdgeS000G000082E2LogP4_exact hBridge19
theorem q11EdgeS000G000082E2LogP6_exact : (q11EdgeS000G000082E2LogY ^ 2) ^ (6 : Nat) = q11EdgeS000G000082E2LogP6 := by
  have hBridge1 : q11EdgeS000G000082E2LogP6 = N3.frac (54967675077340649850559063642955036788312343785914036787465640707673124419454358550528170052262339911064576999071461670740603041) (1111921262838298123147303469926267526964838294358014188806570583419897309145548388582028224685029953161028456319969547209051537832275390625) := rfl
  have hBridge2 : q11EdgeS000G000082E2LogP5 = N3.frac (28189636361591622104825728281652148953170907012669607524764892438513201336906903550389857097765456194945201) (10924335497400122082036111025618221277825029883653344427713897808624287568255180285233913167358449796871283681640625) := rfl
  have hBridge3 : q11EdgeS000G000082E2LogY = N3.frac (44157954471) (319035861415) := rfl
  have hInt4 : (319035861415 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (319035861415 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (101783880868811085802225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (44157954471 : Int) * (44157954471 : Int) * (101783880868811085802225 : Int) = (1949924943062908889841 : Int) * 319035861415 * 319035861415 := rfl
  have hBridge8 : (q11EdgeS000G000082E2LogY * q11EdgeS000G000082E2LogY) = N3.frac (1949924943062908889841) (101783880868811085802225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G000082E2LogY ^ 2) = (q11EdgeS000G000082E2LogY * q11EdgeS000G000082E2LogY) := pow_two q11EdgeS000G000082E2LogY
  have hBridge10 : (q11EdgeS000G000082E2LogY ^ 2) = N3.frac (1949924943062908889841) (101783880868811085802225) := hBridge9.trans hBridge8
  have hInt11 : (10924335497400122082036111025618221277825029883653344427713897808624287568255180285233913167358449796871283681640625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (101783880868811085802225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1111921262838298123147303469926267526964838294358014188806570583419897309145548388582028224685029953161028456319969547209051537832275390625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (28189636361591622104825728281652148953170907012669607524764892438513201336906903550389857097765456194945201 : Int) * (1949924943062908889841 : Int) * (1111921262838298123147303469926267526964838294358014188806570583419897309145548388582028224685029953161028456319969547209051537832275390625 : Int) = (54967675077340649850559063642955036788312343785914036787465640707673124419454358550528170052262339911064576999071461670740603041 : Int) * 10924335497400122082036111025618221277825029883653344427713897808624287568255180285233913167358449796871283681640625 * 101783880868811085802225 := rfl
  have hBridge15 : (q11EdgeS000G000082E2LogP5 * (q11EdgeS000G000082E2LogY ^ 2)) = N3.frac (54967675077340649850559063642955036788312343785914036787465640707673124419454358550528170052262339911064576999071461670740603041) (1111921262838298123147303469926267526964838294358014188806570583419897309145548388582028224685029953161028456319969547209051537832275390625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1111921262838298123147303469926267526964838294358014188806570583419897309145548388582028224685029953161028456319969547209051537832275390625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1111921262838298123147303469926267526964838294358014188806570583419897309145548388582028224685029953161028456319969547209051537832275390625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (54967675077340649850559063642955036788312343785914036787465640707673124419454358550528170052262339911064576999071461670740603041 : Int) * 1111921262838298123147303469926267526964838294358014188806570583419897309145548388582028224685029953161028456319969547209051537832275390625 = (54967675077340649850559063642955036788312343785914036787465640707673124419454358550528170052262339911064576999071461670740603041 : Int) * 1111921262838298123147303469926267526964838294358014188806570583419897309145548388582028224685029953161028456319969547209051537832275390625 := rfl
  have hBridge19 : (q11EdgeS000G000082E2LogP5 * (q11EdgeS000G000082E2LogY ^ 2)) = q11EdgeS000G000082E2LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G000082E2LogY ^ 2) 5 q11EdgeS000G000082E2LogP5 q11EdgeS000G000082E2LogP6 q11EdgeS000G000082E2LogP5_exact hBridge19
def q11EdgeS000G000082E2LogPositive : QI := ⟨((-1980035664507 : Rat) / 1099511627776), ((-990017832237 : Rat) / 549755813888)⟩
theorem q11EdgeS000G000082E2LogPositive_exact : logPos q11EdgeS000G000082E2LogArgument q11EdgeS000G000082E2LogK = q11EdgeS000G000082E2LogPositive := by
  refine q11LogPos082_exact q11EdgeS000G000082E2LogArgument q11EdgeS000G000082E2LogK q11EdgeS000G000082E2LogDown q11EdgeS000G000082E2LogUp q11EdgeS000G000082E2LogY q11EdgeS000G000082E2LogH0 q11EdgeS000G000082E2LogP6 q11EdgeS000G000082E2LogPositive
    q11EdgeS000G000082E2LogDown_exact q11EdgeS000G000082E2LogUp_exact q11EdgeS000G000082E2LogY_exact q11EdgeS000G000082E2LogH0_exact q11EdgeS000G000082E2LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G000082E2LogDown = N3.frac (181596907943) (137438953472) := rfl
  have hBridge5 : q11EdgeS000G000082E2LogUp = N3.frac (1452775263545) (1099511627776) := rfl
  have hBridge6 : q11EdgeS000G000082E2LogY = N3.frac (44157954471) (319035861415) := rfl
  have hBridge7 : q11EdgeS000G000082E2LogH0 = N3.frac (846608031388811462744482132004967571871523317765184446079481450355814086468846867525250543417055065496707865544442332) (841173833299809400316780548972603038392527301041307520933970131264070142755648881963011313886600634359088843486328125) := rfl
  have hBridge8 : q11EdgeS000G000082E2LogP6 = N3.frac (54967675077340649850559063642955036788312343785914036787465640707673124419454358550528170052262339911064576999071461670740603041) (1111921262838298123147303469926267526964838294358014188806570583419897309145548388582028224685029953161028456319969547209051537832275390625) := rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : 0 < (137438953472 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 137438953471 rfl
  have hInt11 : (0 : Int) * 137438953472 < (181596907943 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 181596907942 rfl
  have hBridge12 : (0 : Rat) < q11EdgeS000G000082E2LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt14 : 0 < (319035861415 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 319035861414 rfl
  have hInt15 : (0 : Int) * 319035861415 ≤ (44157954471 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 44157954471 rfl
  have hBridge16 : (0 : Rat) ≤ q11EdgeS000G000082E2LogY := by simpa only [hBridge1, hBridge6] using N3.le hInt13 hInt14 hInt15
  have hInt17 : (319035861415 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (841173833299809400316780548972603038392527301041307520933970131264070142755648881963011313886600634359088843486328125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (268364618506562303985378656320991003588406264386618571439087306163713240833030462914350970693202585008837355616176805134716796875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (44157954471 : Int) * (846608031388811462744482132004967571871523317765184446079481450355814086468846867525250543417055065496707865544442332 : Int) * (268364618506562303985378656320991003588406264386618571439087306163713240833030462914350970693202585008837355616176805134716796875 : Int) = (37384478904850075470673754691548369984534146927289880238895096332101085180431797136050981939078326347103548927099074123541066372 : Int) * 319035861415 * 841173833299809400316780548972603038392527301041307520933970131264070142755648881963011313886600634359088843486328125 := rfl
  have hBridge21 : (q11EdgeS000G000082E2LogY * q11EdgeS000G000082E2LogH0) = N3.frac (37384478904850075470673754691548369984534146927289880238895096332101085180431797136050981939078326347103548927099074123541066372) (268364618506562303985378656320991003588406264386618571439087306163713240833030462914350970693202585008837355616176805134716796875) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (268364618506562303985378656320991003588406264386618571439087306163713240833030462914350970693202585008837355616176805134716796875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (268364618506562303985378656320991003588406264386618571439087306163713240833030462914350970693202585008837355616176805134716796875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (2 : Int) * (37384478904850075470673754691548369984534146927289880238895096332101085180431797136050981939078326347103548927099074123541066372 : Int) * (268364618506562303985378656320991003588406264386618571439087306163713240833030462914350970693202585008837355616176805134716796875 : Int) = (74768957809700150941347509383096739969068293854579760477790192664202170360863594272101963878156652694207097854198148247082132744 : Int) * 1 * 268364618506562303985378656320991003588406264386618571439087306163713240833030462914350970693202585008837355616176805134716796875 := rfl
  have hBridge26 : ((2 : Rat) * (q11EdgeS000G000082E2LogY * q11EdgeS000G000082E2LogH0)) = N3.frac (74768957809700150941347509383096739969068293854579760477790192664202170360863594272101963878156652694207097854198148247082132744) (268364618506562303985378656320991003588406264386618571439087306163713240833030462914350970693202585008837355616176805134716796875) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge21).trans (N3.mul hInt22 hInt23 hInt24 hInt25)
  have hInt27 : (319035861415 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1111921262838298123147303469926267526964838294358014188806570583419897309145548388582028224685029953161028456319969547209051537832275390625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (354742757915271069570877713462345307000968925656688391134696696893366054674090587763832525050231698161805815769369185360407266457450441037552490234375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (44157954471 : Int) * (54967675077340649850559063642955036788312343785914036787465640707673124419454358550528170052262339911064576999071461670740603041 : Int) * (354742757915271069570877713462345307000968925656688391134696696893366054674090587763832525050231698161805815769369185360407266457450441037552490234375 : Int) = (2427260093441929819858540086241999914398426541825691807580726865846274048464583871536732486170746096340715780265871413731985141935562146311 : Int) * 319035861415 * 1111921262838298123147303469926267526964838294358014188806570583419897309145548388582028224685029953161028456319969547209051537832275390625 := rfl
  have hBridge31 : (q11EdgeS000G000082E2LogY * q11EdgeS000G000082E2LogP6) = N3.frac (2427260093441929819858540086241999914398426541825691807580726865846274048464583871536732486170746096340715780265871413731985141935562146311) (354742757915271069570877713462345307000968925656688391134696696893366054674090587763832525050231698161805815769369185360407266457450441037552490234375) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge8).trans (N3.mul hInt27 hInt28 hInt29 hInt30)
  have hInt32 : (319035861415 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (319035861415 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (101783880868811085802225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (44157954471 : Int) * (44157954471 : Int) * (101783880868811085802225 : Int) = (1949924943062908889841 : Int) * 319035861415 * 319035861415 := rfl
  have hBridge36 : (q11EdgeS000G000082E2LogY * q11EdgeS000G000082E2LogY) = N3.frac (1949924943062908889841) (101783880868811085802225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt32 hInt33 hInt34 hInt35)
  have hBridge37 : (q11EdgeS000G000082E2LogY ^ 2) = (q11EdgeS000G000082E2LogY * q11EdgeS000G000082E2LogY) := pow_two q11EdgeS000G000082E2LogY
  have hBridge38 : (q11EdgeS000G000082E2LogY ^ 2) = N3.frac (1949924943062908889841) (101783880868811085802225) := hBridge37.trans hBridge36
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (101783880868811085802225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (101783880868811085802225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((1 : Int) * 101783880868811085802225 - (1949924943062908889841 : Int) * 1) * (101783880868811085802225 : Int) = (99833955925748176912384 : Int) * 1 * 101783880868811085802225 := rfl
  have hBridge43 : ((1 : Rat) - (q11EdgeS000G000082E2LogY ^ 2)) = N3.frac (99833955925748176912384) (101783880868811085802225) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge38).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (354742757915271069570877713462345307000968925656688391134696696893366054674090587763832525050231698161805815769369185360407266457450441037552490234375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (101783880868811085802225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (347946772675511228454676551550953822409529890566745336157201166340269321921042189393772685480405544108634907509967085700067285070704646553600000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (99833955925748176912384 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt48 : (2427260093441929819858540086241999914398426541825691807580726865846274048464583871536732486170746096340715780265871413731985141935562146311 : Int) * 101783880868811085802225 * (347946772675511228454676551550953822409529890566745336157201166340269321921042189393772685480405544108634907509967085700067285070704646553600000000000 : Int) = (2427260093441929819858540086241999914398426541825691807580726865846274048464583871536732486170746096340715780265871413731985141935562146311 : Int) * 354742757915271069570877713462345307000968925656688391134696696893366054674090587763832525050231698161805815769369185360407266457450441037552490234375 * (99833955925748176912384 : Int) := rfl
  have hBridge49 : ((q11EdgeS000G000082E2LogY * q11EdgeS000G000082E2LogP6) / ((1 : Rat) - (q11EdgeS000G000082E2LogY ^ 2))) = N3.frac (2427260093441929819858540086241999914398426541825691807580726865846274048464583871536732486170746096340715780265871413731985141935562146311) (347946772675511228454676551550953822409529890566745336157201166340269321921042189393772685480405544108634907509967085700067285070704646553600000000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge31 hBridge43).trans (N3.div hInt44 hInt47 hInt45 hInt46 hInt48)
  have hInt50 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (347946772675511228454676551550953822409529890566745336157201166340269321921042189393772685480405544108634907509967085700067285070704646553600000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt52 : (173973386337755614227338275775476911204764945283372668078600583170134660960521094696886342740202772054317453754983542850033642535352323276800000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt53 : (2 : Int) * (2427260093441929819858540086241999914398426541825691807580726865846274048464583871536732486170746096340715780265871413731985141935562146311 : Int) * (173973386337755614227338275775476911204764945283372668078600583170134660960521094696886342740202772054317453754983542850033642535352323276800000000000 : Int) = (2427260093441929819858540086241999914398426541825691807580726865846274048464583871536732486170746096340715780265871413731985141935562146311 : Int) * 1 * 347946772675511228454676551550953822409529890566745336157201166340269321921042189393772685480405544108634907509967085700067285070704646553600000000000 := rfl
  have hBridge54 : ((2 : Rat) * ((q11EdgeS000G000082E2LogY * q11EdgeS000G000082E2LogP6) / ((1 : Rat) - (q11EdgeS000G000082E2LogY ^ 2)))) = N3.frac (2427260093441929819858540086241999914398426541825691807580726865846274048464583871536732486170746096340715780265871413731985141935562146311) (173973386337755614227338275775476911204764945283372668078600583170134660960521094696886342740202772054317453754983542850033642535352323276800000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge49).trans (N3.mul hInt50 hInt51 hInt52 hInt53)
  have hInt55 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge56 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt55
  have hBridge57 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge56, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge58 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge56, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : (-3 : Rat) = N3.frac (-3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (-3 : Int)
  have hBridge60 : (q11EdgeS000G000082E2LogK : Rat) = (-3 : Rat) := by simp only [q11EdgeS000G000082E2LogK, Int.cast_ofNat, Int.cast_neg]
  have hBridge61 : (q11EdgeS000G000082E2LogK : Rat) = N3.frac (-3) (1) := hBridge60.trans hBridge59
  have hInt62 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt63 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt64 : (-3 : Int) * 1 < (0 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hBridge65 : (q11EdgeS000G000082E2LogK : Rat) < (0 : Rat) := by simpa only [hBridge61, hBridge1] using N3.lt hInt62 hInt63 hInt64
  have hInt66 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt67 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt68 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : ((1452775263545 : Int) * 137438953472 - (181596907943 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 137438953472 := rfl
  have hBridge70 : (q11EdgeS000G000082E2LogUp - q11EdgeS000G000082E2LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt66 hInt67 hInt68 hInt69)
  have hInt71 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt72 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt73 : (1452775263544 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (181596907943 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (1 : Int) * 137438953472 * (1452775263544 : Int) = (1 : Int) * 1099511627776 * (181596907943 : Int) := rfl
  have hBridge76 : ((q11EdgeS000G000082E2LogUp - q11EdgeS000G000082E2LogDown) / q11EdgeS000G000082E2LogDown) = N3.frac (1) (1452775263544) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge70 hBridge4).trans (N3.div hInt71 hInt74 hInt72 hInt73 hInt75)
  have hInt77 : (268364618506562303985378656320991003588406264386618571439087306163713240833030462914350970693202585008837355616176805134716796875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt78 : (173973386337755614227338275775476911204764945283372668078600583170134660960521094696886342740202772054317453754983542850033642535352323276800000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt79 : (1217813704364289299591367930428338378433354616983608676550204082190942626723647662878204399181419404380222176284884799950235497747466262937600000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt80 : ((74768957809700150941347509383096739969068293854579760477790192664202170360863594272101963878156652694207097854198148247082132744 : Int) * 173973386337755614227338275775476911204764945283372668078600583170134660960521094696886342740202772054317453754983542850033642535352323276800000000000 - (2427260093441929819858540086241999914398426541825691807580726865846274048464583871536732486170746096340715780265871413731985141935562146311 : Int) * 268364618506562303985378656320991003588406264386618571439087306163713240833030462914350970693202585008837355616176805134716796875) * (1217813704364289299591367930428338378433354616983608676550204082190942626723647662878204399181419404380222176284884799950235497747466262937600000000000 : Int) = (339294583555178716370477651908115674338749805122097278148043490207268963759560476308268476624339558533304134270724103615930944312381900379799226134991 : Int) * 268364618506562303985378656320991003588406264386618571439087306163713240833030462914350970693202585008837355616176805134716796875 * 173973386337755614227338275775476911204764945283372668078600583170134660960521094696886342740202772054317453754983542850033642535352323276800000000000 := rfl
  have hBridge81 : (((2 : Rat) * (q11EdgeS000G000082E2LogY * q11EdgeS000G000082E2LogH0)) - ((2 : Rat) * ((q11EdgeS000G000082E2LogY * q11EdgeS000G000082E2LogP6) / ((1 : Rat) - (q11EdgeS000G000082E2LogY ^ 2))))) = N3.frac (339294583555178716370477651908115674338749805122097278148043490207268963759560476308268476624339558533304134270724103615930944312381900379799226134991) (1217813704364289299591367930428338378433354616983608676550204082190942626723647662878204399181419404380222176284884799950235497747466262937600000000000) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge26 hBridge54).trans (N3.sub hInt77 hInt78 hInt79 hInt80)
  have hInt82 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt83 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt84 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt85 : (-3 : Int) * (693147180559945309418 : Int) * (500000000000000000000 : Int) = (-1039720770839917964127 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge86 : ((q11EdgeS000G000082E2LogK : Rat) * L2.hi) = N3.frac (-1039720770839917964127) (500000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge61 hBridge58).trans (N3.mul hInt82 hInt83 hInt84 hInt85)
  have hInt87 : (1217813704364289299591367930428338378433354616983608676550204082190942626723647662878204399181419404380222176284884799950235497747466262937600000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (11892711956682512691321952445589241976888228681480553481935586740145924089098121707794964835756048870900607190282078124514018532690100224000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt90 : ((339294583555178716370477651908115674338749805122097278148043490207268963759560476308268476624339558533304134270724103615930944312381900379799226134991 : Int) * 500000000000000000000 + (-1039720770839917964127 : Int) * 1217813704364289299591367930428338378433354616983608676550204082190942626723647662878204399181419404380222176284884799950235497747466262937600000000000) * (11892711956682512691321952445589241976888228681480553481935586740145924089098121707794964835756048870900607190282078124514018532690100224000000000000000000000 : Int) = (-21416775618427060159067832955043615168442798815886870022174723520054217410611999918341420020977461829498572621402407583725138335548191571149661695774811844521 : Int) * 1217813704364289299591367930428338378433354616983608676550204082190942626723647662878204399181419404380222176284884799950235497747466262937600000000000 * 500000000000000000000 := rfl
  have hBridge91 : ((((2 : Rat) * (q11EdgeS000G000082E2LogY * q11EdgeS000G000082E2LogH0)) - ((2 : Rat) * ((q11EdgeS000G000082E2LogY * q11EdgeS000G000082E2LogP6) / ((1 : Rat) - (q11EdgeS000G000082E2LogY ^ 2))))) + ((q11EdgeS000G000082E2LogK : Rat) * L2.hi)) = N3.frac (-21416775618427060159067832955043615168442798815886870022174723520054217410611999918341420020977461829498572621402407583725138335548191571149661695774811844521) (11892711956682512691321952445589241976888228681480553481935586740145924089098121707794964835756048870900607190282078124514018532690100224000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge81 hBridge86).trans (N3.add hInt87 hInt88 hInt89 hInt90)
  have hInt92 : (268364618506562303985378656320991003588406264386618571439087306163713240833030462914350970693202585008837355616176805134716796875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (173973386337755614227338275775476911204764945283372668078600583170134660960521094696886342740202772054317453754983542850033642535352323276800000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (22142067352077987265297598735060697789697356672429248664549165130744411394975412052330989076025807352367675932452450908186099959044841144320000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt95 : ((74768957809700150941347509383096739969068293854579760477790192664202170360863594272101963878156652694207097854198148247082132744 : Int) * 173973386337755614227338275775476911204764945283372668078600583170134660960521094696886342740202772054317453754983542850033642535352323276800000000000 + (2427260093441929819858540086241999914398426541825691807580726865846274048464583871536732486170746096340715780265871413731985141935562146311 : Int) * 268364618506562303985378656320991003588406264386618571439087306163713240833030462914350970693202585008837355616176805134716796875) * (22142067352077987265297598735060697789697356672429248664549165130744411394975412052330989076025807352367675932452450908186099959044841144320000000000 : Int) = (6168992428893824685066630352475186100838869162248640904247330463879984361480151145214048196833705697085355993081711355266420801902358043034492657879 : Int) * 268364618506562303985378656320991003588406264386618571439087306163713240833030462914350970693202585008837355616176805134716796875 * 173973386337755614227338275775476911204764945283372668078600583170134660960521094696886342740202772054317453754983542850033642535352323276800000000000 := rfl
  have hBridge96 : (((2 : Rat) * (q11EdgeS000G000082E2LogY * q11EdgeS000G000082E2LogH0)) + ((2 : Rat) * ((q11EdgeS000G000082E2LogY * q11EdgeS000G000082E2LogP6) / ((1 : Rat) - (q11EdgeS000G000082E2LogY ^ 2))))) = N3.frac (6168992428893824685066630352475186100838869162248640904247330463879984361480151145214048196833705697085355993081711355266420801902358043034492657879) (22142067352077987265297598735060697789697356672429248664549165130744411394975412052330989076025807352367675932452450908186099959044841144320000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge26 hBridge54).trans (N3.add hInt92 hInt93 hInt94 hInt95)
  have hInt97 : (22142067352077987265297598735060697789697356672429248664549165130744411394975412052330989076025807352367675932452450908186099959044841144320000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (1452775263544 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (243562740872857859918273586085667675686670923396721735310040816438188525344729532575640879836283880876044435256976959990047099549493252587520000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt100 : ((6168992428893824685066630352475186100838869162248640904247330463879984361480151145214048196833705697085355993081711355266420801902358043034492657879 : Int) * 1452775263544 + (1 : Int) * 22142067352077987265297598735060697789697356672429248664549165130744411394975412052330989076025807352367675932452450908186099959044841144320000000000) * (243562740872857859918273586085667675686670923396721735310040816438188525344729532575640879836283880876044435256976959990047099549493252587520000000000 : Int) = (67858916717999724955353181361882117915202117881276493372219116013859045377890664428816353821140054052403375495115641826236752647341556439459419236669 : Int) * 22142067352077987265297598735060697789697356672429248664549165130744411394975412052330989076025807352367675932452450908186099959044841144320000000000 * 1452775263544 := rfl
  have hBridge101 : ((((2 : Rat) * (q11EdgeS000G000082E2LogY * q11EdgeS000G000082E2LogH0)) + ((2 : Rat) * ((q11EdgeS000G000082E2LogY * q11EdgeS000G000082E2LogP6) / ((1 : Rat) - (q11EdgeS000G000082E2LogY ^ 2))))) + ((q11EdgeS000G000082E2LogUp - q11EdgeS000G000082E2LogDown) / q11EdgeS000G000082E2LogDown)) = N3.frac (67858916717999724955353181361882117915202117881276493372219116013859045377890664428816353821140054052403375495115641826236752647341556439459419236669) (243562740872857859918273586085667675686670923396721735310040816438188525344729532575640879836283880876044435256976959990047099549493252587520000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge96 hBridge76).trans (N3.add hInt97 hInt98 hInt99 hInt100)
  have hInt102 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt105 : (-3 : Int) * (693147180559945309417 : Int) * (1000000000000000000000 : Int) = (-2079441541679835928251 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge106 : ((q11EdgeS000G000082E2LogK : Rat) * L2.lo) = N3.frac (-2079441541679835928251) (1000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge61 hBridge57).trans (N3.mul hInt102 hInt103 hInt104 hInt105)
  have hInt107 : (243562740872857859918273586085667675686670923396721735310040816438188525344729532575640879836283880876044435256976959990047099549493252587520000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (11892711956682512691321952445589241976888228681480553481935586740145924089098121707794964835756048870900607190282078124514018532690100224000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt110 : ((67858916717999724955353181361882117915202117881276493372219116013859045377890664428816353821140054052403375495115641826236752647341556439459419236669 : Int) * 1000000000000000000000 + (-2079441541679835928251 : Int) * 243562740872857859918273586085667675686670923396721735310040816438188525344729532575640879836283880876044435256976959990047099549493252587520000000000) * (11892711956682512691321952445589241976888228681480553481935586740145924089098121707794964835756048870900607190282078124514018532690100224000000000000000000000 : Int) = (-21416775618087021991001996079903109473754958112023879750218159518950925524288333335505618064321879263899477344035236062940045704169475397152117002985784512599 : Int) * 243562740872857859918273586085667675686670923396721735310040816438188525344729532575640879836283880876044435256976959990047099549493252587520000000000 * 1000000000000000000000 := rfl
  have hBridge111 : (((((2 : Rat) * (q11EdgeS000G000082E2LogY * q11EdgeS000G000082E2LogH0)) + ((2 : Rat) * ((q11EdgeS000G000082E2LogY * q11EdgeS000G000082E2LogP6) / ((1 : Rat) - (q11EdgeS000G000082E2LogY ^ 2))))) + ((q11EdgeS000G000082E2LogUp - q11EdgeS000G000082E2LogDown) / q11EdgeS000G000082E2LogDown)) + ((q11EdgeS000G000082E2LogK : Rat) * L2.lo)) = N3.frac (-21416775618087021991001996079903109473754958112023879750218159518950925524288333335505618064321879263899477344035236062940045704169475397152117002985784512599) (11892711956682512691321952445589241976888228681480553481935586740145924089098121707794964835756048870900607190282078124514018532690100224000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge101 hBridge106).trans (N3.add hInt107 hInt108 hInt109 hInt110)
  have hInt112 : 0 < (11892711956682512691321952445589241976888228681480553481935586740145924089098121707794964835756048870900607190282078124514018532690100224000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt113 : (-1980035664507 : Int) * 11892711956682512691321952445589241976888228681480553481935586740145924089098121707794964835756048870900607190282078124514018532690100224000000000000000000000 ≤ (-21416775618427060159067832955043615168442798815886870022174723520054217410611999918341420020977461829498572621402407583725138335548191571149661695774811844521 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 10117239765172583678086955948036060200466371055414638578207572989178283445011074886681217077568256733248213737969114722584299640422098734920127290590262984704 rfl
  have hInt114 : (-21416775618427060159067832955043615168442798815886870022174723520054217410611999918341420020977461829498572621402407583725138335548191571149661695774811844521 : Int) * 1099511627776 < ((-1980035664507 : Int)+1) * 11892711956682512691321952445589241976888228681480553481935586740145924089098121707794964835756048870900607190282078124514018532690100224000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1775472191509929013234996497553181776421857626065914903728013750967640644087046821113747758187792137652393452312963401929718892268001489079872709409737015295 rfl
  have hBridge115 : (rdn ((((2 : Rat) * (q11EdgeS000G000082E2LogY * q11EdgeS000G000082E2LogH0)) - ((2 : Rat) * ((q11EdgeS000G000082E2LogY * q11EdgeS000G000082E2LogP6) / ((1 : Rat) - (q11EdgeS000G000082E2LogY ^ 2))))) + ((q11EdgeS000G000082E2LogK : Rat) * L2.hi))) = N3.frac (-1980035664507) 1099511627776 := root129_rdn_cert (-1980035664507 : Int) hInt112 hBridge91 hInt113 hInt114
  have hInt116 : 0 < (11892711956682512691321952445589241976888228681480553481935586740145924089098121707794964835756048870900607190282078124514018532690100224000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt117 : ((-1980035664474 : Int)-1) * 11892711956682512691321952445589241976888228681480553481935586740145924089098121707794964835756048870900607190282078124514018532690100224000000000000000000000 < (-21416775618087021991001996079903109473754958112023879750218159518950925524288333335505618064321879263899477344035236062940045704169475397152117002985784512599 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 3426376827369541677207162767205725439029058449851536377272719148296909480359331729987726032802241915321754092349231340291062187478101762693418363902729650175 rfl
  have hInt118 : (-21416775618087021991001996079903109473754958112023879750218159518950925524288333335505618064321879263899477344035236062940045704169475397152117002985784512599 : Int) * 1099511627776 ≤ (-1980035664474 : Int) * 11892711956682512691321952445589241976888228681480553481935586740145924089098121707794964835756048870900607190282078124514018532690100224000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 8466335129312971014114789678383516537859170231629017104662867591849014608738789977807238802953806955578853097932846784222956345211998461306581636097270349824 rfl
  have hBridge119 : (rup (((((2 : Rat) * (q11EdgeS000G000082E2LogY * q11EdgeS000G000082E2LogH0)) + ((2 : Rat) * ((q11EdgeS000G000082E2LogY * q11EdgeS000G000082E2LogP6) / ((1 : Rat) - (q11EdgeS000G000082E2LogY ^ 2))))) + ((q11EdgeS000G000082E2LogUp - q11EdgeS000G000082E2LogDown) / q11EdgeS000G000082E2LogDown)) + ((q11EdgeS000G000082E2LogK : Rat) * L2.lo))) = N3.frac (-1980035664474) 1099511627776 := root129_rup_cert (-1980035664474 : Int) hInt116 hBridge111 hInt117 hInt118
  have hBridge120 : q11EdgeS000G000082E2LogPositive.lo = N3.frac (-1980035664507) (1099511627776) := rfl
  have hBridge121 : q11EdgeS000G000082E2LogPositive.hi = N3.frac (-990017832237) (549755813888) := rfl
  have hInt122 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt123 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt124 : (-1980035664507 : Int) * 1099511627776 = (-1980035664507 : Int) * 1099511627776 := rfl
  have hBridge125 : (rdn ((((2 : Rat) * (q11EdgeS000G000082E2LogY * q11EdgeS000G000082E2LogH0)) - ((2 : Rat) * ((q11EdgeS000G000082E2LogY * q11EdgeS000G000082E2LogP6) / ((1 : Rat) - (q11EdgeS000G000082E2LogY ^ 2))))) + ((q11EdgeS000G000082E2LogK : Rat) * L2.hi))) = q11EdgeS000G000082E2LogPositive.lo := by simpa only [hBridge115, hBridge120] using N3.eq hInt122 hInt123 hInt124
  have hInt126 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt127 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt128 : (-1980035664474 : Int) * 549755813888 = (-990017832237 : Int) * 1099511627776 := rfl
  have hBridge129 : (rup (((((2 : Rat) * (q11EdgeS000G000082E2LogY * q11EdgeS000G000082E2LogH0)) + ((2 : Rat) * ((q11EdgeS000G000082E2LogY * q11EdgeS000G000082E2LogP6) / ((1 : Rat) - (q11EdgeS000G000082E2LogY ^ 2))))) + ((q11EdgeS000G000082E2LogUp - q11EdgeS000G000082E2LogDown) / q11EdgeS000G000082E2LogDown)) + ((q11EdgeS000G000082E2LogK : Rat) * L2.lo))) = q11EdgeS000G000082E2LogPositive.hi := by simpa only [hBridge119, hBridge121] using N3.eq hInt126 hInt127 hInt128
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_neg (not_le_of_gt hBridge65), abs_of_nonneg hBridge16]
  exact ⟨hBridge125, hBridge129⟩
def q11EdgeS000G000082E2LogValue : QI := ⟨((-1980035664507 : Rat) / 1099511627776), ((-990017832237 : Rat) / 549755813888)⟩
theorem q11EdgeS000G000082E2LogValue_exact : logI q11EdgeS000G000082E2LogArgument = q11EdgeS000G000082E2LogValue := by
  refine q11LogI082_exact q11EdgeS000G000082E2LogArgument q11EdgeS000G000082E2LogK q11EdgeS000G000082E2LogPositive q11EdgeS000G000082E2LogValue q11EdgeS000G000082E2LogK_exact q11EdgeS000G000082E2LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G000082E2LogArgument = N3.frac (6606458968506846630844983647834249417201) (40000011765474067164747918625830025000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (40000011765474067164747918625830025000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 40000011765474067164747918625830024999999 rfl
  have hInt7 : (0 : Int) * 40000011765474067164747918625830025000000 < (6606458968506846630844983647834249417201 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 6606458968506846630844983647834249417200 rfl
  have hBridge8 : (0 : Rat) < q11EdgeS000G000082E2LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS000G000082E2LogPositive.lo = N3.frac (-1980035664507) (1099511627776) := rfl
  have hBridge10 : q11EdgeS000G000082E2LogPositive.hi = N3.frac (-990017832237) (549755813888) := rfl
  have hBridge11 : q11EdgeS000G000082E2LogValue.lo = N3.frac (-1980035664507) (1099511627776) := rfl
  have hBridge12 : q11EdgeS000G000082E2LogValue.hi = N3.frac (-990017832237) (549755813888) := rfl
  have hInt13 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (-1980035664507 : Int) * 1099511627776 = (-1980035664507 : Int) * 1099511627776 := rfl
  have hBridge16 : q11EdgeS000G000082E2LogPositive.lo = q11EdgeS000G000082E2LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (-990017832237 : Int) * 549755813888 = (-990017832237 : Int) * 549755813888 := rfl
  have hBridge20 : q11EdgeS000G000082E2LogPositive.hi = q11EdgeS000G000082E2LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS000G000082E2AtanMagnitude : Rat := ((81279936754698802649 : Rat) / 175640710000000000)
def q11EdgeS000G000082E2AtanReduced : Rat := ((175640710000000000 : Rat) / 81279936754698802649)
def q11EdgeS000G000082E2AtanRatio : Rat := ((175640710000000000 : Rat) / 81279936754698802649)
def q11EdgeS000G000082E2AtanDown : Rat := ((2375973833 : Rat) / 1099511627776)
def q11EdgeS000G000082E2AtanUp : Rat := ((1187986917 : Rat) / 549755813888)
def q11EdgeS000G000082E2AtanIndex : Nat := 0
theorem q11EdgeS000G000082E2AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS000G000082E2AtanArgument = q11EdgeS000G000082E2AtanMagnitude := by
  have hBridge1 : q11EdgeS000G000082E2AtanArgument = N3.frac (81279936754698802649) (175640710000000000) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (175640710000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 175640709999999999 rfl
  have hInt5 : (0 : Int) * 175640710000000000 ≤ (81279936754698802649 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 81279936754698802649 rfl
  have hBridge6 : (0 : Rat) ≤ q11EdgeS000G000082E2AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS000G000082E2AtanMagnitude = N3.frac (81279936754698802649) (175640710000000000) := rfl
  have hInt8 : (175640710000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (175640710000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (81279936754698802649 : Int) * 175640710000000000 = (81279936754698802649 : Int) * 175640710000000000 := rfl
  have hBridge11 : q11EdgeS000G000082E2AtanArgument = q11EdgeS000G000082E2AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS000G000082E2AtanReduced_exact : q11AtanPArg082 q11EdgeS000G000082E2AtanMagnitude = q11EdgeS000G000082E2AtanReduced := by
  have hBridge1 : q11EdgeS000G000082E2AtanMagnitude = N3.frac (81279936754698802649) (175640710000000000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (175640710000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 175640709999999999 rfl
  have hInt5 : (1 : Int) * 175640710000000000 < (81279936754698802649 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 81104296044698802648 rfl
  have hBridge6 : (1 : Rat) < q11EdgeS000G000082E2AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (175640710000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (81279936754698802649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (81279936754698802649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) * 175640710000000000 * (81279936754698802649 : Int) = (175640710000000000 : Int) * 1 * (81279936754698802649 : Int) := rfl
  have hBridge12 : ((1 : Rat) / q11EdgeS000G000082E2AtanMagnitude) = N3.frac (175640710000000000) (81279936754698802649) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS000G000082E2AtanReduced = N3.frac (175640710000000000) (81279936754698802649) := rfl
  have hInt14 : (81279936754698802649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (81279936754698802649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (175640710000000000 : Int) * 81279936754698802649 = (175640710000000000 : Int) * 81279936754698802649 := rfl
  have hBridge17 : ((1 : Rat) / q11EdgeS000G000082E2AtanMagnitude) = q11EdgeS000G000082E2AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS000G000082E2AtanIndex_exact : atIdx q11EdgeS000G000082E2AtanReduced = q11EdgeS000G000082E2AtanIndex := by
  have hBridge1 : q11EdgeS000G000082E2AtanReduced = N3.frac (175640710000000000) (81279936754698802649) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (81279936754698802649 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 81279936754698802648 rfl
  have hInt11 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt12 : (175640710000000000 : Int) * 8 < (1 : Int) * 81279936754698802649 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 79874811074698802648 rfl
  have hBridge13 : q11EdgeS000G000082E2AtanReduced < ((1 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge9] using N3.lt hInt10 hInt11 hInt12
  simp only [atIdx, if_pos hBridge13, q11EdgeS000G000082E2AtanIndex]
theorem q11EdgeS000G000082E2AtanRatio_exact : (q11EdgeS000G000082E2AtanReduced - (q11EdgeS000G000082E2AtanIndex : Rat) / 4) / (1 + q11EdgeS000G000082E2AtanReduced * ((q11EdgeS000G000082E2AtanIndex : Rat) / 4)) = q11EdgeS000G000082E2AtanRatio := by
  have hBridge1 : q11EdgeS000G000082E2AtanReduced = N3.frac (175640710000000000) (81279936754698802649) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge3 : (q11EdgeS000G000082E2AtanIndex : Rat) = (0 : Rat) := by simp only [q11EdgeS000G000082E2AtanIndex, Nat.cast_zero]
  have hBridge4 : (q11EdgeS000G000082E2AtanIndex : Rat) = N3.frac (0) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (0 : Int) * 1 * (1 : Int) = (0 : Int) * 1 * (4 : Int) := rfl
  have hBridge11 : ((q11EdgeS000G000082E2AtanIndex : Rat) / (4 : Rat)) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (81279936754698802649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (81279936754698802649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : ((175640710000000000 : Int) * 1 - (0 : Int) * 81279936754698802649) * (81279936754698802649 : Int) = (175640710000000000 : Int) * 81279936754698802649 * 1 := rfl
  have hBridge16 : (q11EdgeS000G000082E2AtanReduced - ((q11EdgeS000G000082E2AtanIndex : Rat) / (4 : Rat))) = N3.frac (175640710000000000) (81279936754698802649) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (81279936754698802649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (175640710000000000 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 81279936754698802649 * 1 := rfl
  have hBridge22 : (q11EdgeS000G000082E2AtanReduced * ((q11EdgeS000G000082E2AtanIndex : Rat) / (4 : Rat))) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : ((1 : Int) * 1 + (0 : Int) * 1) * (1 : Int) = (1 : Int) * 1 * 1 := rfl
  have hBridge27 : ((1 : Rat) + (q11EdgeS000G000082E2AtanReduced * ((q11EdgeS000G000082E2AtanIndex : Rat) / (4 : Rat)))) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (81279936754698802649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (81279936754698802649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (175640710000000000 : Int) * 1 * (81279936754698802649 : Int) = (175640710000000000 : Int) * 81279936754698802649 * (1 : Int) := rfl
  have hBridge33 : ((q11EdgeS000G000082E2AtanReduced - ((q11EdgeS000G000082E2AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS000G000082E2AtanReduced * ((q11EdgeS000G000082E2AtanIndex : Rat) / (4 : Rat))))) = N3.frac (175640710000000000) (81279936754698802649) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS000G000082E2AtanRatio = N3.frac (175640710000000000) (81279936754698802649) := rfl
  have hInt35 : (81279936754698802649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (81279936754698802649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (175640710000000000 : Int) * 81279936754698802649 = (175640710000000000 : Int) * 81279936754698802649 := rfl
  have hBridge38 : ((q11EdgeS000G000082E2AtanReduced - ((q11EdgeS000G000082E2AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS000G000082E2AtanReduced * ((q11EdgeS000G000082E2AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS000G000082E2AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS000G000082E2AtanDown_exact : rdn q11EdgeS000G000082E2AtanRatio = q11EdgeS000G000082E2AtanDown := by
  have hBridge1 : q11EdgeS000G000082E2AtanRatio = N3.frac (175640710000000000) (81279936754698802649) := rfl
  have hInt2 : 0 < (81279936754698802649 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : (2375973833 : Int) * 81279936754698802649 ≤ (175640710000000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 78773066069544916383 rfl
  have hInt4 : (175640710000000000 : Int) * 1099511627776 < ((2375973833 : Int)+1) * 81279936754698802649 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2506870685153886265 rfl
  have hBridge5 : (rdn q11EdgeS000G000082E2AtanRatio) = N3.frac (2375973833) 1099511627776 := root129_rdn_cert (2375973833 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS000G000082E2AtanDown = N3.frac (2375973833) (1099511627776) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (2375973833 : Int) * 1099511627776 = (2375973833 : Int) * 1099511627776 := rfl
  have hBridge10 : (rdn q11EdgeS000G000082E2AtanRatio) = q11EdgeS000G000082E2AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS000G000082E2AtanUp_exact : rup q11EdgeS000G000082E2AtanRatio = q11EdgeS000G000082E2AtanUp := by
  have hBridge1 : q11EdgeS000G000082E2AtanRatio = N3.frac (175640710000000000) (81279936754698802649) := rfl
  have hInt2 : 0 < (81279936754698802649 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : ((2375973834 : Int)-1) * 81279936754698802649 < (175640710000000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 78773066069544916382 rfl
  have hInt4 : (175640710000000000 : Int) * 1099511627776 ≤ (2375973834 : Int) * 81279936754698802649 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2506870685153886266 rfl
  have hBridge5 : (rup q11EdgeS000G000082E2AtanRatio) = N3.frac (2375973834) 1099511627776 := root129_rup_cert (2375973834 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS000G000082E2AtanUp = N3.frac (1187986917) (549755813888) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (2375973834 : Int) * 549755813888 = (1187986917 : Int) * 1099511627776 := rfl
  have hBridge10 : (rup q11EdgeS000G000082E2AtanRatio) = q11EdgeS000G000082E2AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS000G000082E2AtanH0 : Rat := ((8947481900407235143929549260093349104694207403154351829064854077480909678370272816694970487928337953603411302296281522383893 : Rat) / (3465 * 2 ^ 400))
def q11EdgeS000G000082E2AtanH1 : Rat := ((2467058114324358871775489156001042778378870729627827185274578461912228481751324453234566993930614523 : Rat) / (3465 * 2 ^ 320))
def q11EdgeS000G000082E2AtanH2 : Rat := ((1224420931886707363435186691841503046721249390666794281648542488868426285813 : Rat) / (3465 * 2 ^ 240))
def q11EdgeS000G000082E2AtanH3 : Rat := ((144688136596599853818687037016022203246185857161119 : Rat) / (693 * 2 ^ 160))
def q11EdgeS000G000082E2AtanH4 : Rat := ((13298133208496025015360935 : Rat) / (99 * 2 ^ 80))
def q11EdgeS000G000082E2AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS000G000082E2AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS000G000082E2AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS000G000082E2AtanP1 : Rat := ((5645251655100711889 : Rat) / (1 * 2 ^ 80))
def q11EdgeS000G000082E2AtanP2 : Rat := ((31868866249417326941120995474585948321 : Rat) / (1 * 2 ^ 160))
def q11EdgeS000G000082E2AtanP3 : Rat := ((179907769940706381420306551403724722430675723603264288369 : Rat) / (1 * 2 ^ 240))
def q11EdgeS000G000082E2AtanP4 : Rat := ((1015624636023250802938552767586413138217132469871644310988021133742882719041 : Rat) / (1 * 2 ^ 320))
def q11EdgeS000G000082E2AtanP5 : Rat := ((5733456657471314689377782910806737524183816462781403187380469876532692078888272621795075378449 : Rat) / (1 * 2 ^ 400))
def q11EdgeS000G000082E2AtanP6 : Rat := ((32366805685038134615709301963143137145128557460720697585977885994245533702922615767800013306726933195355988680161 : Rat) / (1 * 2 ^ 480))
theorem q11EdgeS000G000082E2AtanH6_exact : hsum (-q11EdgeS000G000082E2AtanDown ^ 2) 6 0 = q11EdgeS000G000082E2AtanH6 := by
  have hBridge1 : q11EdgeS000G000082E2AtanDown = N3.frac (2375973833) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (2375973833 : Int) * (2375973833 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (5645251655100711889 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS000G000082E2AtanDown * q11EdgeS000G000082E2AtanDown) = N3.frac (5645251655100711889) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G000082E2AtanDown ^ 2) = (q11EdgeS000G000082E2AtanDown * q11EdgeS000G000082E2AtanDown) := pow_two q11EdgeS000G000082E2AtanDown
  have hBridge8 : (q11EdgeS000G000082E2AtanDown ^ 2) = N3.frac (5645251655100711889) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G000082E2AtanDown ^ 2)) = N3.frac (-5645251655100711889) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (5645251655100711889) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G000082E2AtanH6 = N3.frac (0) (1) := rfl
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge15 : (0 : Rat) = q11EdgeS000G000082E2AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS000G000082E2AtanH5_exact : hsum (-q11EdgeS000G000082E2AtanDown ^ 2) 5 1 = q11EdgeS000G000082E2AtanH5 := by
  have hBridge1 : q11EdgeS000G000082E2AtanDown = N3.frac (2375973833) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (2375973833 : Int) * (2375973833 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (5645251655100711889 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS000G000082E2AtanDown * q11EdgeS000G000082E2AtanDown) = N3.frac (5645251655100711889) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G000082E2AtanDown ^ 2) = (q11EdgeS000G000082E2AtanDown * q11EdgeS000G000082E2AtanDown) := pow_two q11EdgeS000G000082E2AtanDown
  have hBridge8 : (q11EdgeS000G000082E2AtanDown ^ 2) = N3.frac (5645251655100711889) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G000082E2AtanDown ^ 2)) = N3.frac (-5645251655100711889) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (5645251655100711889) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G000082E2AtanH5 = N3.frac (1) (11) := rfl
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G000082E2AtanH6 = N3.frac (0) (1) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (-5645251655100711889 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS000G000082E2AtanDown ^ 2)) * q11EdgeS000G000082E2AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS000G000082E2AtanDown ^ 2)) * q11EdgeS000G000082E2AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS000G000082E2AtanDown ^ 2)) * q11EdgeS000G000082E2AtanH6)) = q11EdgeS000G000082E2AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G000082E2AtanDown ^ 2) 5 0 q11EdgeS000G000082E2AtanH6 q11EdgeS000G000082E2AtanH5 q11EdgeS000G000082E2AtanH6_exact hBridge33
private theorem root158SharedFracBridge_6507ce18c04365ae : q11EdgeS000G000082E2AtanH4 = N3.frac (13298133208496025015360935) (((99 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS000G000082E2AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G000082E2AtanH4_exact : hsum (-q11EdgeS000G000082E2AtanDown ^ 2) 4 2 = q11EdgeS000G000082E2AtanH4 := by
  have hBridge1 : q11EdgeS000G000082E2AtanDown = N3.frac (2375973833) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (2375973833 : Int) * (2375973833 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (5645251655100711889 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS000G000082E2AtanDown * q11EdgeS000G000082E2AtanDown) = N3.frac (5645251655100711889) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G000082E2AtanDown ^ 2) = (q11EdgeS000G000082E2AtanDown * q11EdgeS000G000082E2AtanDown) := pow_two q11EdgeS000G000082E2AtanDown
  have hBridge8 : (q11EdgeS000G000082E2AtanDown ^ 2) = N3.frac (5645251655100711889) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G000082E2AtanDown ^ 2)) = N3.frac (-5645251655100711889) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (5645251655100711889) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G000082E2AtanH4 = N3.frac (13298133208496025015360935) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_6507ce18c04365ae
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G000082E2AtanH5 = N3.frac (1) (11) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-5645251655100711889 : Int) * (1 : Int) * (((11 * 2 ^ 80 : Nat) : Int) : Int) = (-5645251655100711889 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS000G000082E2AtanDown ^ 2)) * q11EdgeS000G000082E2AtanH5) = N3.frac (-5645251655100711889) (((11 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 80 : Nat) : Int) + (-5645251655100711889 : Int) * 9) * (((99 * 2 ^ 80 : Nat) : Int) : Int) = (13298133208496025015360935 : Int) * 9 * ((11 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS000G000082E2AtanDown ^ 2)) * q11EdgeS000G000082E2AtanH5)) = N3.frac (13298133208496025015360935) (((99 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (13298133208496025015360935 : Int) * ((99 * 2 ^ 80 : Nat) : Int) = (13298133208496025015360935 : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS000G000082E2AtanDown ^ 2)) * q11EdgeS000G000082E2AtanH5)) = q11EdgeS000G000082E2AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G000082E2AtanDown ^ 2) 4 1 q11EdgeS000G000082E2AtanH5 q11EdgeS000G000082E2AtanH4 q11EdgeS000G000082E2AtanH5_exact hBridge33
private theorem root158SharedFracBridge_2ffd6abf3f24a87b : q11EdgeS000G000082E2AtanH3 = N3.frac (144688136596599853818687037016022203246185857161119) (((693 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS000G000082E2AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G000082E2AtanH3_exact : hsum (-q11EdgeS000G000082E2AtanDown ^ 2) 3 3 = q11EdgeS000G000082E2AtanH3 := by
  have hBridge1 : q11EdgeS000G000082E2AtanDown = N3.frac (2375973833) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (2375973833 : Int) * (2375973833 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (5645251655100711889 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS000G000082E2AtanDown * q11EdgeS000G000082E2AtanDown) = N3.frac (5645251655100711889) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G000082E2AtanDown ^ 2) = (q11EdgeS000G000082E2AtanDown * q11EdgeS000G000082E2AtanDown) := pow_two q11EdgeS000G000082E2AtanDown
  have hBridge8 : (q11EdgeS000G000082E2AtanDown ^ 2) = N3.frac (5645251655100711889) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G000082E2AtanDown ^ 2)) = N3.frac (-5645251655100711889) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (5645251655100711889) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G000082E2AtanH3 = N3.frac (144688136596599853818687037016022203246185857161119) (((693 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_2ffd6abf3f24a87b
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G000082E2AtanH4 = N3.frac (13298133208496025015360935) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_6507ce18c04365ae
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((99 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt23 : (-5645251655100711889 : Int) * (13298133208496025015360935 : Int) * (((99 * 2 ^ 160 : Nat) : Int) : Int) = (-75071308505011925394488984259385678780656215 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS000G000082E2AtanDown ^ 2)) * q11EdgeS000G000082E2AtanH4) = N3.frac (-75071308505011925394488984259385678780656215) (((99 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((99 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt27 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt28 : ((1 : Int) * ((99 * 2 ^ 160 : Nat) : Int) + (-75071308505011925394488984259385678780656215 : Int) * 7) * (((693 * 2 ^ 160 : Nat) : Int) : Int) = (144688136596599853818687037016022203246185857161119 : Int) * 7 * ((99 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS000G000082E2AtanDown ^ 2)) * q11EdgeS000G000082E2AtanH4)) = N3.frac (144688136596599853818687037016022203246185857161119) (((693 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt31 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt32 : (144688136596599853818687037016022203246185857161119 : Int) * ((693 * 2 ^ 160 : Nat) : Int) = (144688136596599853818687037016022203246185857161119 : Int) * ((693 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS000G000082E2AtanDown ^ 2)) * q11EdgeS000G000082E2AtanH4)) = q11EdgeS000G000082E2AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G000082E2AtanDown ^ 2) 3 2 q11EdgeS000G000082E2AtanH4 q11EdgeS000G000082E2AtanH3 q11EdgeS000G000082E2AtanH4_exact hBridge33
private theorem root158SharedFracBridge_d64e737930ff9237 : q11EdgeS000G000082E2AtanH2 = N3.frac (1224420931886707363435186691841503046721249390666794281648542488868426285813) (((3465 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS000G000082E2AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G000082E2AtanH2_exact : hsum (-q11EdgeS000G000082E2AtanDown ^ 2) 2 4 = q11EdgeS000G000082E2AtanH2 := by
  have hBridge1 : q11EdgeS000G000082E2AtanDown = N3.frac (2375973833) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (2375973833 : Int) * (2375973833 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (5645251655100711889 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS000G000082E2AtanDown * q11EdgeS000G000082E2AtanDown) = N3.frac (5645251655100711889) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G000082E2AtanDown ^ 2) = (q11EdgeS000G000082E2AtanDown * q11EdgeS000G000082E2AtanDown) := pow_two q11EdgeS000G000082E2AtanDown
  have hBridge8 : (q11EdgeS000G000082E2AtanDown ^ 2) = N3.frac (5645251655100711889) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G000082E2AtanDown ^ 2)) = N3.frac (-5645251655100711889) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (5645251655100711889) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G000082E2AtanH2 = N3.frac (1224420931886707363435186691841503046721249390666794281648542488868426285813) (((3465 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_d64e737930ff9237
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G000082E2AtanH3 = N3.frac (144688136596599853818687037016022203246185857161119) (((693 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_2ffd6abf3f24a87b
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt22 : (((693 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt23 : (-5645251655100711889 : Int) * (144688136596599853818687037016022203246185857161119 : Int) * (((693 * 2 ^ 240 : Nat) : Int) : Int) = (-816800942595393207695234667896949439389973601931265946121725471843791 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((693 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS000G000082E2AtanDown ^ 2)) * q11EdgeS000G000082E2AtanH3) = N3.frac (-816800942595393207695234667896949439389973601931265946121725471843791) (((693 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((693 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt27 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((693 * 2 ^ 240 : Nat) : Int) + (-816800942595393207695234667896949439389973601931265946121725471843791 : Int) * 5) * (((3465 * 2 ^ 240 : Nat) : Int) : Int) = (1224420931886707363435186691841503046721249390666794281648542488868426285813 : Int) * 5 * ((693 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS000G000082E2AtanDown ^ 2)) * q11EdgeS000G000082E2AtanH3)) = N3.frac (1224420931886707363435186691841503046721249390666794281648542488868426285813) (((3465 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (1224420931886707363435186691841503046721249390666794281648542488868426285813 : Int) * ((3465 * 2 ^ 240 : Nat) : Int) = (1224420931886707363435186691841503046721249390666794281648542488868426285813 : Int) * ((3465 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS000G000082E2AtanDown ^ 2)) * q11EdgeS000G000082E2AtanH3)) = q11EdgeS000G000082E2AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G000082E2AtanDown ^ 2) 2 3 q11EdgeS000G000082E2AtanH3 q11EdgeS000G000082E2AtanH2 q11EdgeS000G000082E2AtanH3_exact hBridge33
private theorem root158SharedFracBridge_03380ee4265ea812 : q11EdgeS000G000082E2AtanH1 = N3.frac (2467058114324358871775489156001042778378870729627827185274578461912228481751324453234566993930614523) (((3465 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS000G000082E2AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G000082E2AtanH1_exact : hsum (-q11EdgeS000G000082E2AtanDown ^ 2) 1 5 = q11EdgeS000G000082E2AtanH1 := by
  have hBridge1 : q11EdgeS000G000082E2AtanDown = N3.frac (2375973833) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (2375973833 : Int) * (2375973833 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (5645251655100711889 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS000G000082E2AtanDown * q11EdgeS000G000082E2AtanDown) = N3.frac (5645251655100711889) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G000082E2AtanDown ^ 2) = (q11EdgeS000G000082E2AtanDown * q11EdgeS000G000082E2AtanDown) := pow_two q11EdgeS000G000082E2AtanDown
  have hBridge8 : (q11EdgeS000G000082E2AtanDown ^ 2) = N3.frac (5645251655100711889) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G000082E2AtanDown ^ 2)) = N3.frac (-5645251655100711889) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (5645251655100711889) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G000082E2AtanH1 = N3.frac (2467058114324358871775489156001042778378870729627827185274578461912228481751324453234566993930614523) (((3465 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_03380ee4265ea812
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G000082E2AtanH2 = N3.frac (1224420931886707363435186691841503046721249390666794281648542488868426285813) (((3465 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_d64e737930ff9237
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-5645251655100711889 : Int) * (1224420931886707363435186691841503046721249390666794281648542488868426285813 : Int) * (((3465 * 2 ^ 320 : Nat) : Int) : Int) = (-6912164292273390760914624789913987252993694106764014254595122435301525315382041954216481130757 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((3465 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS000G000082E2AtanDown ^ 2)) * q11EdgeS000G000082E2AtanH2) = N3.frac (-6912164292273390760914624789913987252993694106764014254595122435301525315382041954216481130757) (((3465 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 320 : Nat) : Int) + (-6912164292273390760914624789913987252993694106764014254595122435301525315382041954216481130757 : Int) * 3) * (((3465 * 2 ^ 320 : Nat) : Int) : Int) = (2467058114324358871775489156001042778378870729627827185274578461912228481751324453234566993930614523 : Int) * 3 * ((3465 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS000G000082E2AtanDown ^ 2)) * q11EdgeS000G000082E2AtanH2)) = N3.frac (2467058114324358871775489156001042778378870729627827185274578461912228481751324453234566993930614523) (((3465 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (2467058114324358871775489156001042778378870729627827185274578461912228481751324453234566993930614523 : Int) * ((3465 * 2 ^ 320 : Nat) : Int) = (2467058114324358871775489156001042778378870729627827185274578461912228481751324453234566993930614523 : Int) * ((3465 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS000G000082E2AtanDown ^ 2)) * q11EdgeS000G000082E2AtanH2)) = q11EdgeS000G000082E2AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G000082E2AtanDown ^ 2) 1 4 q11EdgeS000G000082E2AtanH2 q11EdgeS000G000082E2AtanH1 q11EdgeS000G000082E2AtanH2_exact hBridge33
private theorem root158SharedFracBridge_3c3526ddc14c20dc : q11EdgeS000G000082E2AtanH0 = N3.frac (8947481900407235143929549260093349104694207403154351829064854077480909678370272816694970487928337953603411302296281522383893) (((3465 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS000G000082E2AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G000082E2AtanH0_exact : hsum (-q11EdgeS000G000082E2AtanDown ^ 2) 0 6 = q11EdgeS000G000082E2AtanH0 := by
  have hBridge1 : q11EdgeS000G000082E2AtanDown = N3.frac (2375973833) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (2375973833 : Int) * (2375973833 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (5645251655100711889 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS000G000082E2AtanDown * q11EdgeS000G000082E2AtanDown) = N3.frac (5645251655100711889) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G000082E2AtanDown ^ 2) = (q11EdgeS000G000082E2AtanDown * q11EdgeS000G000082E2AtanDown) := pow_two q11EdgeS000G000082E2AtanDown
  have hBridge8 : (q11EdgeS000G000082E2AtanDown ^ 2) = N3.frac (5645251655100711889) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G000082E2AtanDown ^ 2)) = N3.frac (-5645251655100711889) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (5645251655100711889) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G000082E2AtanH0 = N3.frac (8947481900407235143929549260093349104694207403154351829064854077480909678370272816694970487928337953603411302296281522383893) (((3465 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_3c3526ddc14c20dc
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G000082E2AtanH1 = N3.frac (2467058114324358871775489156001042778378870729627827185274578461912228481751324453234566993930614523) (((3465 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_03380ee4265ea812
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-5645251655100711889 : Int) * (2467058114324358871775489156001042778378870729627827185274578461912228481751324453234566993930614523 : Int) * (((3465 * 2 ^ 400 : Nat) : Int) : Int) = (-13927163903119228210670897087039858223168998907642893380592932434331918081922696750661187339632321993188589288542163947 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((3465 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS000G000082E2AtanDown ^ 2)) * q11EdgeS000G000082E2AtanH1) = N3.frac (-13927163903119228210670897087039858223168998907642893380592932434331918081922696750661187339632321993188589288542163947) (((3465 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 400 : Nat) : Int) + (-13927163903119228210670897087039858223168998907642893380592932434331918081922696750661187339632321993188589288542163947 : Int) * 1) * (((3465 * 2 ^ 400 : Nat) : Int) : Int) = (8947481900407235143929549260093349104694207403154351829064854077480909678370272816694970487928337953603411302296281522383893 : Int) * 1 * ((3465 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS000G000082E2AtanDown ^ 2)) * q11EdgeS000G000082E2AtanH1)) = N3.frac (8947481900407235143929549260093349104694207403154351829064854077480909678370272816694970487928337953603411302296281522383893) (((3465 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (8947481900407235143929549260093349104694207403154351829064854077480909678370272816694970487928337953603411302296281522383893 : Int) * ((3465 * 2 ^ 400 : Nat) : Int) = (8947481900407235143929549260093349104694207403154351829064854077480909678370272816694970487928337953603411302296281522383893 : Int) * ((3465 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS000G000082E2AtanDown ^ 2)) * q11EdgeS000G000082E2AtanH1)) = q11EdgeS000G000082E2AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G000082E2AtanDown ^ 2) 0 5 q11EdgeS000G000082E2AtanH1 q11EdgeS000G000082E2AtanH0 q11EdgeS000G000082E2AtanH1_exact hBridge33
theorem q11EdgeS000G000082E2AtanP0_exact : (q11EdgeS000G000082E2AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS000G000082E2AtanP0 := by
  have hBridge1 : q11EdgeS000G000082E2AtanP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS000G000082E2AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_f4a658111ac05d17 : q11EdgeS000G000082E2AtanP1 = N3.frac (5645251655100711889) (((1 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS000G000082E2AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G000082E2AtanP1_exact : (q11EdgeS000G000082E2AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS000G000082E2AtanP1 := by
  have hBridge1 : q11EdgeS000G000082E2AtanP1 = N3.frac (5645251655100711889) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_f4a658111ac05d17
  have hBridge2 : q11EdgeS000G000082E2AtanP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS000G000082E2AtanDown = N3.frac (2375973833) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (2375973833 : Int) * (2375973833 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (5645251655100711889 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS000G000082E2AtanDown * q11EdgeS000G000082E2AtanDown) = N3.frac (5645251655100711889) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G000082E2AtanDown ^ 2) = (q11EdgeS000G000082E2AtanDown * q11EdgeS000G000082E2AtanDown) := pow_two q11EdgeS000G000082E2AtanDown
  have hBridge10 : (q11EdgeS000G000082E2AtanDown ^ 2) = N3.frac (5645251655100711889) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (5645251655100711889 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (5645251655100711889 : Int) * 1 * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G000082E2AtanP0 * (q11EdgeS000G000082E2AtanDown ^ 2)) = N3.frac (5645251655100711889) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (5645251655100711889 : Int) * ((1 * 2 ^ 80 : Nat) : Int) = (5645251655100711889 : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G000082E2AtanP0 * (q11EdgeS000G000082E2AtanDown ^ 2)) = q11EdgeS000G000082E2AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G000082E2AtanDown ^ 2) 0 q11EdgeS000G000082E2AtanP0 q11EdgeS000G000082E2AtanP1 q11EdgeS000G000082E2AtanP0_exact hBridge19
private theorem root158SharedFracBridge_6a5ce3a352d65ada : q11EdgeS000G000082E2AtanP2 = N3.frac (31868866249417326941120995474585948321) (((1 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS000G000082E2AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G000082E2AtanP2_exact : (q11EdgeS000G000082E2AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS000G000082E2AtanP2 := by
  have hBridge1 : q11EdgeS000G000082E2AtanP2 = N3.frac (31868866249417326941120995474585948321) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_6a5ce3a352d65ada
  have hBridge2 : q11EdgeS000G000082E2AtanP1 = N3.frac (5645251655100711889) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_f4a658111ac05d17
  have hBridge3 : q11EdgeS000G000082E2AtanDown = N3.frac (2375973833) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (2375973833 : Int) * (2375973833 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (5645251655100711889 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS000G000082E2AtanDown * q11EdgeS000G000082E2AtanDown) = N3.frac (5645251655100711889) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G000082E2AtanDown ^ 2) = (q11EdgeS000G000082E2AtanDown * q11EdgeS000G000082E2AtanDown) := pow_two q11EdgeS000G000082E2AtanDown
  have hBridge10 : (q11EdgeS000G000082E2AtanDown ^ 2) = N3.frac (5645251655100711889) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (5645251655100711889 : Int) * (5645251655100711889 : Int) * (((1 * 2 ^ 160 : Nat) : Int) : Int) = (31868866249417326941120995474585948321 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G000082E2AtanP1 * (q11EdgeS000G000082E2AtanDown ^ 2)) = N3.frac (31868866249417326941120995474585948321) (((1 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (31868866249417326941120995474585948321 : Int) * ((1 * 2 ^ 160 : Nat) : Int) = (31868866249417326941120995474585948321 : Int) * ((1 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G000082E2AtanP1 * (q11EdgeS000G000082E2AtanDown ^ 2)) = q11EdgeS000G000082E2AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G000082E2AtanDown ^ 2) 1 q11EdgeS000G000082E2AtanP1 q11EdgeS000G000082E2AtanP2 q11EdgeS000G000082E2AtanP1_exact hBridge19
private theorem root158SharedFracBridge_227ec7ffc2d4bbc5 : q11EdgeS000G000082E2AtanP3 = N3.frac (179907769940706381420306551403724722430675723603264288369) (((1 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS000G000082E2AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G000082E2AtanP3_exact : (q11EdgeS000G000082E2AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS000G000082E2AtanP3 := by
  have hBridge1 : q11EdgeS000G000082E2AtanP3 = N3.frac (179907769940706381420306551403724722430675723603264288369) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_227ec7ffc2d4bbc5
  have hBridge2 : q11EdgeS000G000082E2AtanP2 = N3.frac (31868866249417326941120995474585948321) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_6a5ce3a352d65ada
  have hBridge3 : q11EdgeS000G000082E2AtanDown = N3.frac (2375973833) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (2375973833 : Int) * (2375973833 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (5645251655100711889 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS000G000082E2AtanDown * q11EdgeS000G000082E2AtanDown) = N3.frac (5645251655100711889) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G000082E2AtanDown ^ 2) = (q11EdgeS000G000082E2AtanDown * q11EdgeS000G000082E2AtanDown) := pow_two q11EdgeS000G000082E2AtanDown
  have hBridge10 : (q11EdgeS000G000082E2AtanDown ^ 2) = N3.frac (5645251655100711889) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (31868866249417326941120995474585948321 : Int) * (5645251655100711889 : Int) * (((1 * 2 ^ 240 : Nat) : Int) : Int) = (179907769940706381420306551403724722430675723603264288369 : Int) * ((1 * 2 ^ 160 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G000082E2AtanP2 * (q11EdgeS000G000082E2AtanDown ^ 2)) = N3.frac (179907769940706381420306551403724722430675723603264288369) (((1 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (179907769940706381420306551403724722430675723603264288369 : Int) * ((1 * 2 ^ 240 : Nat) : Int) = (179907769940706381420306551403724722430675723603264288369 : Int) * ((1 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G000082E2AtanP2 * (q11EdgeS000G000082E2AtanDown ^ 2)) = q11EdgeS000G000082E2AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G000082E2AtanDown ^ 2) 2 q11EdgeS000G000082E2AtanP2 q11EdgeS000G000082E2AtanP3 q11EdgeS000G000082E2AtanP2_exact hBridge19
private theorem root158SharedFracBridge_e011a07dd10ec72f : q11EdgeS000G000082E2AtanP4 = N3.frac (1015624636023250802938552767586413138217132469871644310988021133742882719041) (((1 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS000G000082E2AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G000082E2AtanP4_exact : (q11EdgeS000G000082E2AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS000G000082E2AtanP4 := by
  have hBridge1 : q11EdgeS000G000082E2AtanP4 = N3.frac (1015624636023250802938552767586413138217132469871644310988021133742882719041) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_e011a07dd10ec72f
  have hBridge2 : q11EdgeS000G000082E2AtanP3 = N3.frac (179907769940706381420306551403724722430675723603264288369) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_227ec7ffc2d4bbc5
  have hBridge3 : q11EdgeS000G000082E2AtanDown = N3.frac (2375973833) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (2375973833 : Int) * (2375973833 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (5645251655100711889 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS000G000082E2AtanDown * q11EdgeS000G000082E2AtanDown) = N3.frac (5645251655100711889) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G000082E2AtanDown ^ 2) = (q11EdgeS000G000082E2AtanDown * q11EdgeS000G000082E2AtanDown) := pow_two q11EdgeS000G000082E2AtanDown
  have hBridge10 : (q11EdgeS000G000082E2AtanDown ^ 2) = N3.frac (5645251655100711889) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (179907769940706381420306551403724722430675723603264288369 : Int) * (5645251655100711889 : Int) * (((1 * 2 ^ 320 : Nat) : Int) : Int) = (1015624636023250802938552767586413138217132469871644310988021133742882719041 : Int) * ((1 * 2 ^ 240 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G000082E2AtanP3 * (q11EdgeS000G000082E2AtanDown ^ 2)) = N3.frac (1015624636023250802938552767586413138217132469871644310988021133742882719041) (((1 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (1015624636023250802938552767586413138217132469871644310988021133742882719041 : Int) * ((1 * 2 ^ 320 : Nat) : Int) = (1015624636023250802938552767586413138217132469871644310988021133742882719041 : Int) * ((1 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G000082E2AtanP3 * (q11EdgeS000G000082E2AtanDown ^ 2)) = q11EdgeS000G000082E2AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G000082E2AtanDown ^ 2) 3 q11EdgeS000G000082E2AtanP3 q11EdgeS000G000082E2AtanP4 q11EdgeS000G000082E2AtanP3_exact hBridge19
private theorem root158SharedFracBridge_4e8879f330c5d08a : q11EdgeS000G000082E2AtanP5 = N3.frac (5733456657471314689377782910806737524183816462781403187380469876532692078888272621795075378449) (((1 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS000G000082E2AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G000082E2AtanP5_exact : (q11EdgeS000G000082E2AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS000G000082E2AtanP5 := by
  have hBridge1 : q11EdgeS000G000082E2AtanP5 = N3.frac (5733456657471314689377782910806737524183816462781403187380469876532692078888272621795075378449) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_4e8879f330c5d08a
  have hBridge2 : q11EdgeS000G000082E2AtanP4 = N3.frac (1015624636023250802938552767586413138217132469871644310988021133742882719041) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_e011a07dd10ec72f
  have hBridge3 : q11EdgeS000G000082E2AtanDown = N3.frac (2375973833) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (2375973833 : Int) * (2375973833 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (5645251655100711889 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS000G000082E2AtanDown * q11EdgeS000G000082E2AtanDown) = N3.frac (5645251655100711889) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G000082E2AtanDown ^ 2) = (q11EdgeS000G000082E2AtanDown * q11EdgeS000G000082E2AtanDown) := pow_two q11EdgeS000G000082E2AtanDown
  have hBridge10 : (q11EdgeS000G000082E2AtanDown ^ 2) = N3.frac (5645251655100711889) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1015624636023250802938552767586413138217132469871644310988021133742882719041 : Int) * (5645251655100711889 : Int) * (((1 * 2 ^ 400 : Nat) : Int) : Int) = (5733456657471314689377782910806737524183816462781403187380469876532692078888272621795075378449 : Int) * ((1 * 2 ^ 320 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G000082E2AtanP4 * (q11EdgeS000G000082E2AtanDown ^ 2)) = N3.frac (5733456657471314689377782910806737524183816462781403187380469876532692078888272621795075378449) (((1 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (5733456657471314689377782910806737524183816462781403187380469876532692078888272621795075378449 : Int) * ((1 * 2 ^ 400 : Nat) : Int) = (5733456657471314689377782910806737524183816462781403187380469876532692078888272621795075378449 : Int) * ((1 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G000082E2AtanP4 * (q11EdgeS000G000082E2AtanDown ^ 2)) = q11EdgeS000G000082E2AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G000082E2AtanDown ^ 2) 4 q11EdgeS000G000082E2AtanP4 q11EdgeS000G000082E2AtanP5 q11EdgeS000G000082E2AtanP4_exact hBridge19
private theorem root158SharedFracBridge_d76953f0922da85f : q11EdgeS000G000082E2AtanP6 = N3.frac (32366805685038134615709301963143137145128557460720697585977885994245533702922615767800013306726933195355988680161) (((1 * 2 ^ 480 : Nat) : Int)) := by simp only [q11EdgeS000G000082E2AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G000082E2AtanP6_exact : (q11EdgeS000G000082E2AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS000G000082E2AtanP6 := by
  have hBridge1 : q11EdgeS000G000082E2AtanP6 = N3.frac (32366805685038134615709301963143137145128557460720697585977885994245533702922615767800013306726933195355988680161) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_d76953f0922da85f
  have hBridge2 : q11EdgeS000G000082E2AtanP5 = N3.frac (5733456657471314689377782910806737524183816462781403187380469876532692078888272621795075378449) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_4e8879f330c5d08a
  have hBridge3 : q11EdgeS000G000082E2AtanDown = N3.frac (2375973833) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (2375973833 : Int) * (2375973833 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (5645251655100711889 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS000G000082E2AtanDown * q11EdgeS000G000082E2AtanDown) = N3.frac (5645251655100711889) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G000082E2AtanDown ^ 2) = (q11EdgeS000G000082E2AtanDown * q11EdgeS000G000082E2AtanDown) := pow_two q11EdgeS000G000082E2AtanDown
  have hBridge10 : (q11EdgeS000G000082E2AtanDown ^ 2) = N3.frac (5645251655100711889) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (5733456657471314689377782910806737524183816462781403187380469876532692078888272621795075378449 : Int) * (5645251655100711889 : Int) * (((1 * 2 ^ 480 : Nat) : Int) : Int) = (32366805685038134615709301963143137145128557460720697585977885994245533702922615767800013306726933195355988680161 : Int) * ((1 * 2 ^ 400 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G000082E2AtanP5 * (q11EdgeS000G000082E2AtanDown ^ 2)) = N3.frac (32366805685038134615709301963143137145128557460720697585977885994245533702922615767800013306726933195355988680161) (((1 * 2 ^ 480 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (32366805685038134615709301963143137145128557460720697585977885994245533702922615767800013306726933195355988680161 : Int) * ((1 * 2 ^ 480 : Nat) : Int) = (32366805685038134615709301963143137145128557460720697585977885994245533702922615767800013306726933195355988680161 : Int) * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G000082E2AtanP5 * (q11EdgeS000G000082E2AtanDown ^ 2)) = q11EdgeS000G000082E2AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G000082E2AtanDown ^ 2) 5 q11EdgeS000G000082E2AtanP5 q11EdgeS000G000082E2AtanP6 q11EdgeS000G000082E2AtanP5_exact hBridge19
def q11EdgeS000G000082E2AtanSeries : QI := ⟨((334106932720447702581431395343652690431448324923187153526830342862587790793651186009214091551288313666071167051176091468731133741072627123657201500188635971727 : Rat) / (45045 * 2 ^ 520)), ((334106932861066866030415265406237270583077223708127613476882508279754848205503373609818739432400636241682383869724164848921560345921390327130873985534110842737 : Rat) / (45045 * 2 ^ 520))⟩
def q11EdgeS000G000082E2AtanShifted : QI := ⟨((334106932720447702581431395343652690431448324923187153526830342862587790793651186009214091551288313666071167051176091468731133741072627123657201500188635971727 : Rat) / (45045 * 2 ^ 520)), ((334106932861066866030415265406237270583077223708127613476882508279754848205503373609818739432400636241682383869724164848921560345921390327130873985534110842737 : Rat) / (45045 * 2 ^ 520))⟩
def q11EdgeS000G000082E2AtanPositive : QI := ⟨((4625902011676042049835261159017937531531320423112997257426462362317102569626965977234790747885154154939332084867582776992685004004537945297410232049502321736512211454974124307 : Rat) / (859165191650390625 * 2 ^ 520)), ((4625902011678724147541522715577768061062418373142780389095121695510968441777907562849913287970402737106867160329018784005101294430247133784066021851270883393890474790410624749 : Rat) / (859165191650390625 * 2 ^ 520))⟩
def q11EdgeS000G000082E2AtanValue : QI := ⟨((1724732856043 : Rat) / 1099511627776), ((1724732856045 : Rat) / 1099511627776)⟩
private theorem root158SharedFracBridge_38117535cc135e47 : q11EdgeS000G000082E2AtanSeries.lo = N3.frac (334106932720447702581431395343652690431448324923187153526830342862587790793651186009214091551288313666071167051176091468731133741072627123657201500188635971727) (((45045 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS000G000082E2AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_8315ff610cd6a401 : q11EdgeS000G000082E2AtanSeries.hi = N3.frac (334106932861066866030415265406237270583077223708127613476882508279754848205503373609818739432400636241682383869724164848921560345921390327130873985534110842737) (((45045 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS000G000082E2AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G000082E2AtanSeries_exact : atser q11EdgeS000G000082E2AtanRatio = q11EdgeS000G000082E2AtanSeries := by
  refine q11Atser082_exact q11EdgeS000G000082E2AtanRatio q11EdgeS000G000082E2AtanDown q11EdgeS000G000082E2AtanUp q11EdgeS000G000082E2AtanH0 q11EdgeS000G000082E2AtanP6 q11EdgeS000G000082E2AtanSeries
    q11EdgeS000G000082E2AtanDown_exact q11EdgeS000G000082E2AtanUp_exact q11EdgeS000G000082E2AtanH0_exact q11EdgeS000G000082E2AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G000082E2AtanDown = N3.frac (2375973833) (1099511627776) := rfl
  have hBridge5 : q11EdgeS000G000082E2AtanUp = N3.frac (1187986917) (549755813888) := rfl
  have hBridge6 : q11EdgeS000G000082E2AtanH0 = N3.frac (8947481900407235143929549260093349104694207403154351829064854077480909678370272816694970487928337953603411302296281522383893) (((3465 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_3c3526ddc14c20dc
  have hBridge7 : q11EdgeS000G000082E2AtanP6 = N3.frac (32366805685038134615709301963143137145128557460720697585977885994245533702922615767800013306726933195355988680161) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_d76953f0922da85f
  have hInt8 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt9 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt10 : (0 : Int) * 1099511627776 ≤ (2375973833 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2375973833 rfl
  have hBridge11 : (0 : Rat) ≤ q11EdgeS000G000082E2AtanDown := by simpa only [hBridge1, hBridge4] using N3.le hInt8 hInt9 hInt10
  have hInt12 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt14 : (((3465 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt15 : (2375973833 : Int) * (8947481900407235143929549260093349104694207403154351829064854077480909678370272816694970487928337953603411302296281522383893 : Int) * (((3465 * 2 ^ 440 : Nat) : Int) : Int) = (21258982866608702745854597837466308610087414256569621605933782148057995952844214297538455422024973356942473313792417710385533548671869 : Int) * 1099511627776 * ((3465 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS000G000082E2AtanDown * q11EdgeS000G000082E2AtanH0) = N3.frac (21258982866608702745854597837466308610087414256569621605933782148057995952844214297538455422024973356942473313792417710385533548671869) (((3465 * 2 ^ 440 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hInt17 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt19 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (2375973833 : Int) * (32366805685038134615709301963143137145128557460720697585977885994245533702922615767800013306726933195355988680161 : Int) * (((1 * 2 ^ 520 : Nat) : Int) : Int) = (76902683365446247454056812199123624290355775947709302785789724838984576655263730688206035593834996148504906223906742227113 : Int) * 1099511627776 * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge21 : (q11EdgeS000G000082E2AtanDown * q11EdgeS000G000082E2AtanP6) = N3.frac (76902683365446247454056812199123624290355775947709302785789724838984576655263730688206035593834996148504906223906742227113) (((1 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt23 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt26 : (13 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (76902683365446247454056812199123624290355775947709302785789724838984576655263730688206035593834996148504906223906742227113 : Int) * 1 * (((13 * 2 ^ 520 : Nat) : Int) : Int) = (76902683365446247454056812199123624290355775947709302785789724838984576655263730688206035593834996148504906223906742227113 : Int) * ((1 * 2 ^ 520 : Nat) : Int) * (13 : Int) := rfl
  have hBridge28 : ((q11EdgeS000G000082E2AtanDown * q11EdgeS000G000082E2AtanP6) / (13 : Rat)) = N3.frac (76902683365446247454056812199123624290355775947709302785789724838984576655263730688206035593834996148504906223906742227113) (((13 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge21 hBridge22).trans (N3.div hInt23 hInt26 hInt24 hInt25 hInt27)
  have hInt29 : (((3465 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt30 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt31 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt32 : ((21258982866608702745854597837466308610087414256569621605933782148057995952844214297538455422024973356942473313792417710385533548671869 : Int) * ((13 * 2 ^ 520 : Nat) : Int) - (76902683365446247454056812199123624290355775947709302785789724838984576655263730688206035593834996148504906223906742227113 : Int) * ((3465 * 2 ^ 440 : Nat) : Int)) * (((45045 * 2 ^ 520 : Nat) : Int) : Int) = (334106932720447702581431395343652690431448324923187153526830342862587790793651186009214091551288313666071167051176091468731133741072627123657201500188635971727 : Int) * ((3465 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge33 : ((q11EdgeS000G000082E2AtanDown * q11EdgeS000G000082E2AtanH0) - ((q11EdgeS000G000082E2AtanDown * q11EdgeS000G000082E2AtanP6) / (13 : Rat))) = N3.frac (334106932720447702581431395343652690431448324923187153526830342862587790793651186009214091551288313666071167051176091468731133741072627123657201500188635971727) (((45045 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge28).trans (N3.sub hInt29 hInt30 hInt31 hInt32)
  have hInt34 : (((3465 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt35 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt36 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt37 : ((21258982866608702745854597837466308610087414256569621605933782148057995952844214297538455422024973356942473313792417710385533548671869 : Int) * ((13 * 2 ^ 520 : Nat) : Int) + (76902683365446247454056812199123624290355775947709302785789724838984576655263730688206035593834996148504906223906742227113 : Int) * ((3465 * 2 ^ 440 : Nat) : Int)) * (((45045 * 2 ^ 520 : Nat) : Int) : Int) = (334106932720447702581431395343653223367044047465682010140538882789304122959178503634682397074081447829187388028829760736557799017595936262657333173912269864817 : Int) * ((3465 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge38 : ((q11EdgeS000G000082E2AtanDown * q11EdgeS000G000082E2AtanH0) + ((q11EdgeS000G000082E2AtanDown * q11EdgeS000G000082E2AtanP6) / (13 : Rat))) = N3.frac (334106932720447702581431395343653223367044047465682010140538882789304122959178503634682397074081447829187388028829760736557799017595936262657333173912269864817) (((45045 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge28).trans (N3.add hInt34 hInt35 hInt36 hInt37)
  have hInt39 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((1187986917 : Int) * 1099511627776 - (2375973833 : Int) * 549755813888) * (1099511627776 : Int) = (1 : Int) * 549755813888 * 1099511627776 := rfl
  have hBridge43 : (q11EdgeS000G000082E2AtanUp - q11EdgeS000G000082E2AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt45 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt47 : ((334106932720447702581431395343653223367044047465682010140538882789304122959178503634682397074081447829187388028829760736557799017595936262657333173912269864817 : Int) * 1099511627776 + (1 : Int) * ((45045 * 2 ^ 520 : Nat) : Int)) * (((45045 * 2 ^ 520 : Nat) : Int) : Int) = (334106932861066866030415265406237270583077223708127613476882508279754848205503373609818739432400636241682383869724164848921560345921390327130873985534110842737 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) * 1099511627776 := rfl
  have hBridge48 : (((q11EdgeS000G000082E2AtanDown * q11EdgeS000G000082E2AtanH0) + ((q11EdgeS000G000082E2AtanDown * q11EdgeS000G000082E2AtanP6) / (13 : Rat))) + (q11EdgeS000G000082E2AtanUp - q11EdgeS000G000082E2AtanDown)) = N3.frac (334106932861066866030415265406237270583077223708127613476882508279754848205503373609818739432400636241682383869724164848921560345921390327130873985534110842737) (((45045 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge38 hBridge43).trans (N3.add hInt44 hInt45 hInt46 hInt47)
  have hInt49 : (2 : Nat) * 6 + 1 = 13 := rfl
  have hBridge50 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt49
  have hBridge51 : q11EdgeS000G000082E2AtanSeries.lo = N3.frac (334106932720447702581431395343652690431448324923187153526830342862587790793651186009214091551288313666071167051176091468731133741072627123657201500188635971727) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_38117535cc135e47
  have hBridge52 : q11EdgeS000G000082E2AtanSeries.hi = N3.frac (334106932861066866030415265406237270583077223708127613476882508279754848205503373609818739432400636241682383869724164848921560345921390327130873985534110842737) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_8315ff610cd6a401
  have hInt53 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt54 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt55 : (334106932720447702581431395343652690431448324923187153526830342862587790793651186009214091551288313666071167051176091468731133741072627123657201500188635971727 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) = (334106932720447702581431395343652690431448324923187153526830342862587790793651186009214091551288313666071167051176091468731133741072627123657201500188635971727 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge56 : ((q11EdgeS000G000082E2AtanDown * q11EdgeS000G000082E2AtanH0) - ((q11EdgeS000G000082E2AtanDown * q11EdgeS000G000082E2AtanP6) / (13 : Rat))) = q11EdgeS000G000082E2AtanSeries.lo := by simpa only [hBridge33, hBridge51] using N3.eq hInt53 hInt54 hInt55
  have hInt57 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt58 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt59 : (334106932861066866030415265406237270583077223708127613476882508279754848205503373609818739432400636241682383869724164848921560345921390327130873985534110842737 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) = (334106932861066866030415265406237270583077223708127613476882508279754848205503373609818739432400636241682383869724164848921560345921390327130873985534110842737 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge60 : (((q11EdgeS000G000082E2AtanDown * q11EdgeS000G000082E2AtanH0) + ((q11EdgeS000G000082E2AtanDown * q11EdgeS000G000082E2AtanP6) / (13 : Rat))) + (q11EdgeS000G000082E2AtanUp - q11EdgeS000G000082E2AtanDown)) = q11EdgeS000G000082E2AtanSeries.hi := by simpa only [hBridge48, hBridge52] using N3.eq hInt57 hInt58 hInt59
  simp only [q11QIFields082, q11AtserFinish082, abs_of_nonneg hBridge11, nAtan, hBridge50]
  exact ⟨hBridge56, hBridge60⟩
private theorem root158SharedFracBridge_7df19cb7d6ef0725 : q11EdgeS000G000082E2AtanShifted.lo = N3.frac (334106932720447702581431395343652690431448324923187153526830342862587790793651186009214091551288313666071167051176091468731133741072627123657201500188635971727) (((45045 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS000G000082E2AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_df2047034c505f06 : q11EdgeS000G000082E2AtanShifted.hi = N3.frac (334106932861066866030415265406237270583077223708127613476882508279754848205503373609818739432400636241682383869724164848921560345921390327130873985534110842737) (((45045 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS000G000082E2AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G000082E2AtanShifted_exact : atanS q11EdgeS000G000082E2AtanReduced = q11EdgeS000G000082E2AtanShifted := by
  refine q11AtanS082_exact q11EdgeS000G000082E2AtanReduced q11EdgeS000G000082E2AtanRatio q11EdgeS000G000082E2AtanIndex q11EdgeS000G000082E2AtanSeries q11EdgeS000G000082E2AtanShifted
    q11EdgeS000G000082E2AtanIndex_exact q11EdgeS000G000082E2AtanRatio_exact q11EdgeS000G000082E2AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G000082E2AtanSeries.lo = N3.frac (334106932720447702581431395343652690431448324923187153526830342862587790793651186009214091551288313666071167051176091468731133741072627123657201500188635971727) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_38117535cc135e47
  have hBridge5 : q11EdgeS000G000082E2AtanSeries.hi = N3.frac (334106932861066866030415265406237270583077223708127613476882508279754848205503373609818739432400636241682383869724164848921560345921390327130873985534110842737) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_8315ff610cd6a401
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt8 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt9 : ((0 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) + (334106932720447702581431395343652690431448324923187153526830342862587790793651186009214091551288313666071167051176091468731133741072627123657201500188635971727 : Int) * 1) * (((45045 * 2 ^ 520 : Nat) : Int) : Int) = (334106932720447702581431395343652690431448324923187153526830342862587790793651186009214091551288313666071167051176091468731133741072627123657201500188635971727 : Int) * 1 * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge10 : ((0 : Rat) + q11EdgeS000G000082E2AtanSeries.lo) = N3.frac (334106932720447702581431395343652690431448324923187153526830342862587790793651186009214091551288313666071167051176091468731133741072627123657201500188635971727) (((45045 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge4).trans (N3.add hInt6 hInt7 hInt8 hInt9)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt13 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt14 : ((0 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) + (334106932861066866030415265406237270583077223708127613476882508279754848205503373609818739432400636241682383869724164848921560345921390327130873985534110842737 : Int) * 1) * (((45045 * 2 ^ 520 : Nat) : Int) : Int) = (334106932861066866030415265406237270583077223708127613476882508279754848205503373609818739432400636241682383869724164848921560345921390327130873985534110842737 : Int) * 1 * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge15 : ((0 : Rat) + q11EdgeS000G000082E2AtanSeries.hi) = N3.frac (334106932861066866030415265406237270583077223708127613476882508279754848205503373609818739432400636241682383869724164848921560345921390327130873985534110842737) (((45045 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge5).trans (N3.add hInt11 hInt12 hInt13 hInt14)
  have hBridge16 : q11EdgeS000G000082E2AtanShifted.lo = N3.frac (334106932720447702581431395343652690431448324923187153526830342862587790793651186009214091551288313666071167051176091468731133741072627123657201500188635971727) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_7df19cb7d6ef0725
  have hBridge17 : q11EdgeS000G000082E2AtanShifted.hi = N3.frac (334106932861066866030415265406237270583077223708127613476882508279754848205503373609818739432400636241682383869724164848921560345921390327130873985534110842737) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_df2047034c505f06
  have hInt18 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt19 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt20 : (334106932720447702581431395343652690431448324923187153526830342862587790793651186009214091551288313666071167051176091468731133741072627123657201500188635971727 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) = (334106932720447702581431395343652690431448324923187153526830342862587790793651186009214091551288313666071167051176091468731133741072627123657201500188635971727 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge21 : ((0 : Rat) + q11EdgeS000G000082E2AtanSeries.lo) = q11EdgeS000G000082E2AtanShifted.lo := by simpa only [hBridge10, hBridge16] using N3.eq hInt18 hInt19 hInt20
  have hInt22 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt23 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt24 : (334106932861066866030415265406237270583077223708127613476882508279754848205503373609818739432400636241682383869724164848921560345921390327130873985534110842737 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) = (334106932861066866030415265406237270583077223708127613476882508279754848205503373609818739432400636241682383869724164848921560345921390327130873985534110842737 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge25 : ((0 : Rat) + q11EdgeS000G000082E2AtanSeries.hi) = q11EdgeS000G000082E2AtanShifted.hi := by simpa only [hBridge15, hBridge17] using N3.eq hInt22 hInt23 hInt24
  simp only [q11QIFields082, q11EdgeS000G000082E2AtanIndex, atTab, add, pt]
  exact ⟨hBridge21, hBridge25⟩
private theorem root158SharedFracBridge_e2aba5fac52a1a32 : q11EdgeS000G000082E2AtanPositive.lo = N3.frac (4625902011676042049835261159017937531531320423112997257426462362317102569626965977234790747885154154939332084867582776992685004004537945297410232049502321736512211454974124307) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS000G000082E2AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_58ef64ab5c3e1369 : q11EdgeS000G000082E2AtanPositive.hi = N3.frac (4625902011678724147541522715577768061062418373142780389095121695510968441777907562849913287970402737106867160329018784005101294430247133784066021851270883393890474790410624749) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS000G000082E2AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G000082E2AtanPositive_exact : atanP q11EdgeS000G000082E2AtanMagnitude = q11EdgeS000G000082E2AtanPositive := by
  refine q11AtanP082_exact q11EdgeS000G000082E2AtanMagnitude q11EdgeS000G000082E2AtanReduced q11EdgeS000G000082E2AtanShifted q11EdgeS000G000082E2AtanPositive
    q11EdgeS000G000082E2AtanReduced_exact q11EdgeS000G000082E2AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G000082E2AtanMagnitude = N3.frac (81279936754698802649) (175640710000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (175640710000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 175640709999999999 rfl
  have hInt7 : (1 : Int) * 175640710000000000 < (81279936754698802649 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 81104296044698802648 rfl
  have hBridge8 : (1 : Rat) < q11EdgeS000G000082E2AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS000G000082E2AtanShifted.lo = N3.frac (334106932720447702581431395343652690431448324923187153526830342862587790793651186009214091551288313666071167051176091468731133741072627123657201500188635971727) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_7df19cb7d6ef0725
  have hBridge24 : q11EdgeS000G000082E2AtanShifted.hi = N3.frac (334106932861066866030415265406237270583077223708127613476882508279754848205503373609818739432400636241682383869724164848921560345921390327130873985534110842737) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_df2047034c505f06
  have hInt25 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt32 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt33 : ((157079632679489661923 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) - (334106932861066866030415265406237270583077223708127613476882508279754848205503373609818739432400636241682383869724164848921560345921390327130873985534110842737 : Int) * 100000000000000000000) * (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) = (4625902011676042049835261159017937531531320423112997257426462362317102569626965977234790747885154154939332084867582776992685004004537945297410232049502321736512211454974124307 : Int) * 100000000000000000000 * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS000G000082E2AtanShifted.hi) = N3.frac (4625902011676042049835261159017937531531320423112997257426462362317102569626965977234790747885154154939332084867582776992685004004537945297410232049502321736512211454974124307) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt42 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt43 : ((314159265358979323847 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) - (334106932720447702581431395343652690431448324923187153526830342862587790793651186009214091551288313666071167051176091468731133741072627123657201500188635971727 : Int) * 200000000000000000000) * (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) = (4625902011678724147541522715577768061062418373142780389095121695510968441777907562849913287970402737106867160329018784005101294430247133784066021851270883393890474790410624749 : Int) * 200000000000000000000 * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS000G000082E2AtanShifted.lo) = N3.frac (4625902011678724147541522715577768061062418373142780389095121695510968441777907562849913287970402737106867160329018784005101294430247133784066021851270883393890474790410624749) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS000G000082E2AtanPositive.lo = N3.frac (4625902011676042049835261159017937531531320423112997257426462362317102569626965977234790747885154154939332084867582776992685004004537945297410232049502321736512211454974124307) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_e2aba5fac52a1a32
  have hBridge46 : q11EdgeS000G000082E2AtanPositive.hi = N3.frac (4625902011678724147541522715577768061062418373142780389095121695510968441777907562849913287970402737106867160329018784005101294430247133784066021851270883393890474790410624749) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_58ef64ab5c3e1369
  have hInt47 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt48 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt49 : (4625902011676042049835261159017937531531320423112997257426462362317102569626965977234790747885154154939332084867582776992685004004537945297410232049502321736512211454974124307 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) = (4625902011676042049835261159017937531531320423112997257426462362317102569626965977234790747885154154939332084867582776992685004004537945297410232049502321736512211454974124307 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS000G000082E2AtanShifted.hi) = q11EdgeS000G000082E2AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt52 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt53 : (4625902011678724147541522715577768061062418373142780389095121695510968441777907562849913287970402737106867160329018784005101294430247133784066021851270883393890474790410624749 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) = (4625902011678724147541522715577768061062418373142780389095121695510968441777907562849913287970402737106867160329018784005101294430247133784066021851270883393890474790410624749 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS000G000082E2AtanShifted.lo) = q11EdgeS000G000082E2AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS000G000082E2AtanValue_exact : atanI q11EdgeS000G000082E2AtanArgument = q11EdgeS000G000082E2AtanValue := by
  refine q11AtanI082_exact q11EdgeS000G000082E2AtanArgument q11EdgeS000G000082E2AtanMagnitude q11EdgeS000G000082E2AtanPositive q11EdgeS000G000082E2AtanValue
    q11EdgeS000G000082E2AtanMagnitude_exact q11EdgeS000G000082E2AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G000082E2AtanArgument = N3.frac (81279936754698802649) (175640710000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (175640710000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 175640709999999999 rfl
  have hInt7 : (0 : Int) * 175640710000000000 ≤ (81279936754698802649 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 81279936754698802649 rfl
  have hBridge8 : (0 : Rat) ≤ q11EdgeS000G000082E2AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS000G000082E2AtanPositive.lo = N3.frac (4625902011676042049835261159017937531531320423112997257426462362317102569626965977234790747885154154939332084867582776992685004004537945297410232049502321736512211454974124307) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_e2aba5fac52a1a32
  have hBridge10 : q11EdgeS000G000082E2AtanPositive.hi = N3.frac (4625902011678724147541522715577768061062418373142780389095121695510968441777907562849913287970402737106867160329018784005101294430247133784066021851270883393890474790410624749) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_58ef64ab5c3e1369
  have hInt11 : 0 < ((859165191650390625 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt12 : (1724732856043 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) ≤ (4625902011676042049835261159017937531531320423112997257426462362317102569626965977234790747885154154939332084867582776992685004004537945297410232049502321736512211454974124307 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 366768462194830921554306981697929954123681673421865332167504472482810130782596650056439182069166051148841035651145315780999431856398791635917850042778138560112748749737951232 rfl
  have hInt13 : (4625902011676042049835261159017937531531320423112997257426462362317102569626965977234790747885154154939332084867582776992685004004537945297410232049502321736512211454974124307 : Int) * 1099511627776 < ((1724732856043 : Int)+1) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 2582229136458803289140575616174054122108291145858331736677992721034996806398374656437898844107241004028392778079373552191204394565789358965825820462490699839887251250262048767 rfl
  have hBridge14 : (rdn q11EdgeS000G000082E2AtanPositive.lo) = N3.frac (1724732856043) 1099511627776 := root129_rdn_cert (1724732856043 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((859165191650390625 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt16 : ((1724732856045 : Int)-1) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) < (4625902011678724147541522715577768061062418373142780389095121695510968441777907562849913287970402737106867160329018784005101294430247133784066021851270883393890474790410624749 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 366768478407116671570180643263490927635267635416226786924221345860692364375475634401579540515336158150105606600212576719869437597116140591625771063704020665878453218101428223 rfl
  have hInt17 : (4625902011678724147541522715577768061062418373142780389095121695510968441777907562849913287970402737106867160329018784005101294430247133784066021851270883393890474790410624749 : Int) * 1099511627776 ≤ (1724732856045 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 2582229120246517539124701954608493148596705183863970281921275847657114572805495672092758485661070897027128207130306291252334388825072010010117899441564817734121546781898571776 rfl
  have hBridge18 : (rup q11EdgeS000G000082E2AtanPositive.hi) = N3.frac (1724732856045) 1099511627776 := root129_rup_cert (1724732856045 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS000G000082E2AtanValue.lo = N3.frac (1724732856043) (1099511627776) := rfl
  have hBridge20 : q11EdgeS000G000082E2AtanValue.hi = N3.frac (1724732856045) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1724732856043 : Int) * 1099511627776 = (1724732856043 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn q11EdgeS000G000082E2AtanPositive.lo) = q11EdgeS000G000082E2AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1724732856045 : Int) * 1099511627776 = (1724732856045 : Int) * 1099511627776 := rfl
  have hBridge28 : (rup q11EdgeS000G000082E2AtanPositive.hi) = q11EdgeS000G000082E2AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS000G000082E2 : EV := ⟨⟨((-423834660305 : Rat) / 549755813888), ((-423834660301 : Rat) / 549755813888)⟩, ⟨((-1980035664507 : Rat) / 2199023255552), ((-990017832237 : Rat) / 1099511627776)⟩, ⟨((1724732856043 : Rat) / 1099511627776), ((1724732856045 : Rat) / 1099511627776)⟩⟩
theorem q11EdgeS000G000082E2AtU_exact : edge q11EdgeS000G000082E2U q11EdgeS000G000082Y = q11EdgeS000G000082E2 := by
  refine q11Edge082_exact q11EdgeS000G000082E2U q11EdgeS000G000082Y q11EdgeS000G000082E2LogArgument q11EdgeS000G000082E2AtanArgument q11EdgeS000G000082E2LogValue q11EdgeS000G000082E2AtanValue q11EdgeS000G000082E2
    q11EdgeS000G000082E2LogArgument_exact q11EdgeS000G000082E2AtanArgument_exact q11EdgeS000G000082E2LogValue_exact q11EdgeS000G000082E2AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G000082E2U = N3.frac (81279936754698802649) (200000029413683005000) := rfl
  have hBridge5 : q11EdgeS000G000082Y = N3.frac (35128142000000) (40000005882736601) := rfl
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
  have hInt17 : 0 < (200000029413683005000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 200000029413683004999 rfl
  have hInt18 : (0 : Int) * 200000029413683005000 ≤ (81279936754698802649 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 81279936754698802649 rfl
  have hBridge19 : (0 : Rat) ≤ q11EdgeS000G000082E2U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt21 : 0 < (40000005882736601 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 40000005882736600 rfl
  have hInt22 : (0 : Int) * 40000005882736601 ≤ (35128142000000 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 35128142000000 rfl
  have hBridge23 : (0 : Rat) ≤ q11EdgeS000G000082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS000G000082E2LogValue.lo = N3.frac (-1980035664507) (1099511627776) := rfl
  have hBridge25 : q11EdgeS000G000082E2LogValue.hi = N3.frac (-990017832237) (549755813888) := rfl
  have hInt26 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) * (-1980035664507 : Int) * (2199023255552 : Int) = (-1980035664507 : Int) * 2 * 1099511627776 := rfl
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS000G000082E2LogValue.lo) = N3.frac (-1980035664507) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1 : Int) * (-990017832237 : Int) * (1099511627776 : Int) = (-990017832237 : Int) * 2 * 549755813888 := rfl
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS000G000082E2LogValue.hi) = N3.frac (-990017832237) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS000G000082E2AtanValue.lo = N3.frac (1724732856043) (1099511627776) := rfl
  have hBridge37 : q11EdgeS000G000082E2AtanValue.hi = N3.frac (1724732856045) (1099511627776) := rfl
  have hInt38 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : ((-1980035664507 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (-4179058920059 : Int) * 2199023255552 * 1 := rfl
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G000082E2LogValue.lo) - (1 : Rat)) = N3.frac (-4179058920059) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (200000029413683005000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt44 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (439804715791772959429634293760000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (81279936754698802649 : Int) * (-4179058920059 : Int) * (439804715791772959429634293760000 : Int) = (-339673644716555399392150308436291 : Int) * 200000029413683005000 * 2199023255552 := rfl
  have hBridge47 : (q11EdgeS000G000082E2U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G000082E2LogValue.lo) - (1 : Rat))) = N3.frac (-339673644716555399392150308436291) (439804715791772959429634293760000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (40000005882736601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt50 : (343597434212322624554401792 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (35128142000000 : Int) * (1724732856043 : Int) * (343597434212322624554401792 : Int) = (473333286555812985203125 : Int) * 40000005882736601 * 1099511627776 := rfl
  have hBridge52 : (q11EdgeS000G000082Y * q11EdgeS000G000082E2AtanValue.lo) = N3.frac (473333286555812985203125) (343597434212322624554401792) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (439804715791772959429634293760000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (343597434212322624554401792 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt55 : (439804715791772959429634293760000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt56 : ((-339673644716555399392150308436291 : Int) * 343597434212322624554401792 + (473333286555812985203125 : Int) * 439804715791772959429634293760000) * (439804715791772959429634293760000 : Int) = (-339067778109763958771090308436291 : Int) * 439804715791772959429634293760000 * 343597434212322624554401792 := rfl
  have hBridge57 : ((q11EdgeS000G000082E2U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G000082E2LogValue.lo) - (1 : Rat))) + (q11EdgeS000G000082Y * q11EdgeS000G000082E2AtanValue.lo)) = N3.frac (-339067778109763958771090308436291) (439804715791772959429634293760000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt59 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt60 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt61 : ((-990017832237 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (-2089529460013 : Int) * 1099511627776 * 1 := rfl
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G000082E2LogValue.hi) - (1 : Rat)) = N3.frac (-2089529460013) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (200000029413683005000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt64 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt65 : (219902357895886479714817146880000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt66 : (81279936754698802649 : Int) * (-2089529460013 : Int) * (219902357895886479714817146880000 : Int) = (-169836822356936580739622623974437 : Int) * 200000029413683005000 * 1099511627776 := rfl
  have hBridge67 : (q11EdgeS000G000082E2U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G000082E2LogValue.hi) - (1 : Rat))) = N3.frac (-169836822356936580739622623974437) (219902357895886479714817146880000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (40000005882736601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : (343597434212322624554401792 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt71 : (35128142000000 : Int) * (1724732856045 : Int) * (343597434212322624554401792 : Int) = (473333286556361862421875 : Int) * 40000005882736601 * 1099511627776 := rfl
  have hBridge72 : (q11EdgeS000G000082Y * q11EdgeS000G000082E2AtanValue.hi) = N3.frac (473333286556361862421875) (343597434212322624554401792) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (219902357895886479714817146880000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (343597434212322624554401792 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (219902357895886479714817146880000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : ((-169836822356936580739622623974437 : Int) * 343597434212322624554401792 + (473333286556361862421875 : Int) * 219902357895886479714817146880000) * (219902357895886479714817146880000 : Int) = (-169533889053540509147672623974437 : Int) * 219902357895886479714817146880000 * 343597434212322624554401792 := rfl
  have hBridge77 : ((q11EdgeS000G000082E2U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G000082E2LogValue.hi) - (1 : Rat))) + (q11EdgeS000G000082Y * q11EdgeS000G000082E2AtanValue.hi)) = N3.frac (-169533889053540509147672623974437) (219902357895886479714817146880000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (439804715791772959429634293760000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt79 : (-847669320610 : Int) * 439804715791772959429634293760000 ≤ (-339067778109763958771090308436291 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 428172039547937293212139791581184 rfl
  have hInt80 : (-339067778109763958771090308436291 : Int) * 1099511627776 < ((-847669320610 : Int)+1) * 439804715791772959429634293760000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 11632676243835666217494502178815 rfl
  have hBridge81 : (rdn ((q11EdgeS000G000082E2U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G000082E2LogValue.lo) - (1 : Rat))) + (q11EdgeS000G000082Y * q11EdgeS000G000082E2AtanValue.lo))) = N3.frac (-847669320610) 1099511627776 := root129_rdn_cert (-847669320610 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (219902357895886479714817146880000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt83 : ((-847669320602 : Int)-1) * 219902357895886479714817146880000 < (-169533889053540509147672623974437 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 149731639359046940058072685477887 rfl
  have hInt84 : (-169533889053540509147672623974437 : Int) * 1099511627776 ≤ (-847669320602 : Int) * 219902357895886479714817146880000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 70170718536839539656744461402112 rfl
  have hBridge85 : (rup ((q11EdgeS000G000082E2U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G000082E2LogValue.hi) - (1 : Rat))) + (q11EdgeS000G000082Y * q11EdgeS000G000082E2AtanValue.hi))) = N3.frac (-847669320602) 1099511627776 := root129_rup_cert (-847669320602 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS000G000082E2.g.lo = N3.frac (-423834660305) (549755813888) := rfl
  have hInt87 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (-847669320610 : Int) * 549755813888 = (-423834660305 : Int) * 1099511627776 := rfl
  have hBridge90 : (rdn ((q11EdgeS000G000082E2U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G000082E2LogValue.lo) - (1 : Rat))) + (q11EdgeS000G000082Y * q11EdgeS000G000082E2AtanValue.lo))) = q11EdgeS000G000082E2.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS000G000082E2.g.hi = N3.frac (-423834660301) (549755813888) := rfl
  have hInt92 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (-847669320602 : Int) * 549755813888 = (-423834660301 : Int) * 1099511627776 := rfl
  have hBridge95 : (rup ((q11EdgeS000G000082E2U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G000082E2LogValue.hi) - (1 : Rat))) + (q11EdgeS000G000082Y * q11EdgeS000G000082E2AtanValue.hi))) = q11EdgeS000G000082E2.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS000G000082E2.l.lo = N3.frac (-1980035664507) (2199023255552) := rfl
  have hInt97 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (-1980035664507 : Int) * 2199023255552 = (-1980035664507 : Int) * 2199023255552 := rfl
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS000G000082E2LogValue.lo) = q11EdgeS000G000082E2.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS000G000082E2.l.hi = N3.frac (-990017832237) (1099511627776) := rfl
  have hInt102 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (-990017832237 : Int) * 1099511627776 = (-990017832237 : Int) * 1099511627776 := rfl
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS000G000082E2LogValue.hi) = q11EdgeS000G000082E2.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS000G000082E2.a.lo = N3.frac (1724732856043) (1099511627776) := rfl
  have hInt107 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (1724732856043 : Int) * 1099511627776 = (1724732856043 : Int) * 1099511627776 := rfl
  have hBridge110 : q11EdgeS000G000082E2AtanValue.lo = q11EdgeS000G000082E2.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS000G000082E2.a.hi = N3.frac (1724732856045) (1099511627776) := rfl
  have hInt112 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt113 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt114 : (1724732856045 : Int) * 1099511627776 = (1724732856045 : Int) * 1099511627776 := rfl
  have hBridge115 : q11EdgeS000G000082E2AtanValue.hi = q11EdgeS000G000082E2.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS000G000082E2_exact : edge (q11EdgeS000G000082X - 2) q11EdgeS000G000082Y = q11EdgeS000G000082E2 := by
  rw [q11EdgeS000G000082E2U_exact]
  exact q11EdgeS000G000082E2AtU_exact

end Li2Lean.P0.Q11Data
end
