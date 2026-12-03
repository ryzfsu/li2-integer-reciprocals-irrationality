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
def q11EdgeS000G000082F02U : Rat := ((981280069116272325149 : Rat) / 200000029413683005000)
def q11EdgeS000G000082F02LogArgument : Rat := ((962910604894495200807621564157554777872201 : Rat) / 40000011765474067164747918625830025000000)
def q11EdgeS000G000082F02AtanArgument : Rat := ((981280069116272325149 : Rat) / 175640710000000000)
theorem q11EdgeS000G000082F02U_exact : q11EdgeS000G000082X + frequencyEdge 2 = q11EdgeS000G000082F02U := by
  have hBridge1 : q11EdgeS000G000082X = N3.frac (481279995582064812649) (200000029413683005000) := rfl
  have hBridge2 : frequencyEdge 2 = N3.frac (5) (2) := by simp only [frequencyEdge, frequencyEdge2Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (200000029413683005000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (200000029413683005000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((481279995582064812649 : Int) * 2 + (5 : Int) * 200000029413683005000) * (200000029413683005000 : Int) = (981280069116272325149 : Int) * 200000029413683005000 * 2 := rfl
  have hBridge7 : (q11EdgeS000G000082X + frequencyEdge 2) = N3.frac (981280069116272325149) (200000029413683005000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge2).trans (N3.add hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS000G000082F02U = N3.frac (981280069116272325149) (200000029413683005000) := rfl
  have hInt9 : (200000029413683005000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (200000029413683005000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (981280069116272325149 : Int) * 200000029413683005000 = (981280069116272325149 : Int) * 200000029413683005000 := rfl
  have hBridge12 : (q11EdgeS000G000082X + frequencyEdge 2) = q11EdgeS000G000082F02U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS000G000082F02LogArgument_exact : q11EdgeS000G000082F02U ^ 2 + q11EdgeS000G000082Y ^ 2 = q11EdgeS000G000082F02LogArgument := by
  have hBridge1 : q11EdgeS000G000082F02U = N3.frac (981280069116272325149) (200000029413683005000) := rfl
  have hInt2 : (200000029413683005000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (200000029413683005000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (40000011765474067164747918625830025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (981280069116272325149 : Int) * (981280069116272325149 : Int) * (40000011765474067164747918625830025000000 : Int) = (962910574044836191503521564157554777872201 : Int) * 200000029413683005000 * 200000029413683005000 := rfl
  have hBridge6 : (q11EdgeS000G000082F02U * q11EdgeS000G000082F02U) = N3.frac (962910574044836191503521564157554777872201) (40000011765474067164747918625830025000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G000082F02U ^ 2) = (q11EdgeS000G000082F02U * q11EdgeS000G000082F02U) := pow_two q11EdgeS000G000082F02U
  have hBridge8 : (q11EdgeS000G000082F02U ^ 2) = N3.frac (962910574044836191503521564157554777872201) (40000011765474067164747918625830025000000) := hBridge7.trans hBridge6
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
  have hInt20 : ((962910574044836191503521564157554777872201 : Int) * 1600000470618962686589916745033201 + (1233986360372164000000000000 : Int) * 40000011765474067164747918625830025000000) * (40000011765474067164747918625830025000000 : Int) = (962910604894495200807621564157554777872201 : Int) * 40000011765474067164747918625830025000000 * 1600000470618962686589916745033201 := rfl
  have hBridge21 : ((q11EdgeS000G000082F02U ^ 2) + (q11EdgeS000G000082Y ^ 2)) = N3.frac (962910604894495200807621564157554777872201) (40000011765474067164747918625830025000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS000G000082F02LogArgument = N3.frac (962910604894495200807621564157554777872201) (40000011765474067164747918625830025000000) := rfl
  have hInt23 : (40000011765474067164747918625830025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (40000011765474067164747918625830025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (962910604894495200807621564157554777872201 : Int) * 40000011765474067164747918625830025000000 = (962910604894495200807621564157554777872201 : Int) * 40000011765474067164747918625830025000000 := rfl
  have hBridge26 : ((q11EdgeS000G000082F02U ^ 2) + (q11EdgeS000G000082Y ^ 2)) = q11EdgeS000G000082F02LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS000G000082F02AtanArgument_exact : q11EdgeS000G000082F02U / q11EdgeS000G000082Y = q11EdgeS000G000082F02AtanArgument := by
  have hBridge1 : q11EdgeS000G000082F02U = N3.frac (981280069116272325149) (200000029413683005000) := rfl
  have hBridge2 : q11EdgeS000G000082Y = N3.frac (35128142000000) (40000005882736601) := rfl
  have hInt3 : (200000029413683005000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (40000005882736601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (175640710000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (35128142000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (981280069116272325149 : Int) * 40000005882736601 * (175640710000000000 : Int) = (981280069116272325149 : Int) * 200000029413683005000 * (35128142000000 : Int) := rfl
  have hBridge8 : (q11EdgeS000G000082F02U / q11EdgeS000G000082Y) = N3.frac (981280069116272325149) (175640710000000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS000G000082F02AtanArgument = N3.frac (981280069116272325149) (175640710000000000) := rfl
  have hInt10 : (175640710000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (175640710000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (981280069116272325149 : Int) * 175640710000000000 = (981280069116272325149 : Int) * 175640710000000000 := rfl
  have hBridge13 : (q11EdgeS000G000082F02U / q11EdgeS000G000082Y) = q11EdgeS000G000082F02AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS000G000082F02LogK : Int := 5
def q11EdgeS000G000082F02LogDown : Rat := ((206783417027 : Rat) / 274877906944)
def q11EdgeS000G000082F02LogUp : Rat := ((827133668109 : Rat) / 1099511627776)
def q11EdgeS000G000082F02LogY : Rat := ((-68094489917 : Rat) / 481661323971)
theorem q11EdgeS000G000082F02LogK_exact : logRed q11EdgeS000G000082F02LogArgument = q11EdgeS000G000082F02LogK := by
  have hBridge1 : q11EdgeS000G000082F02LogArgument = N3.frac (962910604894495200807621564157554777872201) (40000011765474067164747918625830025000000) := rfl
  have hInt2 : (40000011765474067164747918625830025000000 : Nat) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.natNe0 _ rfl
  have hInt3 : (-10465601579514603861642799460258268032199 : Int) * 962910604894495200807621564157554777872201 + (251935894584248932468580039269054815112423 : Int) * 40000011765474067164747918625830025000000 = 1 := rfl
  have hBridge4 : q11EdgeS000G000082F02LogArgument.num = (962910604894495200807621564157554777872201 : Int) ∧ q11EdgeS000G000082F02LogArgument.den = (40000011765474067164747918625830025000000 : Nat) := N3.canonical hInt2 (-10465601579514603861642799460258268032199) (251935894584248932468580039269054815112423) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 139 ≤ 962910604894495200807621564157554777872201 := Nat.le_of_ble_eq_true rfl
  have hInt6 : (962910604894495200807621564157554777872201 : Nat) < 2 ^ (139 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge7 : Nat.log2 962910604894495200807621564157554777872201 = 139 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 134 ≤ 40000011765474067164747918625830025000000 := Nat.le_of_ble_eq_true rfl
  have hInt9 : (40000011765474067164747918625830025000000 : Nat) < 2 ^ (134 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge10 : Nat.log2 40000011765474067164747918625830025000000 = 134 := N3.log2 hInt8 hInt9
  have hBridge11 : (32 : Rat) = N3.frac (32) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (32 : Int)
  have hInt12 : 0 ≤ (5 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 5 rfl
  have hInt13 : ((2 : Int) ^ 5) = 32 := rfl
  have hBridge14 : pow2z (5 : Int) = (32 : Rat) := by rw [root129_pow2z_nonneg _ hInt12]; exact_mod_cast hInt13
  have hBridge15 : pow2z (5 : Int) = (32 : Rat) := hBridge14
  have hBridge16 : pow2z (5 : Int) = N3.frac (32) (1) := hBridge15.trans hBridge11
  have hInt17 : (40000011765474067164747918625830025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1280000376495170149271933396026560800000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (32 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (962910604894495200807621564157554777872201 : Int) * 1 * (1280000376495170149271933396026560800000000 : Int) = (962910604894495200807621564157554777872201 : Int) * 40000011765474067164747918625830025000000 * (32 : Int) := rfl
  have hBridge22 : (q11EdgeS000G000082F02LogArgument / pow2z (5 : Int)) = N3.frac (962910604894495200807621564157554777872201) (1280000376495170149271933396026560800000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt39 : 0 < (1280000376495170149271933396026560800000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1280000376495170149271933396026560799999999 rfl
  have hInt40 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt41 : (962910604894495200807621564157554777872201 : Int) * 3 ≤ (4 : Int) * 1280000376495170149271933396026560800000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2231269691297194994664868891633578866383397 rfl
  have hBridge42 : (q11EdgeS000G000082F02LogArgument / pow2z (5 : Int)) ≤ ((4 : Rat) / (3 : Rat)) := by simpa only [hBridge22, hBridge30] using N3.le hInt39 hInt40 hInt41
  have hInt43 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt44 : 0 < (1280000376495170149271933396026560800000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1280000376495170149271933396026560799999999 rfl
  have hInt45 : (2 : Int) * 1280000376495170149271933396026560800000000 ≤ (962910604894495200807621564157554777872201 : Int) * 3 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 328731061693145303878997900419542733616603 rfl
  have hBridge46 : ((2 : Rat) / (3 : Rat)) ≤ (q11EdgeS000G000082F02LogArgument / pow2z (5 : Int)) := by simpa only [hBridge38, hBridge22] using N3.le hInt43 hInt44 hInt45
  have hInt47 : (139 : Int) - 134 = 5 := rfl
  have he : (Nat.log2 q11EdgeS000G000082F02LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS000G000082F02LogArgument.den : Int) = 5 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 962910604894495200807621564157554777872201 : Int) - (Nat.log2 40000011765474067164747918625830025000000 : Int)) = 5
    rw [hBridge7, hBridge10]
    exact hInt47
  exact root129_logRed_middle q11EdgeS000G000082F02LogArgument (5) he hBridge42 hBridge46
theorem q11EdgeS000G000082F02LogDown_exact : rdn (q11EdgeS000G000082F02LogArgument / pow2z q11EdgeS000G000082F02LogK) = q11EdgeS000G000082F02LogDown := by
  have hBridge1 : (32 : Rat) = N3.frac (32) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (32 : Int)
  have hInt2 : 0 ≤ (5 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 5 rfl
  have hInt3 : ((2 : Int) ^ 5) = 32 := rfl
  have hBridge4 : pow2z (5 : Int) = (32 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (5 : Int) = (32 : Rat) := hBridge4
  have hBridge6 : pow2z (5 : Int) = N3.frac (32) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS000G000082F02LogK = pow2z (5 : Int) := by simp only [q11EdgeS000G000082F02LogK]
  have hBridge8 : pow2z q11EdgeS000G000082F02LogK = N3.frac (32) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G000082F02LogArgument = N3.frac (962910604894495200807621564157554777872201) (40000011765474067164747918625830025000000) := rfl
  have hInt10 : (40000011765474067164747918625830025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1280000376495170149271933396026560800000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (32 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (962910604894495200807621564157554777872201 : Int) * 1 * (1280000376495170149271933396026560800000000 : Int) = (962910604894495200807621564157554777872201 : Int) * 40000011765474067164747918625830025000000 * (32 : Int) := rfl
  have hBridge15 : (q11EdgeS000G000082F02LogArgument / pow2z q11EdgeS000G000082F02LogK) = N3.frac (962910604894495200807621564157554777872201) (1280000376495170149271933396026560800000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (1280000376495170149271933396026560800000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : (827133668108 : Int) * 1280000376495170149271933396026560800000000 ≤ (962910604894495200807621564157554777872201 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 248100468927800405357605246266860809854976 rfl
  have hInt18 : (962910604894495200807621564157554777872201 : Int) * 1099511627776 < ((827133668108 : Int)+1) * 1280000376495170149271933396026560800000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1031899907567369743914328149759699990145023 rfl
  have hBridge19 : (rdn (q11EdgeS000G000082F02LogArgument / pow2z q11EdgeS000G000082F02LogK)) = N3.frac (827133668108) 1099511627776 := root129_rdn_cert (827133668108 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS000G000082F02LogDown = N3.frac (206783417027) (274877906944) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (827133668108 : Int) * 274877906944 = (206783417027 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn (q11EdgeS000G000082F02LogArgument / pow2z q11EdgeS000G000082F02LogK)) = q11EdgeS000G000082F02LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS000G000082F02LogUp_exact : rup (q11EdgeS000G000082F02LogArgument / pow2z q11EdgeS000G000082F02LogK) = q11EdgeS000G000082F02LogUp := by
  have hBridge1 : (32 : Rat) = N3.frac (32) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (32 : Int)
  have hInt2 : 0 ≤ (5 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 5 rfl
  have hInt3 : ((2 : Int) ^ 5) = 32 := rfl
  have hBridge4 : pow2z (5 : Int) = (32 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (5 : Int) = (32 : Rat) := hBridge4
  have hBridge6 : pow2z (5 : Int) = N3.frac (32) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS000G000082F02LogK = pow2z (5 : Int) := by simp only [q11EdgeS000G000082F02LogK]
  have hBridge8 : pow2z q11EdgeS000G000082F02LogK = N3.frac (32) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G000082F02LogArgument = N3.frac (962910604894495200807621564157554777872201) (40000011765474067164747918625830025000000) := rfl
  have hInt10 : (40000011765474067164747918625830025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1280000376495170149271933396026560800000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (32 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (962910604894495200807621564157554777872201 : Int) * 1 * (1280000376495170149271933396026560800000000 : Int) = (962910604894495200807621564157554777872201 : Int) * 40000011765474067164747918625830025000000 * (32 : Int) := rfl
  have hBridge15 : (q11EdgeS000G000082F02LogArgument / pow2z q11EdgeS000G000082F02LogK) = N3.frac (962910604894495200807621564157554777872201) (1280000376495170149271933396026560800000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (1280000376495170149271933396026560800000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : ((827133668109 : Int)-1) * 1280000376495170149271933396026560800000000 < (962910604894495200807621564157554777872201 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 248100468927800405357605246266860809854975 rfl
  have hInt18 : (962910604894495200807621564157554777872201 : Int) * 1099511627776 ≤ (827133668109 : Int) * 1280000376495170149271933396026560800000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1031899907567369743914328149759699990145024 rfl
  have hBridge19 : (rup (q11EdgeS000G000082F02LogArgument / pow2z q11EdgeS000G000082F02LogK)) = N3.frac (827133668109) 1099511627776 := root129_rup_cert (827133668109 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS000G000082F02LogUp = N3.frac (827133668109) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (827133668109 : Int) * 1099511627776 = (827133668109 : Int) * 1099511627776 := rfl
  have hBridge24 : (rup (q11EdgeS000G000082F02LogArgument / pow2z q11EdgeS000G000082F02LogK)) = q11EdgeS000G000082F02LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS000G000082F02LogY_exact : logCoordinate q11EdgeS000G000082F02LogDown = q11EdgeS000G000082F02LogY := by
  have hBridge1 : q11EdgeS000G000082F02LogDown = N3.frac (206783417027) (274877906944) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((206783417027 : Int) * 1 - (1 : Int) * 274877906944) * (274877906944 : Int) = (-68094489917 : Int) * 274877906944 * 1 := rfl
  have hBridge7 : (q11EdgeS000G000082F02LogDown - (1 : Rat)) = N3.frac (-68094489917) (274877906944) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : ((206783417027 : Int) * 1 + (1 : Int) * 274877906944) * (274877906944 : Int) = (481661323971 : Int) * 274877906944 * 1 := rfl
  have hBridge13 : (q11EdgeS000G000082F02LogDown + (1 : Rat)) = N3.frac (481661323971) (274877906944) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (481661323971 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (481661323971 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (-68094489917 : Int) * 274877906944 * (481661323971 : Int) = (-68094489917 : Int) * 274877906944 * (481661323971 : Int) := rfl
  have hBridge19 : ((q11EdgeS000G000082F02LogDown - (1 : Rat)) / (q11EdgeS000G000082F02LogDown + (1 : Rat))) = N3.frac (-68094489917) (481661323971) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS000G000082F02LogDown = ((q11EdgeS000G000082F02LogDown - (1 : Rat)) / (q11EdgeS000G000082F02LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS000G000082F02LogDown = N3.frac (-68094489917) (481661323971) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS000G000082F02LogY = N3.frac (-68094489917) (481661323971) := rfl
  have hInt23 : (481661323971 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (481661323971 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (-68094489917 : Int) * 481661323971 = (-68094489917 : Int) * 481661323971 := rfl
  have hBridge26 : logCoordinate q11EdgeS000G000082F02LogDown = q11EdgeS000G000082F02LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS000G000082F02LogH0 : Rat := ((86831231971441375162735909569819161523856733083373114322916286461247806017575298312497526429558829007624213161446946724 : Rat) / 86249627057593499273302933574851384636218159392713149658382884383161891143410507803359776705345425496482926150793325795)
def q11EdgeS000G000082F02LogH1 : Rat := ((125430780615898596586910349975028098075955176280227896374705262006910222681802739213096897866361 : Rat) / 371769430068287837656655039091330111950514684770291007554973226787707347514332564822370850569995)
def q11EdgeS000G000082F02LogH2 : Rat := ((325141885634279073807400004780768658269729852879943265651068205162559264 : Rat) / 1602470803044837051145804918675346622790246889114299843359096727819806195)
def q11EdgeS000G000082F02LogH3 : Rat := ((200468656344732880418019244170392007325364586445 : Rat) / 1381454453713142714495605356051986348426495790879)
def q11EdgeS000G000082F02LogH4 : Rat := ((96063173226591501603676 : Rat) / 850657980368154270432417)
def q11EdgeS000G000082F02LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS000G000082F02LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS000G000082F02LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS000G000082F02LogP1 : Rat := ((4636859557056414666889 : Rat) / 231997631009496619208841)
def q11EdgeS000G000082F02LogP2 : Rat := ((21500466551865410023641644830986196832938321 : Rat) / 53822900794018547318010598287739727860772563281)
def q11EdgeS000G000082F02LogP3 : Rat := ((99694643812188904304327930325803141527741321120070999162297953369 : Rat) / 12486785478271457541395882483184519138625300434656881896304649827167321)
def q11EdgeS000G000082F02LogP4 : Rat := ((462270061947883274134163542307500978963879910930084406167789844950358434620078590299041 : Rat) / 2896904649882762371350558746166208664549465076132137721207583585358758552059734271343149484961)
def q11EdgeS000G000082F02LogP5 : Rat := ((2143481354684103407146994350738443253229448448930759319093905790068226939287902505349438967727558104911153449 : Rat) / 672075016033196098233529352531309490671829813449712854480905592596066684234367593272933324976717601271295528447740201)
def q11EdgeS000G000082F02LogP6 : Rat := ((9939022004839215386013089012584388234193613261560786587739016158348008917938616893776572748802539510937476717683116929766098450161 : Rat) / 155919811580370952655665067676826762801176150471490946982386440925997696090899201484614325957001186997362890352098923772634310556434930317041)
theorem q11EdgeS000G000082F02LogH6_exact : hsum (q11EdgeS000G000082F02LogY ^ 2) 6 0 = q11EdgeS000G000082F02LogH6 := by
  have hBridge1 : q11EdgeS000G000082F02LogY = N3.frac (-68094489917) (481661323971) := rfl
  have hInt2 : (481661323971 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (481661323971 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (231997631009496619208841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-68094489917 : Int) * (-68094489917 : Int) * (231997631009496619208841 : Int) = (4636859557056414666889 : Int) * 481661323971 * 481661323971 := rfl
  have hBridge6 : (q11EdgeS000G000082F02LogY * q11EdgeS000G000082F02LogY) = N3.frac (4636859557056414666889) (231997631009496619208841) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G000082F02LogY ^ 2) = (q11EdgeS000G000082F02LogY * q11EdgeS000G000082F02LogY) := pow_two q11EdgeS000G000082F02LogY
  have hBridge8 : (q11EdgeS000G000082F02LogY ^ 2) = N3.frac (4636859557056414666889) (231997631009496619208841) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G000082F02LogH6 = N3.frac (0) (1) := rfl
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge14 : (0 : Rat) = q11EdgeS000G000082F02LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS000G000082F02LogH5_exact : hsum (q11EdgeS000G000082F02LogY ^ 2) 5 1 = q11EdgeS000G000082F02LogH5 := by
  have hBridge1 : q11EdgeS000G000082F02LogY = N3.frac (-68094489917) (481661323971) := rfl
  have hInt2 : (481661323971 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (481661323971 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (231997631009496619208841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-68094489917 : Int) * (-68094489917 : Int) * (231997631009496619208841 : Int) = (4636859557056414666889 : Int) * 481661323971 * 481661323971 := rfl
  have hBridge6 : (q11EdgeS000G000082F02LogY * q11EdgeS000G000082F02LogY) = N3.frac (4636859557056414666889) (231997631009496619208841) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G000082F02LogY ^ 2) = (q11EdgeS000G000082F02LogY * q11EdgeS000G000082F02LogY) := pow_two q11EdgeS000G000082F02LogY
  have hBridge8 : (q11EdgeS000G000082F02LogY ^ 2) = N3.frac (4636859557056414666889) (231997631009496619208841) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G000082F02LogH5 = N3.frac (1) (11) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G000082F02LogH6 = N3.frac (0) (1) := rfl
  have hInt19 : (231997631009496619208841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (4636859557056414666889 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 231997631009496619208841 * 1 := rfl
  have hBridge23 : ((q11EdgeS000G000082F02LogY ^ 2) * q11EdgeS000G000082F02LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS000G000082F02LogY ^ 2) * q11EdgeS000G000082F02LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS000G000082F02LogY ^ 2) * q11EdgeS000G000082F02LogH6)) = q11EdgeS000G000082F02LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G000082F02LogY ^ 2) 5 0 q11EdgeS000G000082F02LogH6 q11EdgeS000G000082F02LogH5 q11EdgeS000G000082F02LogH6_exact hBridge32
theorem q11EdgeS000G000082F02LogH4_exact : hsum (q11EdgeS000G000082F02LogY ^ 2) 4 2 = q11EdgeS000G000082F02LogH4 := by
  have hBridge1 : q11EdgeS000G000082F02LogY = N3.frac (-68094489917) (481661323971) := rfl
  have hInt2 : (481661323971 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (481661323971 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (231997631009496619208841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-68094489917 : Int) * (-68094489917 : Int) * (231997631009496619208841 : Int) = (4636859557056414666889 : Int) * 481661323971 * 481661323971 := rfl
  have hBridge6 : (q11EdgeS000G000082F02LogY * q11EdgeS000G000082F02LogY) = N3.frac (4636859557056414666889) (231997631009496619208841) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G000082F02LogY ^ 2) = (q11EdgeS000G000082F02LogY * q11EdgeS000G000082F02LogY) := pow_two q11EdgeS000G000082F02LogY
  have hBridge8 : (q11EdgeS000G000082F02LogY ^ 2) = N3.frac (4636859557056414666889) (231997631009496619208841) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G000082F02LogH4 = N3.frac (96063173226591501603676) (850657980368154270432417) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G000082F02LogH5 = N3.frac (1) (11) := rfl
  have hInt19 : (231997631009496619208841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (2551973941104462811297251 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (4636859557056414666889 : Int) * (1 : Int) * (2551973941104462811297251 : Int) = (4636859557056414666889 : Int) * 231997631009496619208841 * 11 := rfl
  have hBridge23 : ((q11EdgeS000G000082F02LogY ^ 2) * q11EdgeS000G000082F02LogH5) = N3.frac (4636859557056414666889) (2551973941104462811297251) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (2551973941104462811297251 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (850657980368154270432417 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 2551973941104462811297251 + (4636859557056414666889 : Int) * 9) * (850657980368154270432417 : Int) = (96063173226591501603676 : Int) * 9 * 2551973941104462811297251 := rfl
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS000G000082F02LogY ^ 2) * q11EdgeS000G000082F02LogH5)) = N3.frac (96063173226591501603676) (850657980368154270432417) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (850657980368154270432417 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (850657980368154270432417 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (96063173226591501603676 : Int) * 850657980368154270432417 = (96063173226591501603676 : Int) * 850657980368154270432417 := rfl
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS000G000082F02LogY ^ 2) * q11EdgeS000G000082F02LogH5)) = q11EdgeS000G000082F02LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G000082F02LogY ^ 2) 4 1 q11EdgeS000G000082F02LogH5 q11EdgeS000G000082F02LogH4 q11EdgeS000G000082F02LogH5_exact hBridge32
theorem q11EdgeS000G000082F02LogH3_exact : hsum (q11EdgeS000G000082F02LogY ^ 2) 3 3 = q11EdgeS000G000082F02LogH3 := by
  have hBridge1 : q11EdgeS000G000082F02LogY = N3.frac (-68094489917) (481661323971) := rfl
  have hInt2 : (481661323971 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (481661323971 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (231997631009496619208841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-68094489917 : Int) * (-68094489917 : Int) * (231997631009496619208841 : Int) = (4636859557056414666889 : Int) * 481661323971 * 481661323971 := rfl
  have hBridge6 : (q11EdgeS000G000082F02LogY * q11EdgeS000G000082F02LogY) = N3.frac (4636859557056414666889) (231997631009496619208841) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G000082F02LogY ^ 2) = (q11EdgeS000G000082F02LogY * q11EdgeS000G000082F02LogY) := pow_two q11EdgeS000G000082F02LogY
  have hBridge8 : (q11EdgeS000G000082F02LogY ^ 2) = N3.frac (4636859557056414666889) (231997631009496619208841) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G000082F02LogH3 = N3.frac (200468656344732880418019244170392007325364586445) (1381454453713142714495605356051986348426495790879) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G000082F02LogH4 = N3.frac (96063173226591501603676) (850657980368154270432417) := rfl
  have hInt19 : (231997631009496619208841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (850657980368154270432417 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (197350636244734673499372193721712335489499398697 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (4636859557056414666889 : Int) * (96063173226591501603676 : Int) * (197350636244734673499372193721712335489499398697 : Int) = (445431442856886702663864349811381690837883964 : Int) * 231997631009496619208841 * 850657980368154270432417 := rfl
  have hBridge23 : ((q11EdgeS000G000082F02LogY ^ 2) * q11EdgeS000G000082F02LogH4) = N3.frac (445431442856886702663864349811381690837883964) (197350636244734673499372193721712335489499398697) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (197350636244734673499372193721712335489499398697 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1381454453713142714495605356051986348426495790879 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 197350636244734673499372193721712335489499398697 + (445431442856886702663864349811381690837883964 : Int) * 7) * (1381454453713142714495605356051986348426495790879 : Int) = (200468656344732880418019244170392007325364586445 : Int) * 7 * 197350636244734673499372193721712335489499398697 := rfl
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS000G000082F02LogY ^ 2) * q11EdgeS000G000082F02LogH4)) = N3.frac (200468656344732880418019244170392007325364586445) (1381454453713142714495605356051986348426495790879) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (1381454453713142714495605356051986348426495790879 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (1381454453713142714495605356051986348426495790879 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (200468656344732880418019244170392007325364586445 : Int) * 1381454453713142714495605356051986348426495790879 = (200468656344732880418019244170392007325364586445 : Int) * 1381454453713142714495605356051986348426495790879 := rfl
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS000G000082F02LogY ^ 2) * q11EdgeS000G000082F02LogH4)) = q11EdgeS000G000082F02LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G000082F02LogY ^ 2) 3 2 q11EdgeS000G000082F02LogH4 q11EdgeS000G000082F02LogH3 q11EdgeS000G000082F02LogH4_exact hBridge32
theorem q11EdgeS000G000082F02LogH2_exact : hsum (q11EdgeS000G000082F02LogY ^ 2) 2 4 = q11EdgeS000G000082F02LogH2 := by
  have hBridge1 : q11EdgeS000G000082F02LogY = N3.frac (-68094489917) (481661323971) := rfl
  have hInt2 : (481661323971 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (481661323971 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (231997631009496619208841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-68094489917 : Int) * (-68094489917 : Int) * (231997631009496619208841 : Int) = (4636859557056414666889 : Int) * 481661323971 * 481661323971 := rfl
  have hBridge6 : (q11EdgeS000G000082F02LogY * q11EdgeS000G000082F02LogY) = N3.frac (4636859557056414666889) (231997631009496619208841) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G000082F02LogY ^ 2) = (q11EdgeS000G000082F02LogY * q11EdgeS000G000082F02LogY) := pow_two q11EdgeS000G000082F02LogY
  have hBridge8 : (q11EdgeS000G000082F02LogY ^ 2) = N3.frac (4636859557056414666889) (231997631009496619208841) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G000082F02LogH2 = N3.frac (325141885634279073807400004780768658269729852879943265651068205162559264) (1602470803044837051145804918675346622790246889114299843359096727819806195) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G000082F02LogH3 = N3.frac (200468656344732880418019244170392007325364586445) (1381454453713142714495605356051986348426495790879) := rfl
  have hInt19 : (231997631009496619208841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1381454453713142714495605356051986348426495790879 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (320494160608967410229160983735069324558049377822859968671819345563961239 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (4636859557056414666889 : Int) * (200468656344732880418019244170392007325364586445 : Int) * (320494160608967410229160983735069324558049377822859968671819345563961239 : Int) = (929545005062332715647804209139866742336095011416659395849771919719605 : Int) * 231997631009496619208841 * 1381454453713142714495605356051986348426495790879 := rfl
  have hBridge23 : ((q11EdgeS000G000082F02LogY ^ 2) * q11EdgeS000G000082F02LogH3) = N3.frac (929545005062332715647804209139866742336095011416659395849771919719605) (320494160608967410229160983735069324558049377822859968671819345563961239) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (320494160608967410229160983735069324558049377822859968671819345563961239 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1602470803044837051145804918675346622790246889114299843359096727819806195 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 320494160608967410229160983735069324558049377822859968671819345563961239 + (929545005062332715647804209139866742336095011416659395849771919719605 : Int) * 5) * (1602470803044837051145804918675346622790246889114299843359096727819806195 : Int) = (325141885634279073807400004780768658269729852879943265651068205162559264 : Int) * 5 * 320494160608967410229160983735069324558049377822859968671819345563961239 := rfl
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS000G000082F02LogY ^ 2) * q11EdgeS000G000082F02LogH3)) = N3.frac (325141885634279073807400004780768658269729852879943265651068205162559264) (1602470803044837051145804918675346622790246889114299843359096727819806195) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (1602470803044837051145804918675346622790246889114299843359096727819806195 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (1602470803044837051145804918675346622790246889114299843359096727819806195 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (325141885634279073807400004780768658269729852879943265651068205162559264 : Int) * 1602470803044837051145804918675346622790246889114299843359096727819806195 = (325141885634279073807400004780768658269729852879943265651068205162559264 : Int) * 1602470803044837051145804918675346622790246889114299843359096727819806195 := rfl
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS000G000082F02LogY ^ 2) * q11EdgeS000G000082F02LogH3)) = q11EdgeS000G000082F02LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G000082F02LogY ^ 2) 2 3 q11EdgeS000G000082F02LogH3 q11EdgeS000G000082F02LogH2 q11EdgeS000G000082F02LogH3_exact hBridge32
theorem q11EdgeS000G000082F02LogH1_exact : hsum (q11EdgeS000G000082F02LogY ^ 2) 1 5 = q11EdgeS000G000082F02LogH1 := by
  have hBridge1 : q11EdgeS000G000082F02LogY = N3.frac (-68094489917) (481661323971) := rfl
  have hInt2 : (481661323971 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (481661323971 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (231997631009496619208841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-68094489917 : Int) * (-68094489917 : Int) * (231997631009496619208841 : Int) = (4636859557056414666889 : Int) * 481661323971 * 481661323971 := rfl
  have hBridge6 : (q11EdgeS000G000082F02LogY * q11EdgeS000G000082F02LogY) = N3.frac (4636859557056414666889) (231997631009496619208841) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G000082F02LogY ^ 2) = (q11EdgeS000G000082F02LogY * q11EdgeS000G000082F02LogY) := pow_two q11EdgeS000G000082F02LogY
  have hBridge8 : (q11EdgeS000G000082F02LogY ^ 2) = N3.frac (4636859557056414666889) (231997631009496619208841) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G000082F02LogH1 = N3.frac (125430780615898596586910349975028098075955176280227896374705262006910222681802739213096897866361) (371769430068287837656655039091330111950514684770291007554973226787707347514332564822370850569995) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G000082F02LogH2 = N3.frac (325141885634279073807400004780768658269729852879943265651068205162559264) (1602470803044837051145804918675346622790246889114299843359096727819806195) := rfl
  have hInt19 : (231997631009496619208841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1602470803044837051145804918675346622790246889114299843359096727819806195 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (371769430068287837656655039091330111950514684770291007554973226787707347514332564822370850569995 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (4636859557056414666889 : Int) * (325141885634279073807400004780768658269729852879943265651068205162559264 : Int) * (371769430068287837656655039091330111950514684770291007554973226787707347514332564822370850569995 : Int) = (1507637259802650701358670277918060759116948023464227189714186411007773510358550938973281009696 : Int) * 231997631009496619208841 * 1602470803044837051145804918675346622790246889114299843359096727819806195 := rfl
  have hBridge23 : ((q11EdgeS000G000082F02LogY ^ 2) * q11EdgeS000G000082F02LogH2) = N3.frac (1507637259802650701358670277918060759116948023464227189714186411007773510358550938973281009696) (371769430068287837656655039091330111950514684770291007554973226787707347514332564822370850569995) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (371769430068287837656655039091330111950514684770291007554973226787707347514332564822370850569995 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (371769430068287837656655039091330111950514684770291007554973226787707347514332564822370850569995 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 371769430068287837656655039091330111950514684770291007554973226787707347514332564822370850569995 + (1507637259802650701358670277918060759116948023464227189714186411007773510358550938973281009696 : Int) * 3) * (371769430068287837656655039091330111950514684770291007554973226787707347514332564822370850569995 : Int) = (125430780615898596586910349975028098075955176280227896374705262006910222681802739213096897866361 : Int) * 3 * 371769430068287837656655039091330111950514684770291007554973226787707347514332564822370850569995 := rfl
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS000G000082F02LogY ^ 2) * q11EdgeS000G000082F02LogH2)) = N3.frac (125430780615898596586910349975028098075955176280227896374705262006910222681802739213096897866361) (371769430068287837656655039091330111950514684770291007554973226787707347514332564822370850569995) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (371769430068287837656655039091330111950514684770291007554973226787707347514332564822370850569995 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (371769430068287837656655039091330111950514684770291007554973226787707347514332564822370850569995 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (125430780615898596586910349975028098075955176280227896374705262006910222681802739213096897866361 : Int) * 371769430068287837656655039091330111950514684770291007554973226787707347514332564822370850569995 = (125430780615898596586910349975028098075955176280227896374705262006910222681802739213096897866361 : Int) * 371769430068287837656655039091330111950514684770291007554973226787707347514332564822370850569995 := rfl
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS000G000082F02LogY ^ 2) * q11EdgeS000G000082F02LogH2)) = q11EdgeS000G000082F02LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G000082F02LogY ^ 2) 1 4 q11EdgeS000G000082F02LogH2 q11EdgeS000G000082F02LogH1 q11EdgeS000G000082F02LogH2_exact hBridge32
theorem q11EdgeS000G000082F02LogH0_exact : hsum (q11EdgeS000G000082F02LogY ^ 2) 0 6 = q11EdgeS000G000082F02LogH0 := by
  have hBridge1 : q11EdgeS000G000082F02LogY = N3.frac (-68094489917) (481661323971) := rfl
  have hInt2 : (481661323971 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (481661323971 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (231997631009496619208841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-68094489917 : Int) * (-68094489917 : Int) * (231997631009496619208841 : Int) = (4636859557056414666889 : Int) * 481661323971 * 481661323971 := rfl
  have hBridge6 : (q11EdgeS000G000082F02LogY * q11EdgeS000G000082F02LogY) = N3.frac (4636859557056414666889) (231997631009496619208841) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G000082F02LogY ^ 2) = (q11EdgeS000G000082F02LogY * q11EdgeS000G000082F02LogY) := pow_two q11EdgeS000G000082F02LogY
  have hBridge8 : (q11EdgeS000G000082F02LogY ^ 2) = N3.frac (4636859557056414666889) (231997631009496619208841) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G000082F02LogH0 = N3.frac (86831231971441375162735909569819161523856733083373114322916286461247806017575298312497526429558829007624213161446946724) (86249627057593499273302933574851384636218159392713149658382884383161891143410507803359776705345425496482926150793325795) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G000082F02LogH1 = N3.frac (125430780615898596586910349975028098075955176280227896374705262006910222681802739213096897866361) (371769430068287837656655039091330111950514684770291007554973226787707347514332564822370850569995) := rfl
  have hInt19 : (231997631009496619208841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (371769430068287837656655039091330111950514684770291007554973226787707347514332564822370850569995 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (86249627057593499273302933574851384636218159392713149658382884383161891143410507803359776705345425496482926150793325795 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (4636859557056414666889 : Int) * (125430780615898596586910349975028098075955176280227896374705262006910222681802739213096897866361 : Int) * (86249627057593499273302933574851384636218159392713149658382884383161891143410507803359776705345425496482926150793325795 : Int) = (581604913847875889432975994967776887638573690659964664533402078085914874164790509137749724213403511141287010653620929 : Int) * 231997631009496619208841 * 371769430068287837656655039091330111950514684770291007554973226787707347514332564822370850569995 := rfl
  have hBridge23 : ((q11EdgeS000G000082F02LogY ^ 2) * q11EdgeS000G000082F02LogH1) = N3.frac (581604913847875889432975994967776887638573690659964664533402078085914874164790509137749724213403511141287010653620929) (86249627057593499273302933574851384636218159392713149658382884383161891143410507803359776705345425496482926150793325795) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (86249627057593499273302933574851384636218159392713149658382884383161891143410507803359776705345425496482926150793325795 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (86249627057593499273302933574851384636218159392713149658382884383161891143410507803359776705345425496482926150793325795 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 86249627057593499273302933574851384636218159392713149658382884383161891143410507803359776705345425496482926150793325795 + (581604913847875889432975994967776887638573690659964664533402078085914874164790509137749724213403511141287010653620929 : Int) * 1) * (86249627057593499273302933574851384636218159392713149658382884383161891143410507803359776705345425496482926150793325795 : Int) = (86831231971441375162735909569819161523856733083373114322916286461247806017575298312497526429558829007624213161446946724 : Int) * 1 * 86249627057593499273302933574851384636218159392713149658382884383161891143410507803359776705345425496482926150793325795 := rfl
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS000G000082F02LogY ^ 2) * q11EdgeS000G000082F02LogH1)) = N3.frac (86831231971441375162735909569819161523856733083373114322916286461247806017575298312497526429558829007624213161446946724) (86249627057593499273302933574851384636218159392713149658382884383161891143410507803359776705345425496482926150793325795) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (86249627057593499273302933574851384636218159392713149658382884383161891143410507803359776705345425496482926150793325795 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (86249627057593499273302933574851384636218159392713149658382884383161891143410507803359776705345425496482926150793325795 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (86831231971441375162735909569819161523856733083373114322916286461247806017575298312497526429558829007624213161446946724 : Int) * 86249627057593499273302933574851384636218159392713149658382884383161891143410507803359776705345425496482926150793325795 = (86831231971441375162735909569819161523856733083373114322916286461247806017575298312497526429558829007624213161446946724 : Int) * 86249627057593499273302933574851384636218159392713149658382884383161891143410507803359776705345425496482926150793325795 := rfl
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS000G000082F02LogY ^ 2) * q11EdgeS000G000082F02LogH1)) = q11EdgeS000G000082F02LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G000082F02LogY ^ 2) 0 5 q11EdgeS000G000082F02LogH1 q11EdgeS000G000082F02LogH0 q11EdgeS000G000082F02LogH1_exact hBridge32
theorem q11EdgeS000G000082F02LogP0_exact : (q11EdgeS000G000082F02LogY ^ 2) ^ (0 : Nat) = q11EdgeS000G000082F02LogP0 := by
  have hBridge1 : q11EdgeS000G000082F02LogP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS000G000082F02LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS000G000082F02LogP1_exact : (q11EdgeS000G000082F02LogY ^ 2) ^ (1 : Nat) = q11EdgeS000G000082F02LogP1 := by
  have hBridge1 : q11EdgeS000G000082F02LogP1 = N3.frac (4636859557056414666889) (231997631009496619208841) := rfl
  have hBridge2 : q11EdgeS000G000082F02LogP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS000G000082F02LogY = N3.frac (-68094489917) (481661323971) := rfl
  have hInt4 : (481661323971 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (481661323971 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (231997631009496619208841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-68094489917 : Int) * (-68094489917 : Int) * (231997631009496619208841 : Int) = (4636859557056414666889 : Int) * 481661323971 * 481661323971 := rfl
  have hBridge8 : (q11EdgeS000G000082F02LogY * q11EdgeS000G000082F02LogY) = N3.frac (4636859557056414666889) (231997631009496619208841) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G000082F02LogY ^ 2) = (q11EdgeS000G000082F02LogY * q11EdgeS000G000082F02LogY) := pow_two q11EdgeS000G000082F02LogY
  have hBridge10 : (q11EdgeS000G000082F02LogY ^ 2) = N3.frac (4636859557056414666889) (231997631009496619208841) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (231997631009496619208841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (231997631009496619208841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) * (4636859557056414666889 : Int) * (231997631009496619208841 : Int) = (4636859557056414666889 : Int) * 1 * 231997631009496619208841 := rfl
  have hBridge15 : (q11EdgeS000G000082F02LogP0 * (q11EdgeS000G000082F02LogY ^ 2)) = N3.frac (4636859557056414666889) (231997631009496619208841) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (231997631009496619208841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (231997631009496619208841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (4636859557056414666889 : Int) * 231997631009496619208841 = (4636859557056414666889 : Int) * 231997631009496619208841 := rfl
  have hBridge19 : (q11EdgeS000G000082F02LogP0 * (q11EdgeS000G000082F02LogY ^ 2)) = q11EdgeS000G000082F02LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G000082F02LogY ^ 2) 0 q11EdgeS000G000082F02LogP0 q11EdgeS000G000082F02LogP1 q11EdgeS000G000082F02LogP0_exact hBridge19
theorem q11EdgeS000G000082F02LogP2_exact : (q11EdgeS000G000082F02LogY ^ 2) ^ (2 : Nat) = q11EdgeS000G000082F02LogP2 := by
  have hBridge1 : q11EdgeS000G000082F02LogP2 = N3.frac (21500466551865410023641644830986196832938321) (53822900794018547318010598287739727860772563281) := rfl
  have hBridge2 : q11EdgeS000G000082F02LogP1 = N3.frac (4636859557056414666889) (231997631009496619208841) := rfl
  have hBridge3 : q11EdgeS000G000082F02LogY = N3.frac (-68094489917) (481661323971) := rfl
  have hInt4 : (481661323971 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (481661323971 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (231997631009496619208841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-68094489917 : Int) * (-68094489917 : Int) * (231997631009496619208841 : Int) = (4636859557056414666889 : Int) * 481661323971 * 481661323971 := rfl
  have hBridge8 : (q11EdgeS000G000082F02LogY * q11EdgeS000G000082F02LogY) = N3.frac (4636859557056414666889) (231997631009496619208841) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G000082F02LogY ^ 2) = (q11EdgeS000G000082F02LogY * q11EdgeS000G000082F02LogY) := pow_two q11EdgeS000G000082F02LogY
  have hBridge10 : (q11EdgeS000G000082F02LogY ^ 2) = N3.frac (4636859557056414666889) (231997631009496619208841) := hBridge9.trans hBridge8
  have hInt11 : (231997631009496619208841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (231997631009496619208841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (53822900794018547318010598287739727860772563281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (4636859557056414666889 : Int) * (4636859557056414666889 : Int) * (53822900794018547318010598287739727860772563281 : Int) = (21500466551865410023641644830986196832938321 : Int) * 231997631009496619208841 * 231997631009496619208841 := rfl
  have hBridge15 : (q11EdgeS000G000082F02LogP1 * (q11EdgeS000G000082F02LogY ^ 2)) = N3.frac (21500466551865410023641644830986196832938321) (53822900794018547318010598287739727860772563281) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (53822900794018547318010598287739727860772563281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (53822900794018547318010598287739727860772563281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (21500466551865410023641644830986196832938321 : Int) * 53822900794018547318010598287739727860772563281 = (21500466551865410023641644830986196832938321 : Int) * 53822900794018547318010598287739727860772563281 := rfl
  have hBridge19 : (q11EdgeS000G000082F02LogP1 * (q11EdgeS000G000082F02LogY ^ 2)) = q11EdgeS000G000082F02LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G000082F02LogY ^ 2) 1 q11EdgeS000G000082F02LogP1 q11EdgeS000G000082F02LogP2 q11EdgeS000G000082F02LogP1_exact hBridge19
theorem q11EdgeS000G000082F02LogP3_exact : (q11EdgeS000G000082F02LogY ^ 2) ^ (3 : Nat) = q11EdgeS000G000082F02LogP3 := by
  have hBridge1 : q11EdgeS000G000082F02LogP3 = N3.frac (99694643812188904304327930325803141527741321120070999162297953369) (12486785478271457541395882483184519138625300434656881896304649827167321) := rfl
  have hBridge2 : q11EdgeS000G000082F02LogP2 = N3.frac (21500466551865410023641644830986196832938321) (53822900794018547318010598287739727860772563281) := rfl
  have hBridge3 : q11EdgeS000G000082F02LogY = N3.frac (-68094489917) (481661323971) := rfl
  have hInt4 : (481661323971 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (481661323971 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (231997631009496619208841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-68094489917 : Int) * (-68094489917 : Int) * (231997631009496619208841 : Int) = (4636859557056414666889 : Int) * 481661323971 * 481661323971 := rfl
  have hBridge8 : (q11EdgeS000G000082F02LogY * q11EdgeS000G000082F02LogY) = N3.frac (4636859557056414666889) (231997631009496619208841) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G000082F02LogY ^ 2) = (q11EdgeS000G000082F02LogY * q11EdgeS000G000082F02LogY) := pow_two q11EdgeS000G000082F02LogY
  have hBridge10 : (q11EdgeS000G000082F02LogY ^ 2) = N3.frac (4636859557056414666889) (231997631009496619208841) := hBridge9.trans hBridge8
  have hInt11 : (53822900794018547318010598287739727860772563281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (231997631009496619208841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (12486785478271457541395882483184519138625300434656881896304649827167321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (21500466551865410023641644830986196832938321 : Int) * (4636859557056414666889 : Int) * (12486785478271457541395882483184519138625300434656881896304649827167321 : Int) = (99694643812188904304327930325803141527741321120070999162297953369 : Int) * 53822900794018547318010598287739727860772563281 * 231997631009496619208841 := rfl
  have hBridge15 : (q11EdgeS000G000082F02LogP2 * (q11EdgeS000G000082F02LogY ^ 2)) = N3.frac (99694643812188904304327930325803141527741321120070999162297953369) (12486785478271457541395882483184519138625300434656881896304649827167321) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (12486785478271457541395882483184519138625300434656881896304649827167321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (12486785478271457541395882483184519138625300434656881896304649827167321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (99694643812188904304327930325803141527741321120070999162297953369 : Int) * 12486785478271457541395882483184519138625300434656881896304649827167321 = (99694643812188904304327930325803141527741321120070999162297953369 : Int) * 12486785478271457541395882483184519138625300434656881896304649827167321 := rfl
  have hBridge19 : (q11EdgeS000G000082F02LogP2 * (q11EdgeS000G000082F02LogY ^ 2)) = q11EdgeS000G000082F02LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G000082F02LogY ^ 2) 2 q11EdgeS000G000082F02LogP2 q11EdgeS000G000082F02LogP3 q11EdgeS000G000082F02LogP2_exact hBridge19
theorem q11EdgeS000G000082F02LogP4_exact : (q11EdgeS000G000082F02LogY ^ 2) ^ (4 : Nat) = q11EdgeS000G000082F02LogP4 := by
  have hBridge1 : q11EdgeS000G000082F02LogP4 = N3.frac (462270061947883274134163542307500978963879910930084406167789844950358434620078590299041) (2896904649882762371350558746166208664549465076132137721207583585358758552059734271343149484961) := rfl
  have hBridge2 : q11EdgeS000G000082F02LogP3 = N3.frac (99694643812188904304327930325803141527741321120070999162297953369) (12486785478271457541395882483184519138625300434656881896304649827167321) := rfl
  have hBridge3 : q11EdgeS000G000082F02LogY = N3.frac (-68094489917) (481661323971) := rfl
  have hInt4 : (481661323971 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (481661323971 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (231997631009496619208841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-68094489917 : Int) * (-68094489917 : Int) * (231997631009496619208841 : Int) = (4636859557056414666889 : Int) * 481661323971 * 481661323971 := rfl
  have hBridge8 : (q11EdgeS000G000082F02LogY * q11EdgeS000G000082F02LogY) = N3.frac (4636859557056414666889) (231997631009496619208841) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G000082F02LogY ^ 2) = (q11EdgeS000G000082F02LogY * q11EdgeS000G000082F02LogY) := pow_two q11EdgeS000G000082F02LogY
  have hBridge10 : (q11EdgeS000G000082F02LogY ^ 2) = N3.frac (4636859557056414666889) (231997631009496619208841) := hBridge9.trans hBridge8
  have hInt11 : (12486785478271457541395882483184519138625300434656881896304649827167321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (231997631009496619208841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2896904649882762371350558746166208664549465076132137721207583585358758552059734271343149484961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (99694643812188904304327930325803141527741321120070999162297953369 : Int) * (4636859557056414666889 : Int) * (2896904649882762371350558746166208664549465076132137721207583585358758552059734271343149484961 : Int) = (462270061947883274134163542307500978963879910930084406167789844950358434620078590299041 : Int) * 12486785478271457541395882483184519138625300434656881896304649827167321 * 231997631009496619208841 := rfl
  have hBridge15 : (q11EdgeS000G000082F02LogP3 * (q11EdgeS000G000082F02LogY ^ 2)) = N3.frac (462270061947883274134163542307500978963879910930084406167789844950358434620078590299041) (2896904649882762371350558746166208664549465076132137721207583585358758552059734271343149484961) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (2896904649882762371350558746166208664549465076132137721207583585358758552059734271343149484961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (2896904649882762371350558746166208664549465076132137721207583585358758552059734271343149484961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (462270061947883274134163542307500978963879910930084406167789844950358434620078590299041 : Int) * 2896904649882762371350558746166208664549465076132137721207583585358758552059734271343149484961 = (462270061947883274134163542307500978963879910930084406167789844950358434620078590299041 : Int) * 2896904649882762371350558746166208664549465076132137721207583585358758552059734271343149484961 := rfl
  have hBridge19 : (q11EdgeS000G000082F02LogP3 * (q11EdgeS000G000082F02LogY ^ 2)) = q11EdgeS000G000082F02LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G000082F02LogY ^ 2) 3 q11EdgeS000G000082F02LogP3 q11EdgeS000G000082F02LogP4 q11EdgeS000G000082F02LogP3_exact hBridge19
theorem q11EdgeS000G000082F02LogP5_exact : (q11EdgeS000G000082F02LogY ^ 2) ^ (5 : Nat) = q11EdgeS000G000082F02LogP5 := by
  have hBridge1 : q11EdgeS000G000082F02LogP5 = N3.frac (2143481354684103407146994350738443253229448448930759319093905790068226939287902505349438967727558104911153449) (672075016033196098233529352531309490671829813449712854480905592596066684234367593272933324976717601271295528447740201) := rfl
  have hBridge2 : q11EdgeS000G000082F02LogP4 = N3.frac (462270061947883274134163542307500978963879910930084406167789844950358434620078590299041) (2896904649882762371350558746166208664549465076132137721207583585358758552059734271343149484961) := rfl
  have hBridge3 : q11EdgeS000G000082F02LogY = N3.frac (-68094489917) (481661323971) := rfl
  have hInt4 : (481661323971 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (481661323971 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (231997631009496619208841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-68094489917 : Int) * (-68094489917 : Int) * (231997631009496619208841 : Int) = (4636859557056414666889 : Int) * 481661323971 * 481661323971 := rfl
  have hBridge8 : (q11EdgeS000G000082F02LogY * q11EdgeS000G000082F02LogY) = N3.frac (4636859557056414666889) (231997631009496619208841) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G000082F02LogY ^ 2) = (q11EdgeS000G000082F02LogY * q11EdgeS000G000082F02LogY) := pow_two q11EdgeS000G000082F02LogY
  have hBridge10 : (q11EdgeS000G000082F02LogY ^ 2) = N3.frac (4636859557056414666889) (231997631009496619208841) := hBridge9.trans hBridge8
  have hInt11 : (2896904649882762371350558746166208664549465076132137721207583585358758552059734271343149484961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (231997631009496619208841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (672075016033196098233529352531309490671829813449712854480905592596066684234367593272933324976717601271295528447740201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (462270061947883274134163542307500978963879910930084406167789844950358434620078590299041 : Int) * (4636859557056414666889 : Int) * (672075016033196098233529352531309490671829813449712854480905592596066684234367593272933324976717601271295528447740201 : Int) = (2143481354684103407146994350738443253229448448930759319093905790068226939287902505349438967727558104911153449 : Int) * 2896904649882762371350558746166208664549465076132137721207583585358758552059734271343149484961 * 231997631009496619208841 := rfl
  have hBridge15 : (q11EdgeS000G000082F02LogP4 * (q11EdgeS000G000082F02LogY ^ 2)) = N3.frac (2143481354684103407146994350738443253229448448930759319093905790068226939287902505349438967727558104911153449) (672075016033196098233529352531309490671829813449712854480905592596066684234367593272933324976717601271295528447740201) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (672075016033196098233529352531309490671829813449712854480905592596066684234367593272933324976717601271295528447740201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (672075016033196098233529352531309490671829813449712854480905592596066684234367593272933324976717601271295528447740201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (2143481354684103407146994350738443253229448448930759319093905790068226939287902505349438967727558104911153449 : Int) * 672075016033196098233529352531309490671829813449712854480905592596066684234367593272933324976717601271295528447740201 = (2143481354684103407146994350738443253229448448930759319093905790068226939287902505349438967727558104911153449 : Int) * 672075016033196098233529352531309490671829813449712854480905592596066684234367593272933324976717601271295528447740201 := rfl
  have hBridge19 : (q11EdgeS000G000082F02LogP4 * (q11EdgeS000G000082F02LogY ^ 2)) = q11EdgeS000G000082F02LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G000082F02LogY ^ 2) 4 q11EdgeS000G000082F02LogP4 q11EdgeS000G000082F02LogP5 q11EdgeS000G000082F02LogP4_exact hBridge19
theorem q11EdgeS000G000082F02LogP6_exact : (q11EdgeS000G000082F02LogY ^ 2) ^ (6 : Nat) = q11EdgeS000G000082F02LogP6 := by
  have hBridge1 : q11EdgeS000G000082F02LogP6 = N3.frac (9939022004839215386013089012584388234193613261560786587739016158348008917938616893776572748802539510937476717683116929766098450161) (155919811580370952655665067676826762801176150471490946982386440925997696090899201484614325957001186997362890352098923772634310556434930317041) := rfl
  have hBridge2 : q11EdgeS000G000082F02LogP5 = N3.frac (2143481354684103407146994350738443253229448448930759319093905790068226939287902505349438967727558104911153449) (672075016033196098233529352531309490671829813449712854480905592596066684234367593272933324976717601271295528447740201) := rfl
  have hBridge3 : q11EdgeS000G000082F02LogY = N3.frac (-68094489917) (481661323971) := rfl
  have hInt4 : (481661323971 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (481661323971 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (231997631009496619208841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-68094489917 : Int) * (-68094489917 : Int) * (231997631009496619208841 : Int) = (4636859557056414666889 : Int) * 481661323971 * 481661323971 := rfl
  have hBridge8 : (q11EdgeS000G000082F02LogY * q11EdgeS000G000082F02LogY) = N3.frac (4636859557056414666889) (231997631009496619208841) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G000082F02LogY ^ 2) = (q11EdgeS000G000082F02LogY * q11EdgeS000G000082F02LogY) := pow_two q11EdgeS000G000082F02LogY
  have hBridge10 : (q11EdgeS000G000082F02LogY ^ 2) = N3.frac (4636859557056414666889) (231997631009496619208841) := hBridge9.trans hBridge8
  have hInt11 : (672075016033196098233529352531309490671829813449712854480905592596066684234367593272933324976717601271295528447740201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (231997631009496619208841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (155919811580370952655665067676826762801176150471490946982386440925997696090899201484614325957001186997362890352098923772634310556434930317041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (2143481354684103407146994350738443253229448448930759319093905790068226939287902505349438967727558104911153449 : Int) * (4636859557056414666889 : Int) * (155919811580370952655665067676826762801176150471490946982386440925997696090899201484614325957001186997362890352098923772634310556434930317041 : Int) = (9939022004839215386013089012584388234193613261560786587739016158348008917938616893776572748802539510937476717683116929766098450161 : Int) * 672075016033196098233529352531309490671829813449712854480905592596066684234367593272933324976717601271295528447740201 * 231997631009496619208841 := rfl
  have hBridge15 : (q11EdgeS000G000082F02LogP5 * (q11EdgeS000G000082F02LogY ^ 2)) = N3.frac (9939022004839215386013089012584388234193613261560786587739016158348008917938616893776572748802539510937476717683116929766098450161) (155919811580370952655665067676826762801176150471490946982386440925997696090899201484614325957001186997362890352098923772634310556434930317041) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (155919811580370952655665067676826762801176150471490946982386440925997696090899201484614325957001186997362890352098923772634310556434930317041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (155919811580370952655665067676826762801176150471490946982386440925997696090899201484614325957001186997362890352098923772634310556434930317041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (9939022004839215386013089012584388234193613261560786587739016158348008917938616893776572748802539510937476717683116929766098450161 : Int) * 155919811580370952655665067676826762801176150471490946982386440925997696090899201484614325957001186997362890352098923772634310556434930317041 = (9939022004839215386013089012584388234193613261560786587739016158348008917938616893776572748802539510937476717683116929766098450161 : Int) * 155919811580370952655665067676826762801176150471490946982386440925997696090899201484614325957001186997362890352098923772634310556434930317041 := rfl
  have hBridge19 : (q11EdgeS000G000082F02LogP5 * (q11EdgeS000G000082F02LogY ^ 2)) = q11EdgeS000G000082F02LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G000082F02LogY ^ 2) 5 q11EdgeS000G000082F02LogP5 q11EdgeS000G000082F02LogP6 q11EdgeS000G000082F02LogP5_exact hBridge19
def q11EdgeS000G000082F02LogPositive : QI := ⟨((1748817680417 : Rat) / 549755813888), ((3497635360877 : Rat) / 1099511627776)⟩
theorem q11EdgeS000G000082F02LogPositive_exact : logPos q11EdgeS000G000082F02LogArgument q11EdgeS000G000082F02LogK = q11EdgeS000G000082F02LogPositive := by
  refine q11LogPos082_exact q11EdgeS000G000082F02LogArgument q11EdgeS000G000082F02LogK q11EdgeS000G000082F02LogDown q11EdgeS000G000082F02LogUp q11EdgeS000G000082F02LogY q11EdgeS000G000082F02LogH0 q11EdgeS000G000082F02LogP6 q11EdgeS000G000082F02LogPositive
    q11EdgeS000G000082F02LogDown_exact q11EdgeS000G000082F02LogUp_exact q11EdgeS000G000082F02LogY_exact q11EdgeS000G000082F02LogH0_exact q11EdgeS000G000082F02LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G000082F02LogDown = N3.frac (206783417027) (274877906944) := rfl
  have hBridge5 : q11EdgeS000G000082F02LogUp = N3.frac (827133668109) (1099511627776) := rfl
  have hBridge6 : q11EdgeS000G000082F02LogY = N3.frac (-68094489917) (481661323971) := rfl
  have hBridge7 : q11EdgeS000G000082F02LogH0 = N3.frac (86831231971441375162735909569819161523856733083373114322916286461247806017575298312497526429558829007624213161446946724) (86249627057593499273302933574851384636218159392713149658382884383161891143410507803359776705345425496482926150793325795) := rfl
  have hBridge8 : q11EdgeS000G000082F02LogP6 = N3.frac (9939022004839215386013089012584388234193613261560786587739016158348008917938616893776572748802539510937476717683116929766098450161) (155919811580370952655665067676826762801176150471490946982386440925997696090899201484614325957001186997362890352098923772634310556434930317041) := rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : 0 < (274877906944 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 274877906943 rfl
  have hInt11 : (0 : Int) * 274877906944 < (206783417027 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 206783417026 rfl
  have hBridge12 : (0 : Rat) < q11EdgeS000G000082F02LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (481661323971 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 481661323970 rfl
  have hInt14 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt15 : (-68094489917 : Int) * 1 < (0 : Int) * 481661323971 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 68094489916 rfl
  have hBridge16 : q11EdgeS000G000082F02LogY < (0 : Rat) := by simpa only [hBridge6, hBridge1] using N3.lt hInt13 hInt14 hInt15
  have hBridge17 : (-q11EdgeS000G000082F02LogY) = N3.frac (68094489917) (481661323971) := (congrArg (fun a : Rat => -a) hBridge6).trans (N3.neg (-68094489917) (481661323971))
  have hInt18 : (481661323971 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (86249627057593499273302933574851384636218159392713149658382884383161891143410507803359776705345425496482926150793325795 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (41543109560565469929101917359821185953443406851486924994278166450839576147367284220919696969943601997524306213787332094410046131945 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (-68094489917 : Int) * (86831231971441375162735909569819161523856733083373114322916286461247806017575298312497526429558829007624213161446946724 : Int) * (41543109560565469929101917359821185953443406851486924994278166450839576147367284220919696969943601997524306213787332094410046131945 : Int) = (-5912728449960002752975534628335874701899656665898310853610711350470522338102153075728629928545034692617994099247207806827854181908 : Int) * 481661323971 * 86249627057593499273302933574851384636218159392713149658382884383161891143410507803359776705345425496482926150793325795 := rfl
  have hBridge22 : (q11EdgeS000G000082F02LogY * q11EdgeS000G000082F02LogH0) = N3.frac (-5912728449960002752975534628335874701899656665898310853610711350470522338102153075728629928545034692617994099247207806827854181908) (41543109560565469929101917359821185953443406851486924994278166450839576147367284220919696969943601997524306213787332094410046131945) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (41543109560565469929101917359821185953443406851486924994278166450839576147367284220919696969943601997524306213787332094410046131945 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (41543109560565469929101917359821185953443406851486924994278166450839576147367284220919696969943601997524306213787332094410046131945 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (2 : Int) * (-5912728449960002752975534628335874701899656665898310853610711350470522338102153075728629928545034692617994099247207806827854181908 : Int) * (41543109560565469929101917359821185953443406851486924994278166450839576147367284220919696969943601997524306213787332094410046131945 : Int) = (-11825456899920005505951069256671749403799313331796621707221422700941044676204306151457259857090069385235988198494415613655708363816 : Int) * 1 * 41543109560565469929101917359821185953443406851486924994278166450839576147367284220919696969943601997524306213787332094410046131945 := rfl
  have hBridge27 : ((2 : Rat) * (q11EdgeS000G000082F02LogY * q11EdgeS000G000082F02LogH0)) = N3.frac (-11825456899920005505951069256671749403799313331796621707221422700941044676204306151457259857090069385235988198494415613655708363816) (41543109560565469929101917359821185953443406851486924994278166450839576147367284220919696969943601997524306213787332094410046131945) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge22).trans (N3.mul hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (481661323971 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (155919811580370952655665067676826762801176150471490946982386440925997696090899201484614325957001186997362890352098923772634310556434930317041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (75100542879110330931438194970755695726820477272087445413876820353574629533238200550986025026762943345968359852535269983091248201033230250217094843089811 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (68094489917 : Int) * (9939022004839215386013089012584388234193613261560786587739016158348008917938616893776572748802539510937476717683116929766098450161 : Int) * (75100542879110330931438194970755695726820477272087445413876820353574629533238200550986025026762943345968359852535269983091248201033230250217094843089811 : Int) = (676792633693365077309059552597451110724910432865148465981383271622128568639597228498194693094151500551526119569695261375089588082917541526637 : Int) * 481661323971 * 155919811580370952655665067676826762801176150471490946982386440925997696090899201484614325957001186997362890352098923772634310556434930317041 := rfl
  have hBridge32 : ((-q11EdgeS000G000082F02LogY) * q11EdgeS000G000082F02LogP6) = N3.frac (676792633693365077309059552597451110724910432865148465981383271622128568639597228498194693094151500551526119569695261375089588082917541526637) (75100542879110330931438194970755695726820477272087445413876820353574629533238200550986025026762943345968359852535269983091248201033230250217094843089811) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge8).trans (N3.mul hInt28 hInt29 hInt30 hInt31)
  have hInt33 : (481661323971 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (481661323971 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (231997631009496619208841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (-68094489917 : Int) * (-68094489917 : Int) * (231997631009496619208841 : Int) = (4636859557056414666889 : Int) * 481661323971 * 481661323971 := rfl
  have hBridge37 : (q11EdgeS000G000082F02LogY * q11EdgeS000G000082F02LogY) = N3.frac (4636859557056414666889) (231997631009496619208841) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt33 hInt34 hInt35 hInt36)
  have hBridge38 : (q11EdgeS000G000082F02LogY ^ 2) = (q11EdgeS000G000082F02LogY * q11EdgeS000G000082F02LogY) := pow_two q11EdgeS000G000082F02LogY
  have hBridge39 : (q11EdgeS000G000082F02LogY ^ 2) = N3.frac (4636859557056414666889) (231997631009496619208841) := hBridge38.trans hBridge37
  have hInt40 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (231997631009496619208841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : (231997631009496619208841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt43 : ((1 : Int) * 231997631009496619208841 - (4636859557056414666889 : Int) * 1) * (231997631009496619208841 : Int) = (227360771452440204541952 : Int) * 1 * 231997631009496619208841 := rfl
  have hBridge44 : ((1 : Rat) - (q11EdgeS000G000082F02LogY ^ 2)) = N3.frac (227360771452440204541952) (231997631009496619208841) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge39).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (75100542879110330931438194970755695726820477272087445413876820353574629533238200550986025026762943345968359852535269983091248201033230250217094843089811 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (231997631009496619208841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (73599533284857735786614728450547094908528915687598160763380969795715642076167454766739491482308761242620284055971622673544003833426106475932363933089792 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt48 : (227360771452440204541952 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (676792633693365077309059552597451110724910432865148465981383271622128568639597228498194693094151500551526119569695261375089588082917541526637 : Int) * 231997631009496619208841 * (73599533284857735786614728450547094908528915687598160763380969795715642076167454766739491482308761242620284055971622673544003833426106475932363933089792 : Int) = (676792633693365077309059552597451110724910432865148465981383271622128568639597228498194693094151500551526119569695261375089588082917541526637 : Int) * 75100542879110330931438194970755695726820477272087445413876820353574629533238200550986025026762943345968359852535269983091248201033230250217094843089811 * (227360771452440204541952 : Int) := rfl
  have hBridge50 : (((-q11EdgeS000G000082F02LogY) * q11EdgeS000G000082F02LogP6) / ((1 : Rat) - (q11EdgeS000G000082F02LogY ^ 2))) = N3.frac (676792633693365077309059552597451110724910432865148465981383271622128568639597228498194693094151500551526119569695261375089588082917541526637) (73599533284857735786614728450547094908528915687598160763380969795715642076167454766739491482308761242620284055971622673544003833426106475932363933089792) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge32 hBridge44).trans (N3.div hInt45 hInt48 hInt46 hInt47 hInt49)
  have hInt51 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt52 : (73599533284857735786614728450547094908528915687598160763380969795715642076167454766739491482308761242620284055971622673544003833426106475932363933089792 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt53 : (36799766642428867893307364225273547454264457843799080381690484897857821038083727383369745741154380621310142027985811336772001916713053237966181966544896 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (2 : Int) * (676792633693365077309059552597451110724910432865148465981383271622128568639597228498194693094151500551526119569695261375089588082917541526637 : Int) * (36799766642428867893307364225273547454264457843799080381690484897857821038083727383369745741154380621310142027985811336772001916713053237966181966544896 : Int) = (676792633693365077309059552597451110724910432865148465981383271622128568639597228498194693094151500551526119569695261375089588082917541526637 : Int) * 1 * 73599533284857735786614728450547094908528915687598160763380969795715642076167454766739491482308761242620284055971622673544003833426106475932363933089792 := rfl
  have hBridge55 : ((2 : Rat) * (((-q11EdgeS000G000082F02LogY) * q11EdgeS000G000082F02LogP6) / ((1 : Rat) - (q11EdgeS000G000082F02LogY ^ 2)))) = N3.frac (676792633693365077309059552597451110724910432865148465981383271622128568639597228498194693094151500551526119569695261375089588082917541526637) (36799766642428867893307364225273547454264457843799080381690484897857821038083727383369745741154380621310142027985811336772001916713053237966181966544896) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge50).trans (N3.mul hInt51 hInt52 hInt53 hInt54)
  have hInt56 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge57 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt56
  have hBridge58 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge60 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hBridge61 : (q11EdgeS000G000082F02LogK : Rat) = (5 : Rat) := by simp only [q11EdgeS000G000082F02LogK, Int.cast_ofNat]
  have hBridge62 : (q11EdgeS000G000082F02LogK : Rat) = N3.frac (5) (1) := hBridge61.trans hBridge60
  have hInt63 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt64 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt65 : (0 : Int) * 1 ≤ (5 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 5 rfl
  have hBridge66 : (0 : Rat) ≤ (q11EdgeS000G000082F02LogK : Rat) := by simpa only [hBridge1, hBridge62] using N3.le hInt63 hInt64 hInt65
  have hInt67 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt68 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : ((827133668109 : Int) * 274877906944 - (206783417027 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 274877906944 := rfl
  have hBridge71 : (q11EdgeS000G000082F02LogUp - q11EdgeS000G000082F02LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt67 hInt68 hInt69 hInt70)
  have hInt72 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt73 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (827133668108 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (206783417027 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : (1 : Int) * 274877906944 * (827133668108 : Int) = (1 : Int) * 1099511627776 * (206783417027 : Int) := rfl
  have hBridge77 : ((q11EdgeS000G000082F02LogUp - q11EdgeS000G000082F02LogDown) / q11EdgeS000G000082F02LogDown) = N3.frac (1) (827133668108) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge71 hBridge4).trans (N3.div hInt72 hInt75 hInt73 hInt74 hInt76)
  have hInt78 : (41543109560565469929101917359821185953443406851486924994278166450839576147367284220919696969943601997524306213787332094410046131945 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt79 : (36799766642428867893307364225273547454264457843799080381690484897857821038083727383369745741154380621310142027985811336772001916713053237966181966544896 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt80 : (1287991832485010376265757747884574160899256024532967813359166971425023736332930458417941100940403321745854970979503396787020067084956863328816368829071360 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt81 : ((-11825456899920005505951069256671749403799313331796621707221422700941044676204306151457259857090069385235988198494415613655708363816 : Int) * 36799766642428867893307364225273547454264457843799080381690484897857821038083727383369745741154380621310142027985811336772001916713053237966181966544896 - (676792633693365077309059552597451110724910432865148465981383271622128568639597228498194693094151500551526119569695261375089588082917541526637 : Int) * 41543109560565469929101917359821185953443406851486924994278166450839576147367284220919696969943601997524306213787332094410046131945) * (1287991832485010376265757747884574160899256024532967813359166971425023736332930458417941100940403321745854970979503396787020067084956863328816368829071360 : Int) = (-366633409597786982464603016854502218545614073712390004923238505880637936859045152767489081159809768752134897090657106719169354793851817947996075451269863 : Int) * 41543109560565469929101917359821185953443406851486924994278166450839576147367284220919696969943601997524306213787332094410046131945 * 36799766642428867893307364225273547454264457843799080381690484897857821038083727383369745741154380621310142027985811336772001916713053237966181966544896 := rfl
  have hBridge82 : (((2 : Rat) * (q11EdgeS000G000082F02LogY * q11EdgeS000G000082F02LogH0)) - ((2 : Rat) * (((-q11EdgeS000G000082F02LogY) * q11EdgeS000G000082F02LogP6) / ((1 : Rat) - (q11EdgeS000G000082F02LogY ^ 2))))) = N3.frac (-366633409597786982464603016854502218545614073712390004923238505880637936859045152767489081159809768752134897090657106719169354793851817947996075451269863) (1287991832485010376265757747884574160899256024532967813359166971425023736332930458417941100940403321745854970979503396787020067084956863328816368829071360) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge27 hBridge55).trans (N3.sub hInt78 hInt79 hInt80 hInt81)
  have hInt83 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt84 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt85 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt86 : (5 : Int) * (693147180559945309417 : Int) * (200000000000000000000 : Int) = (693147180559945309417 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge87 : ((q11EdgeS000G000082F02LogK : Rat) * L2.lo) = N3.frac (693147180559945309417) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge58).trans (N3.mul hInt83 hInt84 hInt85 hInt86)
  have hInt88 : (1287991832485010376265757747884574160899256024532967813359166971425023736332930458417941100940403321745854970979503396787020067084956863328816368829071360 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt90 : (24566494607639510655703692395869715898499603739413601176436747959614252783449753921850988405998293337742900294866626678219224302004945055557563187200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt91 : ((-366633409597786982464603016854502218545614073712390004923238505880637936859045152767489081159809768752134897090657106719169354793851817947996075451269863 : Int) * 200000000000000000000 + (693147180559945309417 : Int) * 1287991832485010376265757747884574160899256024532967813359166971425023736332930458417941100940403321745854970979503396787020067084956863328816368829071360) * (24566494607639510655703692395869715898499603739413601176436747959614252783449753921850988405998293337742900294866626678219224302004945055557563187200000000000000000000 : Int) = (78148005042234890294438960770705072076821872566850329732726976145264516150319764260532139754882015118646701629357391576942037031506422210854485680027828679955821672437 : Int) * 1287991832485010376265757747884574160899256024532967813359166971425023736332930458417941100940403321745854970979503396787020067084956863328816368829071360 * 200000000000000000000 := rfl
  have hBridge92 : ((((2 : Rat) * (q11EdgeS000G000082F02LogY * q11EdgeS000G000082F02LogH0)) - ((2 : Rat) * (((-q11EdgeS000G000082F02LogY) * q11EdgeS000G000082F02LogP6) / ((1 : Rat) - (q11EdgeS000G000082F02LogY ^ 2))))) + ((q11EdgeS000G000082F02LogK : Rat) * L2.lo)) = N3.frac (78148005042234890294438960770705072076821872566850329732726976145264516150319764260532139754882015118646701629357391576942037031506422210854485680027828679955821672437) (24566494607639510655703692395869715898499603739413601176436747959614252783449753921850988405998293337742900294866626678219224302004945055557563187200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge82 hBridge87).trans (N3.add hInt88 hInt89 hInt90 hInt91)
  have hInt93 : (41543109560565469929101917359821185953443406851486924994278166450839576147367284220919696969943601997524306213787332094410046131945 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (36799766642428867893307364225273547454264457843799080381690484897857821038083727383369745741154380621310142027985811336772001916713053237966181966544896 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt95 : (1287991832485010376265757747884574160899256024532967813359166971425023736332930458417941100940403321745854970979503396787020067084956863328816368829071360 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt96 : ((-11825456899920005505951069256671749403799313331796621707221422700941044676204306151457259857090069385235988198494415613655708363816 : Int) * 36799766642428867893307364225273547454264457843799080381690484897857821038083727383369745741154380621310142027985811336772001916713053237966181966544896 + (676792633693365077309059552597451110724910432865148465981383271622128568639597228498194693094151500551526119569695261375089588082917541526637 : Int) * 41543109560565469929101917359821185953443406851486924994278166450839576147367284220919696969943601997524306213787332094410046131945) * (1287991832485010376265757747884574160899256024532967813359166971425023736332930458417941100940403321745854970979503396787020067084956863328816368829071360 : Int) = (-366633409550411498106067461442868049863792495961646274622678113261941107845496152962717275164936140235544292052050278349290686497595546782191847544405273 : Int) * 41543109560565469929101917359821185953443406851486924994278166450839576147367284220919696969943601997524306213787332094410046131945 * 36799766642428867893307364225273547454264457843799080381690484897857821038083727383369745741154380621310142027985811336772001916713053237966181966544896 := rfl
  have hBridge97 : (((2 : Rat) * (q11EdgeS000G000082F02LogY * q11EdgeS000G000082F02LogH0)) + ((2 : Rat) * (((-q11EdgeS000G000082F02LogY) * q11EdgeS000G000082F02LogP6) / ((1 : Rat) - (q11EdgeS000G000082F02LogY ^ 2))))) = N3.frac (-366633409550411498106067461442868049863792495961646274622678113261941107845496152962717275164936140235544292052050278349290686497595546782191847544405273) (1287991832485010376265757747884574160899256024532967813359166971425023736332930458417941100940403321745854970979503396787020067084956863328816368829071360) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge27 hBridge55).trans (N3.add hInt93 hInt94 hInt95 hInt96)
  have hInt98 : (1287991832485010376265757747884574160899256024532967813359166971425023736332930458417941100940403321745854970979503396787020067084956863328816368829071360 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (827133668108 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt100 : (1287991832485010376265757747884574160899256024532967813359166971425023736332930458417941100940403321745854970979503396787020067084956863328816368829071360 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt101 : ((-366633409550411498106067461442868049863792495961646274622678113261941107845496152962717275164936140235544292052050278349290686497595546782191847544405273 : Int) * 827133668108 + (1 : Int) * 1287991832485010376265757747884574160899256024532967813359166971425023736332930458417941100940403321745854970979503396787020067084956863328816368829071360) * (1287991832485010376265757747884574160899256024532967813359166971425023736332930458417941100940403321745854970979503396787020067084956863328816368829071360 : Int) = (-366633409548854323150982891628069235256857281491147592344738110307857939449570040631411580658208690598935087116395233972680014419242828243568821427715353 : Int) * 1287991832485010376265757747884574160899256024532967813359166971425023736332930458417941100940403321745854970979503396787020067084956863328816368829071360 * 827133668108 := rfl
  have hBridge102 : ((((2 : Rat) * (q11EdgeS000G000082F02LogY * q11EdgeS000G000082F02LogH0)) + ((2 : Rat) * (((-q11EdgeS000G000082F02LogY) * q11EdgeS000G000082F02LogP6) / ((1 : Rat) - (q11EdgeS000G000082F02LogY ^ 2))))) + ((q11EdgeS000G000082F02LogUp - q11EdgeS000G000082F02LogDown) / q11EdgeS000G000082F02LogDown)) = N3.frac (-366633409548854323150982891628069235256857281491147592344738110307857939449570040631411580658208690598935087116395233972680014419242828243568821427715353) (1287991832485010376265757747884574160899256024532967813359166971425023736332930458417941100940403321745854970979503396787020067084956863328816368829071360) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge97 hBridge77).trans (N3.add hInt98 hInt99 hInt100 hInt101)
  have hInt103 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt105 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt106 : (5 : Int) * (693147180559945309418 : Int) * (100000000000000000000 : Int) = (346573590279972654709 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge107 : ((q11EdgeS000G000082F02LogK : Rat) * L2.hi) = N3.frac (346573590279972654709) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge59).trans (N3.mul hInt103 hInt104 hInt105 hInt106)
  have hInt108 : (1287991832485010376265757747884574160899256024532967813359166971425023736332930458417941100940403321745854970979503396787020067084956863328816368829071360 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt110 : (24566494607639510655703692395869715898499603739413601176436747959614252783449753921850988405998293337742900294866626678219224302004945055557563187200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt111 : ((-366633409548854323150982891628069235256857281491147592344738110307857939449570040631411580658208690598935087116395233972680014419242828243568821427715353 : Int) * 100000000000000000000 + (346573590279972654709 : Int) * 1287991832485010376265757747884574160899256024532967813359166971425023736332930458417941100940403321745854970979503396787020067084956863328816368829071360) * (24566494607639510655703692395869715898499603739413601176436747959614252783449753921850988405998293337742900294866626678219224302004945055557563187200000000000000000000 : Int) = (78148005043168206702978925148849489556720050304289776818736891987233907715190044468990136489181974882083772771152814881599374510706909475265693915939756748434293082123 : Int) * 1287991832485010376265757747884574160899256024532967813359166971425023736332930458417941100940403321745854970979503396787020067084956863328816368829071360 * 100000000000000000000 := rfl
  have hBridge112 : (((((2 : Rat) * (q11EdgeS000G000082F02LogY * q11EdgeS000G000082F02LogH0)) + ((2 : Rat) * (((-q11EdgeS000G000082F02LogY) * q11EdgeS000G000082F02LogP6) / ((1 : Rat) - (q11EdgeS000G000082F02LogY ^ 2))))) + ((q11EdgeS000G000082F02LogUp - q11EdgeS000G000082F02LogDown) / q11EdgeS000G000082F02LogDown)) + ((q11EdgeS000G000082F02LogK : Rat) * L2.hi)) = N3.frac (78148005043168206702978925148849489556720050304289776818736891987233907715190044468990136489181974882083772771152814881599374510706909475265693915939756748434293082123) (24566494607639510655703692395869715898499603739413601176436747959614252783449753921850988405998293337742900294866626678219224302004945055557563187200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge102 hBridge107).trans (N3.add hInt108 hInt109 hInt110 hInt111)
  have hInt113 : 0 < (24566494607639510655703692395869715898499603739413601176436747959614252783449753921850988405998293337742900294866626678219224302004945055557563187200000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt114 : (3497635360834 : Int) * 24566494607639510655703692395869715898499603739413601176436747959614252783449753921850988405998293337742900294866626678219224302004945055557563187200000000000000000000 ≤ (78148005042234890294438960770705072076821872566850329732726976145264516150319764260532139754882015118646701629357391576942037031506422210854485680027828679955821672437 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 17004751321993584457825556504093982468138763479256712763199692840556183240493463261254877585709374790618242043303284814249493407114550598653114752282830828784542810112 rfl
  have hInt115 : (78148005042234890294438960770705072076821872566850329732726976145264516150319764260532139754882015118646701629357391576942037031506422210854485680027828679955821672437 : Int) * 1099511627776 < ((3497635360834 : Int)+1) * 24566494607639510655703692395869715898499603739413601176436747959614252783449753921850988405998293337742900294866626678219224302004945055557563187200000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7561743285645926197878135891775733430360840260156888413237055119058069542956290660596110820288918547124658251563341863969730894890394456904448434917169171215457189887 rfl
  have hBridge116 : (rdn ((((2 : Rat) * (q11EdgeS000G000082F02LogY * q11EdgeS000G000082F02LogH0)) - ((2 : Rat) * (((-q11EdgeS000G000082F02LogY) * q11EdgeS000G000082F02LogP6) / ((1 : Rat) - (q11EdgeS000G000082F02LogY ^ 2))))) + ((q11EdgeS000G000082F02LogK : Rat) * L2.lo))) = N3.frac (3497635360834) 1099511627776 := root129_rdn_cert (3497635360834 : Int) hInt113 hBridge92 hInt114 hInt115
  have hInt117 : 0 < (24566494607639510655703692395869715898499603739413601176436747959614252783449753921850988405998293337742900294866626678219224302004945055557563187200000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt118 : ((3497635360877 : Int)-1) * 24566494607639510655703692395869715898499603739413601176436747959614252783449753921850988405998293337742900294866626678219224302004945055557563187200000000000000000000 < (78148005043168206702978925148849489556720050304289776818736891987233907715190044468990136489181974882083772771152814881599374510706909475265693915939756748434293082123 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 11404221384960597880894537607719077559366610196067907633391575595603256622492390797754295881779034262817214549659257986942367868031739951656911237270526104915775848447 rfl
  have hInt119 : (78148005043168206702978925148849489556720050304289776818736891987233907715190044468990136489181974882083772771152814881599374510706909475265693915939756748434293082123 : Int) * 1099511627776 ≤ (3497635360877 : Int) * 24566494607639510655703692395869715898499603739413601176436747959614252783449753921850988405998293337742900294866626678219224302004945055557563187200000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 13162273222678912774809154788150638339132993543345693543045172364010996160957363124096692524219259074925685745207368691276856433973205103900651949929473895084224151552 rfl
  have hBridge120 : (rup (((((2 : Rat) * (q11EdgeS000G000082F02LogY * q11EdgeS000G000082F02LogH0)) + ((2 : Rat) * (((-q11EdgeS000G000082F02LogY) * q11EdgeS000G000082F02LogP6) / ((1 : Rat) - (q11EdgeS000G000082F02LogY ^ 2))))) + ((q11EdgeS000G000082F02LogUp - q11EdgeS000G000082F02LogDown) / q11EdgeS000G000082F02LogDown)) + ((q11EdgeS000G000082F02LogK : Rat) * L2.hi))) = N3.frac (3497635360877) 1099511627776 := root129_rup_cert (3497635360877 : Int) hInt117 hBridge112 hInt118 hInt119
  have hBridge121 : q11EdgeS000G000082F02LogPositive.lo = N3.frac (1748817680417) (549755813888) := rfl
  have hBridge122 : q11EdgeS000G000082F02LogPositive.hi = N3.frac (3497635360877) (1099511627776) := rfl
  have hInt123 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt124 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt125 : (3497635360834 : Int) * 549755813888 = (1748817680417 : Int) * 1099511627776 := rfl
  have hBridge126 : (rdn ((((2 : Rat) * (q11EdgeS000G000082F02LogY * q11EdgeS000G000082F02LogH0)) - ((2 : Rat) * (((-q11EdgeS000G000082F02LogY) * q11EdgeS000G000082F02LogP6) / ((1 : Rat) - (q11EdgeS000G000082F02LogY ^ 2))))) + ((q11EdgeS000G000082F02LogK : Rat) * L2.lo))) = q11EdgeS000G000082F02LogPositive.lo := by simpa only [hBridge116, hBridge121] using N3.eq hInt123 hInt124 hInt125
  have hInt127 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt128 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt129 : (3497635360877 : Int) * 1099511627776 = (3497635360877 : Int) * 1099511627776 := rfl
  have hBridge130 : (rup (((((2 : Rat) * (q11EdgeS000G000082F02LogY * q11EdgeS000G000082F02LogH0)) + ((2 : Rat) * (((-q11EdgeS000G000082F02LogY) * q11EdgeS000G000082F02LogP6) / ((1 : Rat) - (q11EdgeS000G000082F02LogY ^ 2))))) + ((q11EdgeS000G000082F02LogUp - q11EdgeS000G000082F02LogDown) / q11EdgeS000G000082F02LogDown)) + ((q11EdgeS000G000082F02LogK : Rat) * L2.hi))) = q11EdgeS000G000082F02LogPositive.hi := by simpa only [hBridge120, hBridge122] using N3.eq hInt127 hInt128 hInt129
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge66, abs_of_neg hBridge16]
  exact ⟨hBridge126, hBridge130⟩
def q11EdgeS000G000082F02LogValue : QI := ⟨((1748817680417 : Rat) / 549755813888), ((3497635360877 : Rat) / 1099511627776)⟩
theorem q11EdgeS000G000082F02LogValue_exact : logI q11EdgeS000G000082F02LogArgument = q11EdgeS000G000082F02LogValue := by
  refine q11LogI082_exact q11EdgeS000G000082F02LogArgument q11EdgeS000G000082F02LogK q11EdgeS000G000082F02LogPositive q11EdgeS000G000082F02LogValue q11EdgeS000G000082F02LogK_exact q11EdgeS000G000082F02LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G000082F02LogArgument = N3.frac (962910604894495200807621564157554777872201) (40000011765474067164747918625830025000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (40000011765474067164747918625830025000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 40000011765474067164747918625830024999999 rfl
  have hInt7 : (0 : Int) * 40000011765474067164747918625830025000000 < (962910604894495200807621564157554777872201 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 962910604894495200807621564157554777872200 rfl
  have hBridge8 : (0 : Rat) < q11EdgeS000G000082F02LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS000G000082F02LogPositive.lo = N3.frac (1748817680417) (549755813888) := rfl
  have hBridge10 : q11EdgeS000G000082F02LogPositive.hi = N3.frac (3497635360877) (1099511627776) := rfl
  have hBridge11 : q11EdgeS000G000082F02LogValue.lo = N3.frac (1748817680417) (549755813888) := rfl
  have hBridge12 : q11EdgeS000G000082F02LogValue.hi = N3.frac (3497635360877) (1099511627776) := rfl
  have hInt13 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1748817680417 : Int) * 549755813888 = (1748817680417 : Int) * 549755813888 := rfl
  have hBridge16 : q11EdgeS000G000082F02LogPositive.lo = q11EdgeS000G000082F02LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (3497635360877 : Int) * 1099511627776 = (3497635360877 : Int) * 1099511627776 := rfl
  have hBridge20 : q11EdgeS000G000082F02LogPositive.hi = q11EdgeS000G000082F02LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS000G000082F02AtanMagnitude : Rat := ((981280069116272325149 : Rat) / 175640710000000000)
def q11EdgeS000G000082F02AtanReduced : Rat := ((175640710000000000 : Rat) / 981280069116272325149)
def q11EdgeS000G000082F02AtanRatio : Rat := ((175640710000000000 : Rat) / 981280069116272325149)
def q11EdgeS000G000082F02AtanDown : Rat := ((24600393 : Rat) / 137438953472)
def q11EdgeS000G000082F02AtanUp : Rat := ((196803145 : Rat) / 1099511627776)
def q11EdgeS000G000082F02AtanIndex : Nat := 0
theorem q11EdgeS000G000082F02AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS000G000082F02AtanArgument = q11EdgeS000G000082F02AtanMagnitude := by
  have hBridge1 : q11EdgeS000G000082F02AtanArgument = N3.frac (981280069116272325149) (175640710000000000) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (175640710000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 175640709999999999 rfl
  have hInt5 : (0 : Int) * 175640710000000000 ≤ (981280069116272325149 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 981280069116272325149 rfl
  have hBridge6 : (0 : Rat) ≤ q11EdgeS000G000082F02AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS000G000082F02AtanMagnitude = N3.frac (981280069116272325149) (175640710000000000) := rfl
  have hInt8 : (175640710000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (175640710000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (981280069116272325149 : Int) * 175640710000000000 = (981280069116272325149 : Int) * 175640710000000000 := rfl
  have hBridge11 : q11EdgeS000G000082F02AtanArgument = q11EdgeS000G000082F02AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS000G000082F02AtanReduced_exact : q11AtanPArg082 q11EdgeS000G000082F02AtanMagnitude = q11EdgeS000G000082F02AtanReduced := by
  have hBridge1 : q11EdgeS000G000082F02AtanMagnitude = N3.frac (981280069116272325149) (175640710000000000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (175640710000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 175640709999999999 rfl
  have hInt5 : (1 : Int) * 175640710000000000 < (981280069116272325149 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 981104428406272325148 rfl
  have hBridge6 : (1 : Rat) < q11EdgeS000G000082F02AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (175640710000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (981280069116272325149 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (981280069116272325149 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) * 175640710000000000 * (981280069116272325149 : Int) = (175640710000000000 : Int) * 1 * (981280069116272325149 : Int) := rfl
  have hBridge12 : ((1 : Rat) / q11EdgeS000G000082F02AtanMagnitude) = N3.frac (175640710000000000) (981280069116272325149) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS000G000082F02AtanReduced = N3.frac (175640710000000000) (981280069116272325149) := rfl
  have hInt14 : (981280069116272325149 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (981280069116272325149 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (175640710000000000 : Int) * 981280069116272325149 = (175640710000000000 : Int) * 981280069116272325149 := rfl
  have hBridge17 : ((1 : Rat) / q11EdgeS000G000082F02AtanMagnitude) = q11EdgeS000G000082F02AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS000G000082F02AtanIndex_exact : atIdx q11EdgeS000G000082F02AtanReduced = q11EdgeS000G000082F02AtanIndex := by
  have hBridge1 : q11EdgeS000G000082F02AtanReduced = N3.frac (175640710000000000) (981280069116272325149) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (981280069116272325149 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 981280069116272325148 rfl
  have hInt11 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt12 : (175640710000000000 : Int) * 8 < (1 : Int) * 981280069116272325149 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 979874943436272325148 rfl
  have hBridge13 : q11EdgeS000G000082F02AtanReduced < ((1 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge9] using N3.lt hInt10 hInt11 hInt12
  simp only [atIdx, if_pos hBridge13, q11EdgeS000G000082F02AtanIndex]
theorem q11EdgeS000G000082F02AtanRatio_exact : (q11EdgeS000G000082F02AtanReduced - (q11EdgeS000G000082F02AtanIndex : Rat) / 4) / (1 + q11EdgeS000G000082F02AtanReduced * ((q11EdgeS000G000082F02AtanIndex : Rat) / 4)) = q11EdgeS000G000082F02AtanRatio := by
  have hBridge1 : q11EdgeS000G000082F02AtanReduced = N3.frac (175640710000000000) (981280069116272325149) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge3 : (q11EdgeS000G000082F02AtanIndex : Rat) = (0 : Rat) := by simp only [q11EdgeS000G000082F02AtanIndex, Nat.cast_zero]
  have hBridge4 : (q11EdgeS000G000082F02AtanIndex : Rat) = N3.frac (0) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (0 : Int) * 1 * (1 : Int) = (0 : Int) * 1 * (4 : Int) := rfl
  have hBridge11 : ((q11EdgeS000G000082F02AtanIndex : Rat) / (4 : Rat)) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (981280069116272325149 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (981280069116272325149 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : ((175640710000000000 : Int) * 1 - (0 : Int) * 981280069116272325149) * (981280069116272325149 : Int) = (175640710000000000 : Int) * 981280069116272325149 * 1 := rfl
  have hBridge16 : (q11EdgeS000G000082F02AtanReduced - ((q11EdgeS000G000082F02AtanIndex : Rat) / (4 : Rat))) = N3.frac (175640710000000000) (981280069116272325149) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (981280069116272325149 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (175640710000000000 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 981280069116272325149 * 1 := rfl
  have hBridge22 : (q11EdgeS000G000082F02AtanReduced * ((q11EdgeS000G000082F02AtanIndex : Rat) / (4 : Rat))) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : ((1 : Int) * 1 + (0 : Int) * 1) * (1 : Int) = (1 : Int) * 1 * 1 := rfl
  have hBridge27 : ((1 : Rat) + (q11EdgeS000G000082F02AtanReduced * ((q11EdgeS000G000082F02AtanIndex : Rat) / (4 : Rat)))) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (981280069116272325149 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (981280069116272325149 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (175640710000000000 : Int) * 1 * (981280069116272325149 : Int) = (175640710000000000 : Int) * 981280069116272325149 * (1 : Int) := rfl
  have hBridge33 : ((q11EdgeS000G000082F02AtanReduced - ((q11EdgeS000G000082F02AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS000G000082F02AtanReduced * ((q11EdgeS000G000082F02AtanIndex : Rat) / (4 : Rat))))) = N3.frac (175640710000000000) (981280069116272325149) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS000G000082F02AtanRatio = N3.frac (175640710000000000) (981280069116272325149) := rfl
  have hInt35 : (981280069116272325149 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (981280069116272325149 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (175640710000000000 : Int) * 981280069116272325149 = (175640710000000000 : Int) * 981280069116272325149 := rfl
  have hBridge38 : ((q11EdgeS000G000082F02AtanReduced - ((q11EdgeS000G000082F02AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS000G000082F02AtanReduced * ((q11EdgeS000G000082F02AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS000G000082F02AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS000G000082F02AtanDown_exact : rdn q11EdgeS000G000082F02AtanRatio = q11EdgeS000G000082F02AtanDown := by
  have hBridge1 : q11EdgeS000G000082F02AtanRatio = N3.frac (175640710000000000) (981280069116272325149) := rfl
  have hInt2 : 0 < (981280069116272325149 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : (196803144 : Int) * 981280069116272325149 ≤ (175640710000000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 209212665810486531544 rfl
  have hInt4 : (175640710000000000 : Int) * 1099511627776 < ((196803144 : Int)+1) * 981280069116272325149 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 772067403305785793604 rfl
  have hBridge5 : (rdn q11EdgeS000G000082F02AtanRatio) = N3.frac (196803144) 1099511627776 := root129_rdn_cert (196803144 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS000G000082F02AtanDown = N3.frac (24600393) (137438953472) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (196803144 : Int) * 137438953472 = (24600393 : Int) * 1099511627776 := rfl
  have hBridge10 : (rdn q11EdgeS000G000082F02AtanRatio) = q11EdgeS000G000082F02AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS000G000082F02AtanUp_exact : rup q11EdgeS000G000082F02AtanRatio = q11EdgeS000G000082F02AtanUp := by
  have hBridge1 : q11EdgeS000G000082F02AtanRatio = N3.frac (175640710000000000) (981280069116272325149) := rfl
  have hInt2 : 0 < (981280069116272325149 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : ((196803145 : Int)-1) * 981280069116272325149 < (175640710000000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 209212665810486531543 rfl
  have hInt4 : (175640710000000000 : Int) * 1099511627776 ≤ (196803145 : Int) * 981280069116272325149 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 772067403305785793605 rfl
  have hBridge5 : (rup q11EdgeS000G000082F02AtanRatio) = N3.frac (196803145) 1099511627776 := root129_rup_cert (196803145 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS000G000082F02AtanUp = N3.frac (196803145) (1099511627776) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (196803145 : Int) * 1099511627776 = (196803145 : Int) * 1099511627776 := rfl
  have hBridge10 : (rup q11EdgeS000G000082F02AtanRatio) = q11EdgeS000G000082F02AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS000G000082F02AtanH0 : Rat := ((925889417944896817659689381362915961641860035970454259851069826626033850380420118007482481408866125343027942155693 : Rat) / (385 * 2 ^ 370))
def q11EdgeS000G000082F02AtanH1 : Rat := ((49016177238322541938863020431553434082094737270114197239190407442006137965726886317158122409 : Rat) / (1155 * 2 ^ 296))
def q11EdgeS000G000082F02AtanH2 : Rat := ((518978961466213965842112044892918366905913537629493486955390100379533 : Rat) / (385 * 2 ^ 222))
def q11EdgeS000G000082F02AtanH3 : Rat := ((3924931057138435316829525446974493361635395175 : Rat) / (77 * 2 ^ 148))
def q11EdgeS000G000082F02AtanH4 : Rat := ((207784119799650367612583 : Rat) / (99 * 2 ^ 74))
def q11EdgeS000G000082F02AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS000G000082F02AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS000G000082F02AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS000G000082F02AtanP1 : Rat := ((605179335754449 : Rat) / (1 * 2 ^ 74))
def q11EdgeS000G000082F02AtanP2 : Rat := ((366242028424196113792023293601 : Rat) / (1 * 2 ^ 148))
def q11EdgeS000G000082F02AtanP3 : Rat := ((221642107487117034156847318980241117168980849 : Rat) / (1 * 2 ^ 222))
def q11EdgeS000G000082F02AtanP4 : Rat := ((134133223384269674149761105499594500385304843432575847547201 : Rat) / (1 * 2 ^ 296))
def q11EdgeS000G000082F02AtanP5 : Rat := ((81174655030295447111657987627722558795899600141998222578539897897473247249 : Rat) / (1 * 2 ^ 370))
def q11EdgeS000G000082F02AtanP6 : Rat := ((49125223811330740849512221477926622804348577501708047338793177706717605379291193328760801 : Rat) / (1 * 2 ^ 444))
theorem q11EdgeS000G000082F02AtanH6_exact : hsum (-q11EdgeS000G000082F02AtanDown ^ 2) 6 0 = q11EdgeS000G000082F02AtanH6 := by
  have hBridge1 : q11EdgeS000G000082F02AtanDown = N3.frac (24600393) (137438953472) := rfl
  have hInt2 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (24600393 : Int) * (24600393 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (605179335754449 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge6 : (q11EdgeS000G000082F02AtanDown * q11EdgeS000G000082F02AtanDown) = N3.frac (605179335754449) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G000082F02AtanDown ^ 2) = (q11EdgeS000G000082F02AtanDown * q11EdgeS000G000082F02AtanDown) := pow_two q11EdgeS000G000082F02AtanDown
  have hBridge8 : (q11EdgeS000G000082F02AtanDown ^ 2) = N3.frac (605179335754449) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G000082F02AtanDown ^ 2)) = N3.frac (-605179335754449) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (605179335754449) (((1 * 2 ^ 74 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G000082F02AtanH6 = N3.frac (0) (1) := rfl
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge15 : (0 : Rat) = q11EdgeS000G000082F02AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS000G000082F02AtanH5_exact : hsum (-q11EdgeS000G000082F02AtanDown ^ 2) 5 1 = q11EdgeS000G000082F02AtanH5 := by
  have hBridge1 : q11EdgeS000G000082F02AtanDown = N3.frac (24600393) (137438953472) := rfl
  have hInt2 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (24600393 : Int) * (24600393 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (605179335754449 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge6 : (q11EdgeS000G000082F02AtanDown * q11EdgeS000G000082F02AtanDown) = N3.frac (605179335754449) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G000082F02AtanDown ^ 2) = (q11EdgeS000G000082F02AtanDown * q11EdgeS000G000082F02AtanDown) := pow_two q11EdgeS000G000082F02AtanDown
  have hBridge8 : (q11EdgeS000G000082F02AtanDown ^ 2) = N3.frac (605179335754449) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G000082F02AtanDown ^ 2)) = N3.frac (-605179335754449) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (605179335754449) (((1 * 2 ^ 74 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G000082F02AtanH5 = N3.frac (1) (11) := rfl
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G000082F02AtanH6 = N3.frac (0) (1) := rfl
  have hInt20 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (-605179335754449 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 74 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS000G000082F02AtanDown ^ 2)) * q11EdgeS000G000082F02AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS000G000082F02AtanDown ^ 2)) * q11EdgeS000G000082F02AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS000G000082F02AtanDown ^ 2)) * q11EdgeS000G000082F02AtanH6)) = q11EdgeS000G000082F02AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G000082F02AtanDown ^ 2) 5 0 q11EdgeS000G000082F02AtanH6 q11EdgeS000G000082F02AtanH5 q11EdgeS000G000082F02AtanH6_exact hBridge33
private theorem root158SharedFracBridge_f2ec34a05019c501 : q11EdgeS000G000082F02AtanH4 = N3.frac (207784119799650367612583) (((99 * 2 ^ 74 : Nat) : Int)) := by simp only [q11EdgeS000G000082F02AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G000082F02AtanH4_exact : hsum (-q11EdgeS000G000082F02AtanDown ^ 2) 4 2 = q11EdgeS000G000082F02AtanH4 := by
  have hBridge1 : q11EdgeS000G000082F02AtanDown = N3.frac (24600393) (137438953472) := rfl
  have hInt2 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (24600393 : Int) * (24600393 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (605179335754449 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge6 : (q11EdgeS000G000082F02AtanDown * q11EdgeS000G000082F02AtanDown) = N3.frac (605179335754449) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G000082F02AtanDown ^ 2) = (q11EdgeS000G000082F02AtanDown * q11EdgeS000G000082F02AtanDown) := pow_two q11EdgeS000G000082F02AtanDown
  have hBridge8 : (q11EdgeS000G000082F02AtanDown ^ 2) = N3.frac (605179335754449) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G000082F02AtanDown ^ 2)) = N3.frac (-605179335754449) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (605179335754449) (((1 * 2 ^ 74 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G000082F02AtanH4 = N3.frac (207784119799650367612583) (((99 * 2 ^ 74 : Nat) : Int)) := root158SharedFracBridge_f2ec34a05019c501
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G000082F02AtanH5 = N3.frac (1) (11) := rfl
  have hInt20 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (((11 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-605179335754449 : Int) * (1 : Int) * (((11 * 2 ^ 74 : Nat) : Int) : Int) = (-605179335754449 : Int) * ((1 * 2 ^ 74 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS000G000082F02AtanDown ^ 2)) * q11EdgeS000G000082F02AtanH5) = N3.frac (-605179335754449) (((11 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 74 : Nat) : Int) + (-605179335754449 : Int) * 9) * (((99 * 2 ^ 74 : Nat) : Int) : Int) = (207784119799650367612583 : Int) * 9 * ((11 * 2 ^ 74 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS000G000082F02AtanDown ^ 2)) * q11EdgeS000G000082F02AtanH5)) = N3.frac (207784119799650367612583) (((99 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (207784119799650367612583 : Int) * ((99 * 2 ^ 74 : Nat) : Int) = (207784119799650367612583 : Int) * ((99 * 2 ^ 74 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS000G000082F02AtanDown ^ 2)) * q11EdgeS000G000082F02AtanH5)) = q11EdgeS000G000082F02AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G000082F02AtanDown ^ 2) 4 1 q11EdgeS000G000082F02AtanH5 q11EdgeS000G000082F02AtanH4 q11EdgeS000G000082F02AtanH5_exact hBridge33
private theorem root158SharedFracBridge_d714f86040d2b805 : q11EdgeS000G000082F02AtanH3 = N3.frac (3924931057138435316829525446974493361635395175) (((77 * 2 ^ 148 : Nat) : Int)) := by simp only [q11EdgeS000G000082F02AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G000082F02AtanH3_exact : hsum (-q11EdgeS000G000082F02AtanDown ^ 2) 3 3 = q11EdgeS000G000082F02AtanH3 := by
  have hBridge1 : q11EdgeS000G000082F02AtanDown = N3.frac (24600393) (137438953472) := rfl
  have hInt2 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (24600393 : Int) * (24600393 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (605179335754449 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge6 : (q11EdgeS000G000082F02AtanDown * q11EdgeS000G000082F02AtanDown) = N3.frac (605179335754449) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G000082F02AtanDown ^ 2) = (q11EdgeS000G000082F02AtanDown * q11EdgeS000G000082F02AtanDown) := pow_two q11EdgeS000G000082F02AtanDown
  have hBridge8 : (q11EdgeS000G000082F02AtanDown ^ 2) = N3.frac (605179335754449) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G000082F02AtanDown ^ 2)) = N3.frac (-605179335754449) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (605179335754449) (((1 * 2 ^ 74 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G000082F02AtanH3 = N3.frac (3924931057138435316829525446974493361635395175) (((77 * 2 ^ 148 : Nat) : Int)) := root158SharedFracBridge_d714f86040d2b805
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G000082F02AtanH4 = N3.frac (207784119799650367612583) (((99 * 2 ^ 74 : Nat) : Int)) := root158SharedFracBridge_f2ec34a05019c501
  have hInt20 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((11 * 2 ^ 148 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 148 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-605179335754449 : Int) * (207784119799650367612583 : Int) * (((11 * 2 ^ 148 : Nat) : Int) : Int) = (-13971850622297251567001659751916736863 : Int) * ((1 * 2 ^ 74 : Nat) : Int) * ((99 * 2 ^ 74 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS000G000082F02AtanDown ^ 2)) * q11EdgeS000G000082F02AtanH4) = N3.frac (-13971850622297251567001659751916736863) (((11 * 2 ^ 148 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 148 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 148 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((77 * 2 ^ 148 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 148 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 148 : Nat) : Int) + (-13971850622297251567001659751916736863 : Int) * 7) * (((77 * 2 ^ 148 : Nat) : Int) : Int) = (3924931057138435316829525446974493361635395175 : Int) * 7 * ((11 * 2 ^ 148 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS000G000082F02AtanDown ^ 2)) * q11EdgeS000G000082F02AtanH4)) = N3.frac (3924931057138435316829525446974493361635395175) (((77 * 2 ^ 148 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((77 * 2 ^ 148 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 148 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt31 : (((77 * 2 ^ 148 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 148 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt32 : (3924931057138435316829525446974493361635395175 : Int) * ((77 * 2 ^ 148 : Nat) : Int) = (3924931057138435316829525446974493361635395175 : Int) * ((77 * 2 ^ 148 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS000G000082F02AtanDown ^ 2)) * q11EdgeS000G000082F02AtanH4)) = q11EdgeS000G000082F02AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G000082F02AtanDown ^ 2) 3 2 q11EdgeS000G000082F02AtanH4 q11EdgeS000G000082F02AtanH3 q11EdgeS000G000082F02AtanH4_exact hBridge33
private theorem root158SharedFracBridge_4f0775e2fb1e7458 : q11EdgeS000G000082F02AtanH2 = N3.frac (518978961466213965842112044892918366905913537629493486955390100379533) (((385 * 2 ^ 222 : Nat) : Int)) := by simp only [q11EdgeS000G000082F02AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G000082F02AtanH2_exact : hsum (-q11EdgeS000G000082F02AtanDown ^ 2) 2 4 = q11EdgeS000G000082F02AtanH2 := by
  have hBridge1 : q11EdgeS000G000082F02AtanDown = N3.frac (24600393) (137438953472) := rfl
  have hInt2 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (24600393 : Int) * (24600393 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (605179335754449 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge6 : (q11EdgeS000G000082F02AtanDown * q11EdgeS000G000082F02AtanDown) = N3.frac (605179335754449) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G000082F02AtanDown ^ 2) = (q11EdgeS000G000082F02AtanDown * q11EdgeS000G000082F02AtanDown) := pow_two q11EdgeS000G000082F02AtanDown
  have hBridge8 : (q11EdgeS000G000082F02AtanDown ^ 2) = N3.frac (605179335754449) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G000082F02AtanDown ^ 2)) = N3.frac (-605179335754449) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (605179335754449) (((1 * 2 ^ 74 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G000082F02AtanH2 = N3.frac (518978961466213965842112044892918366905913537629493486955390100379533) (((385 * 2 ^ 222 : Nat) : Int)) := root158SharedFracBridge_4f0775e2fb1e7458
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G000082F02AtanH3 = N3.frac (3924931057138435316829525446974493361635395175) (((77 * 2 ^ 148 : Nat) : Int)) := root158SharedFracBridge_d714f86040d2b805
  have hInt20 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((77 * 2 ^ 148 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 148 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt22 : (((77 * 2 ^ 222 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 222 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt23 : (-605179335754449 : Int) * (3924931057138435316829525446974493361635395175 : Int) * (((77 * 2 ^ 222 : Nat) : Int) : Int) = (-2375287170041045599106441904712320298500882506661170879383575 : Int) * ((1 * 2 ^ 74 : Nat) : Int) * ((77 * 2 ^ 148 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS000G000082F02AtanDown ^ 2)) * q11EdgeS000G000082F02AtanH3) = N3.frac (-2375287170041045599106441904712320298500882506661170879383575) (((77 * 2 ^ 222 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((77 * 2 ^ 222 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 222 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt27 : (((385 * 2 ^ 222 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 222 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt28 : ((1 : Int) * ((77 * 2 ^ 222 : Nat) : Int) + (-2375287170041045599106441904712320298500882506661170879383575 : Int) * 5) * (((385 * 2 ^ 222 : Nat) : Int) : Int) = (518978961466213965842112044892918366905913537629493486955390100379533 : Int) * 5 * ((77 * 2 ^ 222 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS000G000082F02AtanDown ^ 2)) * q11EdgeS000G000082F02AtanH3)) = N3.frac (518978961466213965842112044892918366905913537629493486955390100379533) (((385 * 2 ^ 222 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((385 * 2 ^ 222 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 222 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt31 : (((385 * 2 ^ 222 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 222 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt32 : (518978961466213965842112044892918366905913537629493486955390100379533 : Int) * ((385 * 2 ^ 222 : Nat) : Int) = (518978961466213965842112044892918366905913537629493486955390100379533 : Int) * ((385 * 2 ^ 222 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS000G000082F02AtanDown ^ 2)) * q11EdgeS000G000082F02AtanH3)) = q11EdgeS000G000082F02AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G000082F02AtanDown ^ 2) 2 3 q11EdgeS000G000082F02AtanH3 q11EdgeS000G000082F02AtanH2 q11EdgeS000G000082F02AtanH3_exact hBridge33
private theorem root158SharedFracBridge_b3ee90cca2e094e8 : q11EdgeS000G000082F02AtanH1 = N3.frac (49016177238322541938863020431553434082094737270114197239190407442006137965726886317158122409) (((1155 * 2 ^ 296 : Nat) : Int)) := by simp only [q11EdgeS000G000082F02AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G000082F02AtanH1_exact : hsum (-q11EdgeS000G000082F02AtanDown ^ 2) 1 5 = q11EdgeS000G000082F02AtanH1 := by
  have hBridge1 : q11EdgeS000G000082F02AtanDown = N3.frac (24600393) (137438953472) := rfl
  have hInt2 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (24600393 : Int) * (24600393 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (605179335754449 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge6 : (q11EdgeS000G000082F02AtanDown * q11EdgeS000G000082F02AtanDown) = N3.frac (605179335754449) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G000082F02AtanDown ^ 2) = (q11EdgeS000G000082F02AtanDown * q11EdgeS000G000082F02AtanDown) := pow_two q11EdgeS000G000082F02AtanDown
  have hBridge8 : (q11EdgeS000G000082F02AtanDown ^ 2) = N3.frac (605179335754449) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G000082F02AtanDown ^ 2)) = N3.frac (-605179335754449) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (605179335754449) (((1 * 2 ^ 74 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G000082F02AtanH1 = N3.frac (49016177238322541938863020431553434082094737270114197239190407442006137965726886317158122409) (((1155 * 2 ^ 296 : Nat) : Int)) := root158SharedFracBridge_b3ee90cca2e094e8
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G000082F02AtanH2 = N3.frac (518978961466213965842112044892918366905913537629493486955390100379533) (((385 * 2 ^ 222 : Nat) : Int)) := root158SharedFracBridge_4f0775e2fb1e7458
  have hInt20 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((385 * 2 ^ 222 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 222 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt22 : (((385 * 2 ^ 296 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 296 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt23 : (-605179335754449 : Int) * (518978961466213965842112044892918366905913537629493486955390100379533 : Int) * (((385 * 2 ^ 296 : Nat) : Int) : Int) = (-314075343170657151315265742639402073650824131263913907373527887353276134391793292317 : Int) * ((1 * 2 ^ 74 : Nat) : Int) * ((385 * 2 ^ 222 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS000G000082F02AtanDown ^ 2)) * q11EdgeS000G000082F02AtanH2) = N3.frac (-314075343170657151315265742639402073650824131263913907373527887353276134391793292317) (((385 * 2 ^ 296 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((385 * 2 ^ 296 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 296 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt27 : (((1155 * 2 ^ 296 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 296 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt28 : ((1 : Int) * ((385 * 2 ^ 296 : Nat) : Int) + (-314075343170657151315265742639402073650824131263913907373527887353276134391793292317 : Int) * 3) * (((1155 * 2 ^ 296 : Nat) : Int) : Int) = (49016177238322541938863020431553434082094737270114197239190407442006137965726886317158122409 : Int) * 3 * ((385 * 2 ^ 296 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS000G000082F02AtanDown ^ 2)) * q11EdgeS000G000082F02AtanH2)) = N3.frac (49016177238322541938863020431553434082094737270114197239190407442006137965726886317158122409) (((1155 * 2 ^ 296 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((1155 * 2 ^ 296 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 296 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt31 : (((1155 * 2 ^ 296 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 296 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt32 : (49016177238322541938863020431553434082094737270114197239190407442006137965726886317158122409 : Int) * ((1155 * 2 ^ 296 : Nat) : Int) = (49016177238322541938863020431553434082094737270114197239190407442006137965726886317158122409 : Int) * ((1155 * 2 ^ 296 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS000G000082F02AtanDown ^ 2)) * q11EdgeS000G000082F02AtanH2)) = q11EdgeS000G000082F02AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G000082F02AtanDown ^ 2) 1 4 q11EdgeS000G000082F02AtanH2 q11EdgeS000G000082F02AtanH1 q11EdgeS000G000082F02AtanH2_exact hBridge33
private theorem root158SharedFracBridge_37a8ccdaef0cae6c : q11EdgeS000G000082F02AtanH0 = N3.frac (925889417944896817659689381362915961641860035970454259851069826626033850380420118007482481408866125343027942155693) (((385 * 2 ^ 370 : Nat) : Int)) := by simp only [q11EdgeS000G000082F02AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G000082F02AtanH0_exact : hsum (-q11EdgeS000G000082F02AtanDown ^ 2) 0 6 = q11EdgeS000G000082F02AtanH0 := by
  have hBridge1 : q11EdgeS000G000082F02AtanDown = N3.frac (24600393) (137438953472) := rfl
  have hInt2 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (24600393 : Int) * (24600393 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (605179335754449 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge6 : (q11EdgeS000G000082F02AtanDown * q11EdgeS000G000082F02AtanDown) = N3.frac (605179335754449) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G000082F02AtanDown ^ 2) = (q11EdgeS000G000082F02AtanDown * q11EdgeS000G000082F02AtanDown) := pow_two q11EdgeS000G000082F02AtanDown
  have hBridge8 : (q11EdgeS000G000082F02AtanDown ^ 2) = N3.frac (605179335754449) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G000082F02AtanDown ^ 2)) = N3.frac (-605179335754449) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (605179335754449) (((1 * 2 ^ 74 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G000082F02AtanH0 = N3.frac (925889417944896817659689381362915961641860035970454259851069826626033850380420118007482481408866125343027942155693) (((385 * 2 ^ 370 : Nat) : Int)) := root158SharedFracBridge_37a8ccdaef0cae6c
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G000082F02AtanH1 = N3.frac (49016177238322541938863020431553434082094737270114197239190407442006137965726886317158122409) (((1155 * 2 ^ 296 : Nat) : Int)) := root158SharedFracBridge_b3ee90cca2e094e8
  have hInt20 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((1155 * 2 ^ 296 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 296 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt22 : (((385 * 2 ^ 370 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 370 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt23 : (-605179335754449 : Int) * (49016177238322541938863020431553434082094737270114197239190407442006137965726886317158122409 : Int) * (((385 * 2 ^ 370 : Nat) : Int) : Int) = (-9887859194103459449115312268030729052111161765976572565990824235680763114743646211714345088140282102782547 : Int) * ((1 * 2 ^ 74 : Nat) : Int) * ((1155 * 2 ^ 296 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS000G000082F02AtanDown ^ 2)) * q11EdgeS000G000082F02AtanH1) = N3.frac (-9887859194103459449115312268030729052111161765976572565990824235680763114743646211714345088140282102782547) (((385 * 2 ^ 370 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((385 * 2 ^ 370 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 370 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt27 : (((385 * 2 ^ 370 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 370 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt28 : ((1 : Int) * ((385 * 2 ^ 370 : Nat) : Int) + (-9887859194103459449115312268030729052111161765976572565990824235680763114743646211714345088140282102782547 : Int) * 1) * (((385 * 2 ^ 370 : Nat) : Int) : Int) = (925889417944896817659689381362915961641860035970454259851069826626033850380420118007482481408866125343027942155693 : Int) * 1 * ((385 * 2 ^ 370 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS000G000082F02AtanDown ^ 2)) * q11EdgeS000G000082F02AtanH1)) = N3.frac (925889417944896817659689381362915961641860035970454259851069826626033850380420118007482481408866125343027942155693) (((385 * 2 ^ 370 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((385 * 2 ^ 370 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 370 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt31 : (((385 * 2 ^ 370 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 370 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt32 : (925889417944896817659689381362915961641860035970454259851069826626033850380420118007482481408866125343027942155693 : Int) * ((385 * 2 ^ 370 : Nat) : Int) = (925889417944896817659689381362915961641860035970454259851069826626033850380420118007482481408866125343027942155693 : Int) * ((385 * 2 ^ 370 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS000G000082F02AtanDown ^ 2)) * q11EdgeS000G000082F02AtanH1)) = q11EdgeS000G000082F02AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G000082F02AtanDown ^ 2) 0 5 q11EdgeS000G000082F02AtanH1 q11EdgeS000G000082F02AtanH0 q11EdgeS000G000082F02AtanH1_exact hBridge33
theorem q11EdgeS000G000082F02AtanP0_exact : (q11EdgeS000G000082F02AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS000G000082F02AtanP0 := by
  have hBridge1 : q11EdgeS000G000082F02AtanP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS000G000082F02AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_93593321ee28fc0f : q11EdgeS000G000082F02AtanP1 = N3.frac (605179335754449) (((1 * 2 ^ 74 : Nat) : Int)) := by simp only [q11EdgeS000G000082F02AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G000082F02AtanP1_exact : (q11EdgeS000G000082F02AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS000G000082F02AtanP1 := by
  have hBridge1 : q11EdgeS000G000082F02AtanP1 = N3.frac (605179335754449) (((1 * 2 ^ 74 : Nat) : Int)) := root158SharedFracBridge_93593321ee28fc0f
  have hBridge2 : q11EdgeS000G000082F02AtanP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS000G000082F02AtanDown = N3.frac (24600393) (137438953472) := rfl
  have hInt4 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (24600393 : Int) * (24600393 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (605179335754449 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge8 : (q11EdgeS000G000082F02AtanDown * q11EdgeS000G000082F02AtanDown) = N3.frac (605179335754449) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G000082F02AtanDown ^ 2) = (q11EdgeS000G000082F02AtanDown * q11EdgeS000G000082F02AtanDown) := pow_two q11EdgeS000G000082F02AtanDown
  have hBridge10 : (q11EdgeS000G000082F02AtanDown ^ 2) = N3.frac (605179335754449) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (605179335754449 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (605179335754449 : Int) * 1 * ((1 * 2 ^ 74 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G000082F02AtanP0 * (q11EdgeS000G000082F02AtanDown ^ 2)) = N3.frac (605179335754449) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (605179335754449 : Int) * ((1 * 2 ^ 74 : Nat) : Int) = (605179335754449 : Int) * ((1 * 2 ^ 74 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G000082F02AtanP0 * (q11EdgeS000G000082F02AtanDown ^ 2)) = q11EdgeS000G000082F02AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G000082F02AtanDown ^ 2) 0 q11EdgeS000G000082F02AtanP0 q11EdgeS000G000082F02AtanP1 q11EdgeS000G000082F02AtanP0_exact hBridge19
private theorem root158SharedFracBridge_7a5f3f8183bff25b : q11EdgeS000G000082F02AtanP2 = N3.frac (366242028424196113792023293601) (((1 * 2 ^ 148 : Nat) : Int)) := by simp only [q11EdgeS000G000082F02AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G000082F02AtanP2_exact : (q11EdgeS000G000082F02AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS000G000082F02AtanP2 := by
  have hBridge1 : q11EdgeS000G000082F02AtanP2 = N3.frac (366242028424196113792023293601) (((1 * 2 ^ 148 : Nat) : Int)) := root158SharedFracBridge_7a5f3f8183bff25b
  have hBridge2 : q11EdgeS000G000082F02AtanP1 = N3.frac (605179335754449) (((1 * 2 ^ 74 : Nat) : Int)) := root158SharedFracBridge_93593321ee28fc0f
  have hBridge3 : q11EdgeS000G000082F02AtanDown = N3.frac (24600393) (137438953472) := rfl
  have hInt4 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (24600393 : Int) * (24600393 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (605179335754449 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge8 : (q11EdgeS000G000082F02AtanDown * q11EdgeS000G000082F02AtanDown) = N3.frac (605179335754449) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G000082F02AtanDown ^ 2) = (q11EdgeS000G000082F02AtanDown * q11EdgeS000G000082F02AtanDown) := pow_two q11EdgeS000G000082F02AtanDown
  have hBridge10 : (q11EdgeS000G000082F02AtanDown ^ 2) = N3.frac (605179335754449) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 148 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 148 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (605179335754449 : Int) * (605179335754449 : Int) * (((1 * 2 ^ 148 : Nat) : Int) : Int) = (366242028424196113792023293601 : Int) * ((1 * 2 ^ 74 : Nat) : Int) * ((1 * 2 ^ 74 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G000082F02AtanP1 * (q11EdgeS000G000082F02AtanDown ^ 2)) = N3.frac (366242028424196113792023293601) (((1 * 2 ^ 148 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 148 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 148 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 148 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 148 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (366242028424196113792023293601 : Int) * ((1 * 2 ^ 148 : Nat) : Int) = (366242028424196113792023293601 : Int) * ((1 * 2 ^ 148 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G000082F02AtanP1 * (q11EdgeS000G000082F02AtanDown ^ 2)) = q11EdgeS000G000082F02AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G000082F02AtanDown ^ 2) 1 q11EdgeS000G000082F02AtanP1 q11EdgeS000G000082F02AtanP2 q11EdgeS000G000082F02AtanP1_exact hBridge19
private theorem root158SharedFracBridge_2b6e202b755a3b38 : q11EdgeS000G000082F02AtanP3 = N3.frac (221642107487117034156847318980241117168980849) (((1 * 2 ^ 222 : Nat) : Int)) := by simp only [q11EdgeS000G000082F02AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G000082F02AtanP3_exact : (q11EdgeS000G000082F02AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS000G000082F02AtanP3 := by
  have hBridge1 : q11EdgeS000G000082F02AtanP3 = N3.frac (221642107487117034156847318980241117168980849) (((1 * 2 ^ 222 : Nat) : Int)) := root158SharedFracBridge_2b6e202b755a3b38
  have hBridge2 : q11EdgeS000G000082F02AtanP2 = N3.frac (366242028424196113792023293601) (((1 * 2 ^ 148 : Nat) : Int)) := root158SharedFracBridge_7a5f3f8183bff25b
  have hBridge3 : q11EdgeS000G000082F02AtanDown = N3.frac (24600393) (137438953472) := rfl
  have hInt4 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (24600393 : Int) * (24600393 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (605179335754449 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge8 : (q11EdgeS000G000082F02AtanDown * q11EdgeS000G000082F02AtanDown) = N3.frac (605179335754449) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G000082F02AtanDown ^ 2) = (q11EdgeS000G000082F02AtanDown * q11EdgeS000G000082F02AtanDown) := pow_two q11EdgeS000G000082F02AtanDown
  have hBridge10 : (q11EdgeS000G000082F02AtanDown ^ 2) = N3.frac (605179335754449) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 148 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 148 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 222 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 222 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (366242028424196113792023293601 : Int) * (605179335754449 : Int) * (((1 * 2 ^ 222 : Nat) : Int) : Int) = (221642107487117034156847318980241117168980849 : Int) * ((1 * 2 ^ 148 : Nat) : Int) * ((1 * 2 ^ 74 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G000082F02AtanP2 * (q11EdgeS000G000082F02AtanDown ^ 2)) = N3.frac (221642107487117034156847318980241117168980849) (((1 * 2 ^ 222 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 222 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 222 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 222 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 222 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (221642107487117034156847318980241117168980849 : Int) * ((1 * 2 ^ 222 : Nat) : Int) = (221642107487117034156847318980241117168980849 : Int) * ((1 * 2 ^ 222 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G000082F02AtanP2 * (q11EdgeS000G000082F02AtanDown ^ 2)) = q11EdgeS000G000082F02AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G000082F02AtanDown ^ 2) 2 q11EdgeS000G000082F02AtanP2 q11EdgeS000G000082F02AtanP3 q11EdgeS000G000082F02AtanP2_exact hBridge19
private theorem root158SharedFracBridge_f27171b04c53a3f2 : q11EdgeS000G000082F02AtanP4 = N3.frac (134133223384269674149761105499594500385304843432575847547201) (((1 * 2 ^ 296 : Nat) : Int)) := by simp only [q11EdgeS000G000082F02AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G000082F02AtanP4_exact : (q11EdgeS000G000082F02AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS000G000082F02AtanP4 := by
  have hBridge1 : q11EdgeS000G000082F02AtanP4 = N3.frac (134133223384269674149761105499594500385304843432575847547201) (((1 * 2 ^ 296 : Nat) : Int)) := root158SharedFracBridge_f27171b04c53a3f2
  have hBridge2 : q11EdgeS000G000082F02AtanP3 = N3.frac (221642107487117034156847318980241117168980849) (((1 * 2 ^ 222 : Nat) : Int)) := root158SharedFracBridge_2b6e202b755a3b38
  have hBridge3 : q11EdgeS000G000082F02AtanDown = N3.frac (24600393) (137438953472) := rfl
  have hInt4 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (24600393 : Int) * (24600393 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (605179335754449 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge8 : (q11EdgeS000G000082F02AtanDown * q11EdgeS000G000082F02AtanDown) = N3.frac (605179335754449) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G000082F02AtanDown ^ 2) = (q11EdgeS000G000082F02AtanDown * q11EdgeS000G000082F02AtanDown) := pow_two q11EdgeS000G000082F02AtanDown
  have hBridge10 : (q11EdgeS000G000082F02AtanDown ^ 2) = N3.frac (605179335754449) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 222 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 222 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 296 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 296 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (221642107487117034156847318980241117168980849 : Int) * (605179335754449 : Int) * (((1 * 2 ^ 296 : Nat) : Int) : Int) = (134133223384269674149761105499594500385304843432575847547201 : Int) * ((1 * 2 ^ 222 : Nat) : Int) * ((1 * 2 ^ 74 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G000082F02AtanP3 * (q11EdgeS000G000082F02AtanDown ^ 2)) = N3.frac (134133223384269674149761105499594500385304843432575847547201) (((1 * 2 ^ 296 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 296 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 296 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 296 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 296 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (134133223384269674149761105499594500385304843432575847547201 : Int) * ((1 * 2 ^ 296 : Nat) : Int) = (134133223384269674149761105499594500385304843432575847547201 : Int) * ((1 * 2 ^ 296 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G000082F02AtanP3 * (q11EdgeS000G000082F02AtanDown ^ 2)) = q11EdgeS000G000082F02AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G000082F02AtanDown ^ 2) 3 q11EdgeS000G000082F02AtanP3 q11EdgeS000G000082F02AtanP4 q11EdgeS000G000082F02AtanP3_exact hBridge19
private theorem root158SharedFracBridge_297bc8e7dfa70062 : q11EdgeS000G000082F02AtanP5 = N3.frac (81174655030295447111657987627722558795899600141998222578539897897473247249) (((1 * 2 ^ 370 : Nat) : Int)) := by simp only [q11EdgeS000G000082F02AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G000082F02AtanP5_exact : (q11EdgeS000G000082F02AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS000G000082F02AtanP5 := by
  have hBridge1 : q11EdgeS000G000082F02AtanP5 = N3.frac (81174655030295447111657987627722558795899600141998222578539897897473247249) (((1 * 2 ^ 370 : Nat) : Int)) := root158SharedFracBridge_297bc8e7dfa70062
  have hBridge2 : q11EdgeS000G000082F02AtanP4 = N3.frac (134133223384269674149761105499594500385304843432575847547201) (((1 * 2 ^ 296 : Nat) : Int)) := root158SharedFracBridge_f27171b04c53a3f2
  have hBridge3 : q11EdgeS000G000082F02AtanDown = N3.frac (24600393) (137438953472) := rfl
  have hInt4 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (24600393 : Int) * (24600393 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (605179335754449 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge8 : (q11EdgeS000G000082F02AtanDown * q11EdgeS000G000082F02AtanDown) = N3.frac (605179335754449) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G000082F02AtanDown ^ 2) = (q11EdgeS000G000082F02AtanDown * q11EdgeS000G000082F02AtanDown) := pow_two q11EdgeS000G000082F02AtanDown
  have hBridge10 : (q11EdgeS000G000082F02AtanDown ^ 2) = N3.frac (605179335754449) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 296 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 296 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 370 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 370 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (134133223384269674149761105499594500385304843432575847547201 : Int) * (605179335754449 : Int) * (((1 * 2 ^ 370 : Nat) : Int) : Int) = (81174655030295447111657987627722558795899600141998222578539897897473247249 : Int) * ((1 * 2 ^ 296 : Nat) : Int) * ((1 * 2 ^ 74 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G000082F02AtanP4 * (q11EdgeS000G000082F02AtanDown ^ 2)) = N3.frac (81174655030295447111657987627722558795899600141998222578539897897473247249) (((1 * 2 ^ 370 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 370 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 370 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 370 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 370 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (81174655030295447111657987627722558795899600141998222578539897897473247249 : Int) * ((1 * 2 ^ 370 : Nat) : Int) = (81174655030295447111657987627722558795899600141998222578539897897473247249 : Int) * ((1 * 2 ^ 370 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G000082F02AtanP4 * (q11EdgeS000G000082F02AtanDown ^ 2)) = q11EdgeS000G000082F02AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G000082F02AtanDown ^ 2) 4 q11EdgeS000G000082F02AtanP4 q11EdgeS000G000082F02AtanP5 q11EdgeS000G000082F02AtanP4_exact hBridge19
private theorem root158SharedFracBridge_f22d8761626990d3 : q11EdgeS000G000082F02AtanP6 = N3.frac (49125223811330740849512221477926622804348577501708047338793177706717605379291193328760801) (((1 * 2 ^ 444 : Nat) : Int)) := by simp only [q11EdgeS000G000082F02AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G000082F02AtanP6_exact : (q11EdgeS000G000082F02AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS000G000082F02AtanP6 := by
  have hBridge1 : q11EdgeS000G000082F02AtanP6 = N3.frac (49125223811330740849512221477926622804348577501708047338793177706717605379291193328760801) (((1 * 2 ^ 444 : Nat) : Int)) := root158SharedFracBridge_f22d8761626990d3
  have hBridge2 : q11EdgeS000G000082F02AtanP5 = N3.frac (81174655030295447111657987627722558795899600141998222578539897897473247249) (((1 * 2 ^ 370 : Nat) : Int)) := root158SharedFracBridge_297bc8e7dfa70062
  have hBridge3 : q11EdgeS000G000082F02AtanDown = N3.frac (24600393) (137438953472) := rfl
  have hInt4 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (24600393 : Int) * (24600393 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (605179335754449 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge8 : (q11EdgeS000G000082F02AtanDown * q11EdgeS000G000082F02AtanDown) = N3.frac (605179335754449) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G000082F02AtanDown ^ 2) = (q11EdgeS000G000082F02AtanDown * q11EdgeS000G000082F02AtanDown) := pow_two q11EdgeS000G000082F02AtanDown
  have hBridge10 : (q11EdgeS000G000082F02AtanDown ^ 2) = N3.frac (605179335754449) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 370 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 370 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 444 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 444 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (81174655030295447111657987627722558795899600141998222578539897897473247249 : Int) * (605179335754449 : Int) * (((1 * 2 ^ 444 : Nat) : Int) : Int) = (49125223811330740849512221477926622804348577501708047338793177706717605379291193328760801 : Int) * ((1 * 2 ^ 370 : Nat) : Int) * ((1 * 2 ^ 74 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G000082F02AtanP5 * (q11EdgeS000G000082F02AtanDown ^ 2)) = N3.frac (49125223811330740849512221477926622804348577501708047338793177706717605379291193328760801) (((1 * 2 ^ 444 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 444 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 444 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 444 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 444 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (49125223811330740849512221477926622804348577501708047338793177706717605379291193328760801 : Int) * ((1 * 2 ^ 444 : Nat) : Int) = (49125223811330740849512221477926622804348577501708047338793177706717605379291193328760801 : Int) * ((1 * 2 ^ 444 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G000082F02AtanP5 * (q11EdgeS000G000082F02AtanDown ^ 2)) = q11EdgeS000G000082F02AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G000082F02AtanDown ^ 2) 5 q11EdgeS000G000082F02AtanP5 q11EdgeS000G000082F02AtanP6 q11EdgeS000G000082F02AtanP5_exact hBridge19
def q11EdgeS000G000082F02AtanSeries : QI := ⟨((5593249560129168463870825297640714062648548728869183352147521613228031002692209086740221879807491019408015379207770566795157066095276454935663703 : Rat) / (5005 * 2 ^ 481)), ((5593249588549698269335766603885758269519351030112032974865936144670436589219652525397055445077149900396536612528924563949272025540900835277532073 : Rat) / (5005 * 2 ^ 481))⟩
def q11EdgeS000G000082F02AtanShifted : QI := ⟨((5593249560129168463870825297640714062648548728869183352147521613228031002692209086740221879807491019408015379207770566795157066095276454935663703 : Rat) / (5005 * 2 ^ 481)), ((5593249588549698269335766603885758269519351030112032974865936144670436589219652525397055445077149900396536612528924563949272025540900835277532073 : Rat) / (5005 * 2 ^ 481))⟩
def q11EdgeS000G000082F02AtanPositive : QI := ⟨((936122028772509153196141837967714196409804734728432422064760873922695863265676022061949338459785600959100040868648020926073261585211810855240618625598970237296571 : Rat) / (95462799072265625 * 2 ^ 481)), ((936122028773051231785804551137757387468679241557739803184020436445046636346254411215771411234542965769433480537144132360126748463837147041768996912966760052809797 : Rat) / (95462799072265625 * 2 ^ 481))⟩
def q11EdgeS000G000082F02AtanValue : QI := ⟨((1726912023035 : Rat) / 1099511627776), ((1726912023037 : Rat) / 1099511627776)⟩
private theorem root158SharedFracBridge_66546ea1f1de93db : q11EdgeS000G000082F02AtanSeries.lo = N3.frac (5593249560129168463870825297640714062648548728869183352147521613228031002692209086740221879807491019408015379207770566795157066095276454935663703) (((5005 * 2 ^ 481 : Nat) : Int)) := by simp only [q11EdgeS000G000082F02AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_b220bb14b0ba717f : q11EdgeS000G000082F02AtanSeries.hi = N3.frac (5593249588549698269335766603885758269519351030112032974865936144670436589219652525397055445077149900396536612528924563949272025540900835277532073) (((5005 * 2 ^ 481 : Nat) : Int)) := by simp only [q11EdgeS000G000082F02AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G000082F02AtanSeries_exact : atser q11EdgeS000G000082F02AtanRatio = q11EdgeS000G000082F02AtanSeries := by
  refine q11Atser082_exact q11EdgeS000G000082F02AtanRatio q11EdgeS000G000082F02AtanDown q11EdgeS000G000082F02AtanUp q11EdgeS000G000082F02AtanH0 q11EdgeS000G000082F02AtanP6 q11EdgeS000G000082F02AtanSeries
    q11EdgeS000G000082F02AtanDown_exact q11EdgeS000G000082F02AtanUp_exact q11EdgeS000G000082F02AtanH0_exact q11EdgeS000G000082F02AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G000082F02AtanDown = N3.frac (24600393) (137438953472) := rfl
  have hBridge5 : q11EdgeS000G000082F02AtanUp = N3.frac (196803145) (1099511627776) := rfl
  have hBridge6 : q11EdgeS000G000082F02AtanH0 = N3.frac (925889417944896817659689381362915961641860035970454259851069826626033850380420118007482481408866125343027942155693) (((385 * 2 ^ 370 : Nat) : Int)) := root158SharedFracBridge_37a8ccdaef0cae6c
  have hBridge7 : q11EdgeS000G000082F02AtanP6 = N3.frac (49125223811330740849512221477926622804348577501708047338793177706717605379291193328760801) (((1 * 2 ^ 444 : Nat) : Int)) := root158SharedFracBridge_f22d8761626990d3
  have hInt8 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt9 : 0 < (137438953472 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 137438953471 rfl
  have hInt10 : (0 : Int) * 137438953472 ≤ (24600393 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 24600393 rfl
  have hBridge11 : (0 : Rat) ≤ q11EdgeS000G000082F02AtanDown := by simpa only [hBridge1, hBridge4] using N3.le hInt8 hInt9 hInt10
  have hInt12 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((385 * 2 ^ 370 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 370 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt14 : (((385 * 2 ^ 407 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 407 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt15 : (24600393 : Int) * (925889417944896817659689381362915961641860035970454259851069826626033850380420118007482481408866125343027942155693 : Int) * (((385 * 2 ^ 407 : Nat) : Int) : Int) = (22777243555985714058877699039454608282362682135867311180860439205442296750661534408090445983273300367825747187011314987349 : Int) * 137438953472 * ((385 * 2 ^ 370 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS000G000082F02AtanDown * q11EdgeS000G000082F02AtanH0) = N3.frac (22777243555985714058877699039454608282362682135867311180860439205442296750661534408090445983273300367825747187011314987349) (((385 * 2 ^ 407 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hInt17 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (((1 * 2 ^ 444 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 444 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt19 : (((1 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (24600393 : Int) * (49125223811330740849512221477926622804348577501708047338793177706717605379291193328760801 : Int) * (((1 * 2 ^ 481 : Nat) : Int) : Int) = (1208499811971694077879154506660035746149737115532976135796916317304091832349477417326493907594793 : Int) * 137438953472 * ((1 * 2 ^ 444 : Nat) : Int) := rfl
  have hBridge21 : (q11EdgeS000G000082F02AtanDown * q11EdgeS000G000082F02AtanP6) = N3.frac (1208499811971694077879154506660035746149737115532976135796916317304091832349477417326493907594793) (((1 * 2 ^ 481 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt23 : (((1 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (((13 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt26 : (13 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1208499811971694077879154506660035746149737115532976135796916317304091832349477417326493907594793 : Int) * 1 * (((13 * 2 ^ 481 : Nat) : Int) : Int) = (1208499811971694077879154506660035746149737115532976135796916317304091832349477417326493907594793 : Int) * ((1 * 2 ^ 481 : Nat) : Int) * (13 : Int) := rfl
  have hBridge28 : ((q11EdgeS000G000082F02AtanDown * q11EdgeS000G000082F02AtanP6) / (13 : Rat)) = N3.frac (1208499811971694077879154506660035746149737115532976135796916317304091832349477417326493907594793) (((13 * 2 ^ 481 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge21 hBridge22).trans (N3.div hInt23 hInt26 hInt24 hInt25 hInt27)
  have hInt29 : (((385 * 2 ^ 407 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 407 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt30 : (((13 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt31 : (((5005 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt32 : ((22777243555985714058877699039454608282362682135867311180860439205442296750661534408090445983273300367825747187011314987349 : Int) * ((13 * 2 ^ 481 : Nat) : Int) - (1208499811971694077879154506660035746149737115532976135796916317304091832349477417326493907594793 : Int) * ((385 * 2 ^ 407 : Nat) : Int)) * (((5005 * 2 ^ 481 : Nat) : Int) : Int) = (5593249560129168463870825297640714062648548728869183352147521613228031002692209086740221879807491019408015379207770566795157066095276454935663703 : Int) * ((385 * 2 ^ 407 : Nat) : Int) * ((13 * 2 ^ 481 : Nat) : Int) := rfl
  have hBridge33 : ((q11EdgeS000G000082F02AtanDown * q11EdgeS000G000082F02AtanH0) - ((q11EdgeS000G000082F02AtanDown * q11EdgeS000G000082F02AtanP6) / (13 : Rat))) = N3.frac (5593249560129168463870825297640714062648548728869183352147521613228031002692209086740221879807491019408015379207770566795157066095276454935663703) (((5005 * 2 ^ 481 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge28).trans (N3.sub hInt29 hInt30 hInt31 hInt32)
  have hInt34 : (((385 * 2 ^ 407 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 407 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt35 : (((13 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt36 : (((5005 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt37 : ((22777243555985714058877699039454608282362682135867311180860439205442296750661534408090445983273300367825747187011314987349 : Int) * ((13 * 2 ^ 481 : Nat) : Int) + (1208499811971694077879154506660035746149737115532976135796916317304091832349477417326493907594793 : Int) * ((385 * 2 ^ 407 : Nat) : Int)) * (((5005 * 2 ^ 481 : Nat) : Int) : Int) = (5593249560129168463870825297640714062648548729799728207365726053194979972820436611275519458767882643971640943531921277704254677436676763783654313 : Int) * ((385 * 2 ^ 407 : Nat) : Int) * ((13 * 2 ^ 481 : Nat) : Int) := rfl
  have hBridge38 : ((q11EdgeS000G000082F02AtanDown * q11EdgeS000G000082F02AtanH0) + ((q11EdgeS000G000082F02AtanDown * q11EdgeS000G000082F02AtanP6) / (13 : Rat))) = N3.frac (5593249560129168463870825297640714062648548729799728207365726053194979972820436611275519458767882643971640943531921277704254677436676763783654313) (((5005 * 2 ^ 481 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge28).trans (N3.add hInt34 hInt35 hInt36 hInt37)
  have hInt39 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((196803145 : Int) * 137438953472 - (24600393 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 137438953472 := rfl
  have hBridge43 : (q11EdgeS000G000082F02AtanUp - q11EdgeS000G000082F02AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (((5005 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt45 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (((5005 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt47 : ((5593249560129168463870825297640714062648548729799728207365726053194979972820436611275519458767882643971640943531921277704254677436676763783654313 : Int) * 1099511627776 + (1 : Int) * ((5005 * 2 ^ 481 : Nat) : Int)) * (((5005 * 2 ^ 481 : Nat) : Int) : Int) = (5593249588549698269335766603885758269519351030112032974865936144670436589219652525397055445077149900396536612528924563949272025540900835277532073 : Int) * ((5005 * 2 ^ 481 : Nat) : Int) * 1099511627776 := rfl
  have hBridge48 : (((q11EdgeS000G000082F02AtanDown * q11EdgeS000G000082F02AtanH0) + ((q11EdgeS000G000082F02AtanDown * q11EdgeS000G000082F02AtanP6) / (13 : Rat))) + (q11EdgeS000G000082F02AtanUp - q11EdgeS000G000082F02AtanDown)) = N3.frac (5593249588549698269335766603885758269519351030112032974865936144670436589219652525397055445077149900396536612528924563949272025540900835277532073) (((5005 * 2 ^ 481 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge38 hBridge43).trans (N3.add hInt44 hInt45 hInt46 hInt47)
  have hInt49 : (2 : Nat) * 6 + 1 = 13 := rfl
  have hBridge50 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt49
  have hBridge51 : q11EdgeS000G000082F02AtanSeries.lo = N3.frac (5593249560129168463870825297640714062648548728869183352147521613228031002692209086740221879807491019408015379207770566795157066095276454935663703) (((5005 * 2 ^ 481 : Nat) : Int)) := root158SharedFracBridge_66546ea1f1de93db
  have hBridge52 : q11EdgeS000G000082F02AtanSeries.hi = N3.frac (5593249588549698269335766603885758269519351030112032974865936144670436589219652525397055445077149900396536612528924563949272025540900835277532073) (((5005 * 2 ^ 481 : Nat) : Int)) := root158SharedFracBridge_b220bb14b0ba717f
  have hInt53 : (((5005 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt54 : (((5005 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt55 : (5593249560129168463870825297640714062648548728869183352147521613228031002692209086740221879807491019408015379207770566795157066095276454935663703 : Int) * ((5005 * 2 ^ 481 : Nat) : Int) = (5593249560129168463870825297640714062648548728869183352147521613228031002692209086740221879807491019408015379207770566795157066095276454935663703 : Int) * ((5005 * 2 ^ 481 : Nat) : Int) := rfl
  have hBridge56 : ((q11EdgeS000G000082F02AtanDown * q11EdgeS000G000082F02AtanH0) - ((q11EdgeS000G000082F02AtanDown * q11EdgeS000G000082F02AtanP6) / (13 : Rat))) = q11EdgeS000G000082F02AtanSeries.lo := by simpa only [hBridge33, hBridge51] using N3.eq hInt53 hInt54 hInt55
  have hInt57 : (((5005 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt58 : (((5005 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt59 : (5593249588549698269335766603885758269519351030112032974865936144670436589219652525397055445077149900396536612528924563949272025540900835277532073 : Int) * ((5005 * 2 ^ 481 : Nat) : Int) = (5593249588549698269335766603885758269519351030112032974865936144670436589219652525397055445077149900396536612528924563949272025540900835277532073 : Int) * ((5005 * 2 ^ 481 : Nat) : Int) := rfl
  have hBridge60 : (((q11EdgeS000G000082F02AtanDown * q11EdgeS000G000082F02AtanH0) + ((q11EdgeS000G000082F02AtanDown * q11EdgeS000G000082F02AtanP6) / (13 : Rat))) + (q11EdgeS000G000082F02AtanUp - q11EdgeS000G000082F02AtanDown)) = q11EdgeS000G000082F02AtanSeries.hi := by simpa only [hBridge48, hBridge52] using N3.eq hInt57 hInt58 hInt59
  simp only [q11QIFields082, q11AtserFinish082, abs_of_nonneg hBridge11, nAtan, hBridge50]
  exact ⟨hBridge56, hBridge60⟩
private theorem root158SharedFracBridge_55c5f244d9a4d08f : q11EdgeS000G000082F02AtanShifted.lo = N3.frac (5593249560129168463870825297640714062648548728869183352147521613228031002692209086740221879807491019408015379207770566795157066095276454935663703) (((5005 * 2 ^ 481 : Nat) : Int)) := by simp only [q11EdgeS000G000082F02AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_19dc8920b0755d1d : q11EdgeS000G000082F02AtanShifted.hi = N3.frac (5593249588549698269335766603885758269519351030112032974865936144670436589219652525397055445077149900396536612528924563949272025540900835277532073) (((5005 * 2 ^ 481 : Nat) : Int)) := by simp only [q11EdgeS000G000082F02AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G000082F02AtanShifted_exact : atanS q11EdgeS000G000082F02AtanReduced = q11EdgeS000G000082F02AtanShifted := by
  refine q11AtanS082_exact q11EdgeS000G000082F02AtanReduced q11EdgeS000G000082F02AtanRatio q11EdgeS000G000082F02AtanIndex q11EdgeS000G000082F02AtanSeries q11EdgeS000G000082F02AtanShifted
    q11EdgeS000G000082F02AtanIndex_exact q11EdgeS000G000082F02AtanRatio_exact q11EdgeS000G000082F02AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G000082F02AtanSeries.lo = N3.frac (5593249560129168463870825297640714062648548728869183352147521613228031002692209086740221879807491019408015379207770566795157066095276454935663703) (((5005 * 2 ^ 481 : Nat) : Int)) := root158SharedFracBridge_66546ea1f1de93db
  have hBridge5 : q11EdgeS000G000082F02AtanSeries.hi = N3.frac (5593249588549698269335766603885758269519351030112032974865936144670436589219652525397055445077149900396536612528924563949272025540900835277532073) (((5005 * 2 ^ 481 : Nat) : Int)) := root158SharedFracBridge_b220bb14b0ba717f
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (((5005 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt8 : (((5005 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt9 : ((0 : Int) * ((5005 * 2 ^ 481 : Nat) : Int) + (5593249560129168463870825297640714062648548728869183352147521613228031002692209086740221879807491019408015379207770566795157066095276454935663703 : Int) * 1) * (((5005 * 2 ^ 481 : Nat) : Int) : Int) = (5593249560129168463870825297640714062648548728869183352147521613228031002692209086740221879807491019408015379207770566795157066095276454935663703 : Int) * 1 * ((5005 * 2 ^ 481 : Nat) : Int) := rfl
  have hBridge10 : ((0 : Rat) + q11EdgeS000G000082F02AtanSeries.lo) = N3.frac (5593249560129168463870825297640714062648548728869183352147521613228031002692209086740221879807491019408015379207770566795157066095276454935663703) (((5005 * 2 ^ 481 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge4).trans (N3.add hInt6 hInt7 hInt8 hInt9)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((5005 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt13 : (((5005 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt14 : ((0 : Int) * ((5005 * 2 ^ 481 : Nat) : Int) + (5593249588549698269335766603885758269519351030112032974865936144670436589219652525397055445077149900396536612528924563949272025540900835277532073 : Int) * 1) * (((5005 * 2 ^ 481 : Nat) : Int) : Int) = (5593249588549698269335766603885758269519351030112032974865936144670436589219652525397055445077149900396536612528924563949272025540900835277532073 : Int) * 1 * ((5005 * 2 ^ 481 : Nat) : Int) := rfl
  have hBridge15 : ((0 : Rat) + q11EdgeS000G000082F02AtanSeries.hi) = N3.frac (5593249588549698269335766603885758269519351030112032974865936144670436589219652525397055445077149900396536612528924563949272025540900835277532073) (((5005 * 2 ^ 481 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge5).trans (N3.add hInt11 hInt12 hInt13 hInt14)
  have hBridge16 : q11EdgeS000G000082F02AtanShifted.lo = N3.frac (5593249560129168463870825297640714062648548728869183352147521613228031002692209086740221879807491019408015379207770566795157066095276454935663703) (((5005 * 2 ^ 481 : Nat) : Int)) := root158SharedFracBridge_55c5f244d9a4d08f
  have hBridge17 : q11EdgeS000G000082F02AtanShifted.hi = N3.frac (5593249588549698269335766603885758269519351030112032974865936144670436589219652525397055445077149900396536612528924563949272025540900835277532073) (((5005 * 2 ^ 481 : Nat) : Int)) := root158SharedFracBridge_19dc8920b0755d1d
  have hInt18 : (((5005 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt19 : (((5005 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt20 : (5593249560129168463870825297640714062648548728869183352147521613228031002692209086740221879807491019408015379207770566795157066095276454935663703 : Int) * ((5005 * 2 ^ 481 : Nat) : Int) = (5593249560129168463870825297640714062648548728869183352147521613228031002692209086740221879807491019408015379207770566795157066095276454935663703 : Int) * ((5005 * 2 ^ 481 : Nat) : Int) := rfl
  have hBridge21 : ((0 : Rat) + q11EdgeS000G000082F02AtanSeries.lo) = q11EdgeS000G000082F02AtanShifted.lo := by simpa only [hBridge10, hBridge16] using N3.eq hInt18 hInt19 hInt20
  have hInt22 : (((5005 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt23 : (((5005 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt24 : (5593249588549698269335766603885758269519351030112032974865936144670436589219652525397055445077149900396536612528924563949272025540900835277532073 : Int) * ((5005 * 2 ^ 481 : Nat) : Int) = (5593249588549698269335766603885758269519351030112032974865936144670436589219652525397055445077149900396536612528924563949272025540900835277532073 : Int) * ((5005 * 2 ^ 481 : Nat) : Int) := rfl
  have hBridge25 : ((0 : Rat) + q11EdgeS000G000082F02AtanSeries.hi) = q11EdgeS000G000082F02AtanShifted.hi := by simpa only [hBridge15, hBridge17] using N3.eq hInt22 hInt23 hInt24
  simp only [q11QIFields082, q11EdgeS000G000082F02AtanIndex, atTab, add, pt]
  exact ⟨hBridge21, hBridge25⟩
private theorem root158SharedFracBridge_64f3e99ab21b30ea : q11EdgeS000G000082F02AtanPositive.lo = N3.frac (936122028772509153196141837967714196409804734728432422064760873922695863265676022061949338459785600959100040868648020926073261585211810855240618625598970237296571) (((95462799072265625 * 2 ^ 481 : Nat) : Int)) := by simp only [q11EdgeS000G000082F02AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_8e6d512cb63eacc9 : q11EdgeS000G000082F02AtanPositive.hi = N3.frac (936122028773051231785804551137757387468679241557739803184020436445046636346254411215771411234542965769433480537144132360126748463837147041768996912966760052809797) (((95462799072265625 * 2 ^ 481 : Nat) : Int)) := by simp only [q11EdgeS000G000082F02AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G000082F02AtanPositive_exact : atanP q11EdgeS000G000082F02AtanMagnitude = q11EdgeS000G000082F02AtanPositive := by
  refine q11AtanP082_exact q11EdgeS000G000082F02AtanMagnitude q11EdgeS000G000082F02AtanReduced q11EdgeS000G000082F02AtanShifted q11EdgeS000G000082F02AtanPositive
    q11EdgeS000G000082F02AtanReduced_exact q11EdgeS000G000082F02AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G000082F02AtanMagnitude = N3.frac (981280069116272325149) (175640710000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (175640710000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 175640709999999999 rfl
  have hInt7 : (1 : Int) * 175640710000000000 < (981280069116272325149 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 981104428406272325148 rfl
  have hBridge8 : (1 : Rat) < q11EdgeS000G000082F02AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS000G000082F02AtanShifted.lo = N3.frac (5593249560129168463870825297640714062648548728869183352147521613228031002692209086740221879807491019408015379207770566795157066095276454935663703) (((5005 * 2 ^ 481 : Nat) : Int)) := root158SharedFracBridge_55c5f244d9a4d08f
  have hBridge24 : q11EdgeS000G000082F02AtanShifted.hi = N3.frac (5593249588549698269335766603885758269519351030112032974865936144670436589219652525397055445077149900396536612528924563949272025540900835277532073) (((5005 * 2 ^ 481 : Nat) : Int)) := root158SharedFracBridge_19dc8920b0755d1d
  have hInt25 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (((5005 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt32 : (((95462799072265625 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt33 : ((157079632679489661923 : Int) * ((5005 * 2 ^ 481 : Nat) : Int) - (5593249588549698269335766603885758269519351030112032974865936144670436589219652525397055445077149900396536612528924563949272025540900835277532073 : Int) * 100000000000000000000) * (((95462799072265625 * 2 ^ 481 : Nat) : Int) : Int) = (936122028772509153196141837967714196409804734728432422064760873922695863265676022061949338459785600959100040868648020926073261585211810855240618625598970237296571 : Int) * 100000000000000000000 * ((5005 * 2 ^ 481 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS000G000082F02AtanShifted.hi) = N3.frac (936122028772509153196141837967714196409804734728432422064760873922695863265676022061949338459785600959100040868648020926073261585211810855240618625598970237296571) (((95462799072265625 * 2 ^ 481 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (((5005 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt42 : (((95462799072265625 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt43 : ((314159265358979323847 : Int) * ((5005 * 2 ^ 481 : Nat) : Int) - (5593249560129168463870825297640714062648548728869183352147521613228031002692209086740221879807491019408015379207770566795157066095276454935663703 : Int) * 200000000000000000000) * (((95462799072265625 * 2 ^ 481 : Nat) : Int) : Int) = (936122028773051231785804551137757387468679241557739803184020436445046636346254411215771411234542965769433480537144132360126748463837147041768996912966760052809797 : Int) * 200000000000000000000 * ((5005 * 2 ^ 481 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS000G000082F02AtanShifted.lo) = N3.frac (936122028773051231785804551137757387468679241557739803184020436445046636346254411215771411234542965769433480537144132360126748463837147041768996912966760052809797) (((95462799072265625 * 2 ^ 481 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS000G000082F02AtanPositive.lo = N3.frac (936122028772509153196141837967714196409804734728432422064760873922695863265676022061949338459785600959100040868648020926073261585211810855240618625598970237296571) (((95462799072265625 * 2 ^ 481 : Nat) : Int)) := root158SharedFracBridge_64f3e99ab21b30ea
  have hBridge46 : q11EdgeS000G000082F02AtanPositive.hi = N3.frac (936122028773051231785804551137757387468679241557739803184020436445046636346254411215771411234542965769433480537144132360126748463837147041768996912966760052809797) (((95462799072265625 * 2 ^ 481 : Nat) : Int)) := root158SharedFracBridge_8e6d512cb63eacc9
  have hInt47 : (((95462799072265625 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt48 : (((95462799072265625 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt49 : (936122028772509153196141837967714196409804734728432422064760873922695863265676022061949338459785600959100040868648020926073261585211810855240618625598970237296571 : Int) * ((95462799072265625 * 2 ^ 481 : Nat) : Int) = (936122028772509153196141837967714196409804734728432422064760873922695863265676022061949338459785600959100040868648020926073261585211810855240618625598970237296571 : Int) * ((95462799072265625 * 2 ^ 481 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS000G000082F02AtanShifted.hi) = q11EdgeS000G000082F02AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((95462799072265625 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt52 : (((95462799072265625 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt53 : (936122028773051231785804551137757387468679241557739803184020436445046636346254411215771411234542965769433480537144132360126748463837147041768996912966760052809797 : Int) * ((95462799072265625 * 2 ^ 481 : Nat) : Int) = (936122028773051231785804551137757387468679241557739803184020436445046636346254411215771411234542965769433480537144132360126748463837147041768996912966760052809797 : Int) * ((95462799072265625 * 2 ^ 481 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS000G000082F02AtanShifted.lo) = q11EdgeS000G000082F02AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS000G000082F02AtanValue_exact : atanI q11EdgeS000G000082F02AtanArgument = q11EdgeS000G000082F02AtanValue := by
  refine q11AtanI082_exact q11EdgeS000G000082F02AtanArgument q11EdgeS000G000082F02AtanMagnitude q11EdgeS000G000082F02AtanPositive q11EdgeS000G000082F02AtanValue
    q11EdgeS000G000082F02AtanMagnitude_exact q11EdgeS000G000082F02AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G000082F02AtanArgument = N3.frac (981280069116272325149) (175640710000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (175640710000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 175640709999999999 rfl
  have hInt7 : (0 : Int) * 175640710000000000 ≤ (981280069116272325149 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 981280069116272325149 rfl
  have hBridge8 : (0 : Rat) ≤ q11EdgeS000G000082F02AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS000G000082F02AtanPositive.lo = N3.frac (936122028772509153196141837967714196409804734728432422064760873922695863265676022061949338459785600959100040868648020926073261585211810855240618625598970237296571) (((95462799072265625 * 2 ^ 481 : Nat) : Int)) := root158SharedFracBridge_64f3e99ab21b30ea
  have hBridge10 : q11EdgeS000G000082F02AtanPositive.hi = N3.frac (936122028773051231785804551137757387468679241557739803184020436445046636346254411215771411234542965769433480537144132360126748463837147041768996912966760052809797) (((95462799072265625 * 2 ^ 481 : Nat) : Int)) := root158SharedFracBridge_8e6d512cb63eacc9
  have hInt11 : 0 < ((95462799072265625 * 2 ^ 481) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 95462799072265625 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt12 : (1726912023035 : Int) * ((95462799072265625 * 2 ^ 481 : Nat) : Int) ≤ (936122028772509153196141837967714196409804734728432422064760873922695863265676022061949338459785600959100040868648020926073261585211810855240618625598970237296571 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 548428340888158574192724560828519159594214041143879154886581200671714637305897450821787514894591947801829304708857146456220826675868214447115668599329765873156096 rfl
  have hInt13 : (936122028772509153196141837967714196409804734728432422064760873922695863265676022061949338459785600959100040868648020926073261585211810855240618625598970237296571 : Int) * 1099511627776 < ((1726912023035 : Int)+1) * ((95462799072265625 * 2 ^ 481 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 47593368337745551710019508656756008262831464533846851050998167268233847221420623545817009558867880218454729648695959759893870523947072874279531400670234126843903 rfl
  have hBridge14 : (rdn q11EdgeS000G000082F02AtanPositive.lo) = N3.frac (1726912023035) 1099511627776 := root129_rdn_cert (1726912023035 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((95462799072265625 * 2 ^ 481) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 95462799072265625 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt16 : ((1726912023037 : Int)-1) * ((95462799072265625 * 2 ^ 481 : Nat) : Int) < (936122028773051231785804551137757387468679241557739803184020436445046636346254411215771411234542965769433480537144132360126748463837147041768996912966760052809797 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 548428344164822572696762572711722046138155732554843521752544724610512822865469864905986176495113875014794579133739076006106861161106500286974147045711621990121471 rfl
  have hInt17 : (936122028773051231785804551137757387468679241557739803184020436445046636346254411215771411234542965769433480537144132360126748463837147041768996912966760052809797 : Int) * 1099511627776 ≤ (1726912023037 : Int) * ((95462799072265625 * 2 ^ 481 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 47593365061081553205981496773553121718889773122882484185034643329435661661848209461618347958345953005489455223814030210007836038708787034421052954288378009878528 rfl
  have hBridge18 : (rup q11EdgeS000G000082F02AtanPositive.hi) = N3.frac (1726912023037) 1099511627776 := root129_rup_cert (1726912023037 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS000G000082F02AtanValue.lo = N3.frac (1726912023035) (1099511627776) := rfl
  have hBridge20 : q11EdgeS000G000082F02AtanValue.hi = N3.frac (1726912023037) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1726912023035 : Int) * 1099511627776 = (1726912023035 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn q11EdgeS000G000082F02AtanPositive.lo) = q11EdgeS000G000082F02AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1726912023037 : Int) * 1099511627776 = (1726912023037 : Int) * 1099511627776 := rfl
  have hBridge28 : (rup q11EdgeS000G000082F02AtanPositive.hi) = q11EdgeS000G000082F02AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS000G000082F02 : EV := ⟨⟨((796817888147 : Rat) / 274877906944), ((1593635776347 : Rat) / 549755813888)⟩, ⟨((1748817680417 : Rat) / 1099511627776), ((3497635360877 : Rat) / 2199023255552)⟩, ⟨((1726912023035 : Rat) / 1099511627776), ((1726912023037 : Rat) / 1099511627776)⟩⟩
theorem q11EdgeS000G000082F02AtU_exact : edge q11EdgeS000G000082F02U q11EdgeS000G000082Y = q11EdgeS000G000082F02 := by
  refine q11Edge082_exact q11EdgeS000G000082F02U q11EdgeS000G000082Y q11EdgeS000G000082F02LogArgument q11EdgeS000G000082F02AtanArgument q11EdgeS000G000082F02LogValue q11EdgeS000G000082F02AtanValue q11EdgeS000G000082F02
    q11EdgeS000G000082F02LogArgument_exact q11EdgeS000G000082F02AtanArgument_exact q11EdgeS000G000082F02LogValue_exact q11EdgeS000G000082F02AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G000082F02U = N3.frac (981280069116272325149) (200000029413683005000) := rfl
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
  have hInt18 : (0 : Int) * 200000029413683005000 ≤ (981280069116272325149 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 981280069116272325149 rfl
  have hBridge19 : (0 : Rat) ≤ q11EdgeS000G000082F02U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt21 : 0 < (40000005882736601 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 40000005882736600 rfl
  have hInt22 : (0 : Int) * 40000005882736601 ≤ (35128142000000 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 35128142000000 rfl
  have hBridge23 : (0 : Rat) ≤ q11EdgeS000G000082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS000G000082F02LogValue.lo = N3.frac (1748817680417) (549755813888) := rfl
  have hBridge25 : q11EdgeS000G000082F02LogValue.hi = N3.frac (3497635360877) (1099511627776) := rfl
  have hInt26 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) * (1748817680417 : Int) * (1099511627776 : Int) = (1748817680417 : Int) * 2 * 549755813888 := rfl
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS000G000082F02LogValue.lo) = N3.frac (1748817680417) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1 : Int) * (3497635360877 : Int) * (2199023255552 : Int) = (3497635360877 : Int) * 2 * 1099511627776 := rfl
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS000G000082F02LogValue.hi) = N3.frac (3497635360877) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS000G000082F02AtanValue.lo = N3.frac (1726912023035) (1099511627776) := rfl
  have hBridge37 : q11EdgeS000G000082F02AtanValue.hi = N3.frac (1726912023037) (1099511627776) := rfl
  have hInt38 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : ((1748817680417 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (649306052641 : Int) * 1099511627776 * 1 := rfl
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G000082F02LogValue.lo) - (1 : Rat)) = N3.frac (649306052641) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (200000029413683005000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt44 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (219902357895886479714817146880000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (981280069116272325149 : Int) * (649306052641 : Int) * (219902357895886479714817146880000 : Int) = (637151088213174436702888062168509 : Int) * 200000029413683005000 * 1099511627776 := rfl
  have hBridge47 : (q11EdgeS000G000082F02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G000082F02LogValue.lo) - (1 : Rat))) = N3.frac (637151088213174436702888062168509) (219902357895886479714817146880000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (40000005882736601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt50 : (343597434212322624554401792 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (35128142000000 : Int) * (1726912023035 : Int) * (343597434212322624554401792 : Int) = (473931334114693366953125 : Int) * 40000005882736601 * 1099511627776 := rfl
  have hBridge52 : (q11EdgeS000G000082Y * q11EdgeS000G000082F02AtanValue.lo) = N3.frac (473931334114693366953125) (343597434212322624554401792) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (219902357895886479714817146880000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (343597434212322624554401792 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt55 : (219902357895886479714817146880000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt56 : ((637151088213174436702888062168509 : Int) * 343597434212322624554401792 + (473931334114693366953125 : Int) * 219902357895886479714817146880000) * (219902357895886479714817146880000 : Int) = (637454404267007840457738062168509 : Int) * 219902357895886479714817146880000 * 343597434212322624554401792 := rfl
  have hBridge57 : ((q11EdgeS000G000082F02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G000082F02LogValue.lo) - (1 : Rat))) + (q11EdgeS000G000082Y * q11EdgeS000G000082F02AtanValue.lo)) = N3.frac (637454404267007840457738062168509) (219902357895886479714817146880000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt59 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt60 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt61 : ((3497635360877 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (1298612105325 : Int) * 2199023255552 * 1 := rfl
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G000082F02LogValue.hi) - (1 : Rat)) = N3.frac (1298612105325) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (200000029413683005000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt64 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt65 : (17592188631670918377185371750400 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt66 : (981280069116272325149 : Int) * (1298612105325 : Int) * (17592188631670918377185371750400 : Int) = (50972087058741756655111033372737 : Int) * 200000029413683005000 * 2199023255552 := rfl
  have hBridge67 : (q11EdgeS000G000082F02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G000082F02LogValue.hi) - (1 : Rat))) = N3.frac (50972087058741756655111033372737) (17592188631670918377185371750400) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (40000005882736601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : (343597434212322624554401792 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt71 : (35128142000000 : Int) * (1726912023037 : Int) * (343597434212322624554401792 : Int) = (473931334115242244171875 : Int) * 40000005882736601 * 1099511627776 := rfl
  have hBridge72 : (q11EdgeS000G000082Y * q11EdgeS000G000082F02AtanValue.hi) = N3.frac (473931334115242244171875) (343597434212322624554401792) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (17592188631670918377185371750400 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (343597434212322624554401792 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (17592188631670918377185371750400 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : ((50972087058741756655111033372737 : Int) * 343597434212322624554401792 + (473931334115242244171875 : Int) * 17592188631670918377185371750400) * (17592188631670918377185371750400 : Int) = (50996352343048457058012633372737 : Int) * 17592188631670918377185371750400 * 343597434212322624554401792 := rfl
  have hBridge77 : ((q11EdgeS000G000082F02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G000082F02LogValue.hi) - (1 : Rat))) + (q11EdgeS000G000082Y * q11EdgeS000G000082F02AtanValue.hi)) = N3.frac (50996352343048457058012633372737) (17592188631670918377185371750400) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (219902357895886479714817146880000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt79 : (3187271552588 : Int) * 219902357895886479714817146880000 ≤ (637454404267007840457738062168509 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 14009735399070465187174871465984 rfl
  have hInt80 : (637454404267007840457738062168509 : Int) * 1099511627776 < ((3187271552588 : Int)+1) * 219902357895886479714817146880000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 205892622496816014527642275414015 rfl
  have hBridge81 : (rdn ((q11EdgeS000G000082F02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G000082F02LogValue.lo) - (1 : Rat))) + (q11EdgeS000G000082Y * q11EdgeS000G000082F02AtanValue.lo))) = N3.frac (3187271552588) 1099511627776 := root129_rdn_cert (3187271552588 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (17592188631670918377185371750400 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt83 : ((3187271552694 : Int)-1) * 17592188631670918377185371750400 < (50996352343048457058012633372737 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 9729486835818937246532566515711 rfl
  have hInt84 : (50996352343048457058012633372737 : Int) * 1099511627776 ≤ (3187271552694 : Int) * 17592188631670918377185371750400 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 7862701795851981130652805234688 rfl
  have hBridge85 : (rup ((q11EdgeS000G000082F02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G000082F02LogValue.hi) - (1 : Rat))) + (q11EdgeS000G000082Y * q11EdgeS000G000082F02AtanValue.hi))) = N3.frac (3187271552694) 1099511627776 := root129_rup_cert (3187271552694 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS000G000082F02.g.lo = N3.frac (796817888147) (274877906944) := rfl
  have hInt87 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (3187271552588 : Int) * 274877906944 = (796817888147 : Int) * 1099511627776 := rfl
  have hBridge90 : (rdn ((q11EdgeS000G000082F02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G000082F02LogValue.lo) - (1 : Rat))) + (q11EdgeS000G000082Y * q11EdgeS000G000082F02AtanValue.lo))) = q11EdgeS000G000082F02.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS000G000082F02.g.hi = N3.frac (1593635776347) (549755813888) := rfl
  have hInt92 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (3187271552694 : Int) * 549755813888 = (1593635776347 : Int) * 1099511627776 := rfl
  have hBridge95 : (rup ((q11EdgeS000G000082F02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G000082F02LogValue.hi) - (1 : Rat))) + (q11EdgeS000G000082Y * q11EdgeS000G000082F02AtanValue.hi))) = q11EdgeS000G000082F02.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS000G000082F02.l.lo = N3.frac (1748817680417) (1099511627776) := rfl
  have hInt97 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (1748817680417 : Int) * 1099511627776 = (1748817680417 : Int) * 1099511627776 := rfl
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS000G000082F02LogValue.lo) = q11EdgeS000G000082F02.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS000G000082F02.l.hi = N3.frac (3497635360877) (2199023255552) := rfl
  have hInt102 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (3497635360877 : Int) * 2199023255552 = (3497635360877 : Int) * 2199023255552 := rfl
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS000G000082F02LogValue.hi) = q11EdgeS000G000082F02.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS000G000082F02.a.lo = N3.frac (1726912023035) (1099511627776) := rfl
  have hInt107 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (1726912023035 : Int) * 1099511627776 = (1726912023035 : Int) * 1099511627776 := rfl
  have hBridge110 : q11EdgeS000G000082F02AtanValue.lo = q11EdgeS000G000082F02.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS000G000082F02.a.hi = N3.frac (1726912023037) (1099511627776) := rfl
  have hInt112 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt113 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt114 : (1726912023037 : Int) * 1099511627776 = (1726912023037 : Int) * 1099511627776 := rfl
  have hBridge115 : q11EdgeS000G000082F02AtanValue.hi = q11EdgeS000G000082F02.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS000G000082F02_exact : edge (q11EdgeS000G000082X + frequencyEdge 2) q11EdgeS000G000082Y = q11EdgeS000G000082F02 := by
  rw [q11EdgeS000G000082F02U_exact]
  exact q11EdgeS000G000082F02AtU_exact

end Li2Lean.P0.Q11Data
end
