/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
import N3IntBridge
public import Li2Lean.P0.Q11CA.Contour.LiteralState082.S003G016.Coordinates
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
def q11EdgeS003G016082F01U : Rat := ((306832460433573692389 : Rat) / 79343669753721805000)
def q11EdgeS003G016082F01LogArgument : Rat := ((94645442061305918379525503111831196527321 : Rat) / 6295417929987668396101649332458025000000)
def q11EdgeS003G016082F01AtanArgument : Rat := ((306832460433573692389 : Rat) / 22344647806250000000)
theorem q11EdgeS003G016082F01U_exact : q11EdgeS003G016082X + frequencyEdge 1 = q11EdgeS003G016082F01U := by
  have hBridge1 : q11EdgeS003G016082X = N3.frac (187816955802990984889) (79343669753721805000) := rfl
  have hBridge2 : frequencyEdge 1 = N3.frac (3) (2) := by simp only [frequencyEdge, frequencyEdge2Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (79343669753721805000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (79343669753721805000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((187816955802990984889 : Int) * 2 + (3 : Int) * 79343669753721805000) * (79343669753721805000 : Int) = (306832460433573692389 : Int) * 79343669753721805000 * 2 := rfl
  have hBridge7 : (q11EdgeS003G016082X + frequencyEdge 1) = N3.frac (306832460433573692389) (79343669753721805000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge2).trans (N3.add hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS003G016082F01U = N3.frac (306832460433573692389) (79343669753721805000) := rfl
  have hInt9 : (79343669753721805000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (79343669753721805000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (306832460433573692389 : Int) * 79343669753721805000 = (306832460433573692389 : Int) * 79343669753721805000 := rfl
  have hBridge12 : (q11EdgeS003G016082X + frequencyEdge 1) = q11EdgeS003G016082F01U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS003G016082F01LogArgument_exact : q11EdgeS003G016082F01U ^ 2 + q11EdgeS003G016082Y ^ 2 = q11EdgeS003G016082F01LogArgument := by
  have hBridge1 : q11EdgeS003G016082F01U = N3.frac (306832460433573692389) (79343669753721805000) := rfl
  have hInt2 : (79343669753721805000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (79343669753721805000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (6295417929987668396101649332458025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (306832460433573692389 : Int) * (306832460433573692389 : Int) * (6295417929987668396101649332458025000000 : Int) = (94146158775720565441986440611831196527321 : Int) * 79343669753721805000 * 79343669753721805000 := rfl
  have hBridge6 : (q11EdgeS003G016082F01U * q11EdgeS003G016082F01U) = N3.frac (94146158775720565441986440611831196527321) (6295417929987668396101649332458025000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G016082F01U ^ 2) = (q11EdgeS003G016082F01U * q11EdgeS003G016082F01U) := pow_two q11EdgeS003G016082F01U
  have hBridge8 : (q11EdgeS003G016082F01U ^ 2) = N3.frac (94146158775720565441986440611831196527321) (6295417929987668396101649332458025000000) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G016082Y = N3.frac (4468929561250000) (15868733950744361) := rfl
  have hInt10 : (15868733950744361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (15868733950744361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (251816717199506735844065973298321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4468929561250000 : Int) * (4468929561250000 : Int) * (251816717199506735844065973298321 : Int) = (19971331423414117501562500000000 : Int) * 15868733950744361 * 15868733950744361 := rfl
  have hBridge14 : (q11EdgeS003G016082Y * q11EdgeS003G016082Y) = N3.frac (19971331423414117501562500000000) (251816717199506735844065973298321) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge9).trans (N3.mul hInt10 hInt11 hInt12 hInt13)
  have hBridge15 : (q11EdgeS003G016082Y ^ 2) = (q11EdgeS003G016082Y * q11EdgeS003G016082Y) := pow_two q11EdgeS003G016082Y
  have hBridge16 : (q11EdgeS003G016082Y ^ 2) = N3.frac (19971331423414117501562500000000) (251816717199506735844065973298321) := hBridge15.trans hBridge14
  have hInt17 : (6295417929987668396101649332458025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (251816717199506735844065973298321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (6295417929987668396101649332458025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : ((94146158775720565441986440611831196527321 : Int) * 251816717199506735844065973298321 + (19971331423414117501562500000000 : Int) * 6295417929987668396101649332458025000000) * (6295417929987668396101649332458025000000 : Int) = (94645442061305918379525503111831196527321 : Int) * 6295417929987668396101649332458025000000 * 251816717199506735844065973298321 := rfl
  have hBridge21 : ((q11EdgeS003G016082F01U ^ 2) + (q11EdgeS003G016082Y ^ 2)) = N3.frac (94645442061305918379525503111831196527321) (6295417929987668396101649332458025000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS003G016082F01LogArgument = N3.frac (94645442061305918379525503111831196527321) (6295417929987668396101649332458025000000) := rfl
  have hInt23 : (6295417929987668396101649332458025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (6295417929987668396101649332458025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (94645442061305918379525503111831196527321 : Int) * 6295417929987668396101649332458025000000 = (94645442061305918379525503111831196527321 : Int) * 6295417929987668396101649332458025000000 := rfl
  have hBridge26 : ((q11EdgeS003G016082F01U ^ 2) + (q11EdgeS003G016082Y ^ 2)) = q11EdgeS003G016082F01LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS003G016082F01AtanArgument_exact : q11EdgeS003G016082F01U / q11EdgeS003G016082Y = q11EdgeS003G016082F01AtanArgument := by
  have hBridge1 : q11EdgeS003G016082F01U = N3.frac (306832460433573692389) (79343669753721805000) := rfl
  have hBridge2 : q11EdgeS003G016082Y = N3.frac (4468929561250000) (15868733950744361) := rfl
  have hInt3 : (79343669753721805000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (15868733950744361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (22344647806250000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4468929561250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (306832460433573692389 : Int) * 15868733950744361 * (22344647806250000000 : Int) = (306832460433573692389 : Int) * 79343669753721805000 * (4468929561250000 : Int) := rfl
  have hBridge8 : (q11EdgeS003G016082F01U / q11EdgeS003G016082Y) = N3.frac (306832460433573692389) (22344647806250000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS003G016082F01AtanArgument = N3.frac (306832460433573692389) (22344647806250000000) := rfl
  have hInt10 : (22344647806250000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (22344647806250000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (306832460433573692389 : Int) * 22344647806250000000 = (306832460433573692389 : Int) * 22344647806250000000 := rfl
  have hBridge13 : (q11EdgeS003G016082F01U / q11EdgeS003G016082Y) = q11EdgeS003G016082F01AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS003G016082F01LogK : Int := 4
def q11EdgeS003G016082F01LogDown : Rat := ((1033130020315 : Rat) / 1099511627776)
def q11EdgeS003G016082F01LogUp : Rat := ((258282505079 : Rat) / 274877906944)
def q11EdgeS003G016082F01LogY : Rat := ((-66381607461 : Rat) / 2132641648091)
theorem q11EdgeS003G016082F01LogK_exact : logRed q11EdgeS003G016082F01LogArgument = q11EdgeS003G016082F01LogK := by
  have hBridge1 : q11EdgeS003G016082F01LogArgument = N3.frac (94645442061305918379525503111831196527321) (6295417929987668396101649332458025000000) := rfl
  have hInt2 : (6295417929987668396101649332458025000000 : Nat) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.natNe0 _ rfl
  have hInt3 : (1538864616688488763206928842549148247081 : Int) * 94645442061305918379525503111831196527321 + (-23135322156327340053576073557822381471027 : Int) * 6295417929987668396101649332458025000000 = 1 := rfl
  have hBridge4 : q11EdgeS003G016082F01LogArgument.num = (94645442061305918379525503111831196527321 : Int) ∧ q11EdgeS003G016082F01LogArgument.den = (6295417929987668396101649332458025000000 : Nat) := N3.canonical hInt2 (1538864616688488763206928842549148247081) (-23135322156327340053576073557822381471027) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 136 ≤ 94645442061305918379525503111831196527321 := Nat.le_of_ble_eq_true rfl
  have hInt6 : (94645442061305918379525503111831196527321 : Nat) < 2 ^ (136 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge7 : Nat.log2 94645442061305918379525503111831196527321 = 136 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 132 ≤ 6295417929987668396101649332458025000000 := Nat.le_of_ble_eq_true rfl
  have hInt9 : (6295417929987668396101649332458025000000 : Nat) < 2 ^ (132 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge10 : Nat.log2 6295417929987668396101649332458025000000 = 132 := N3.log2 hInt8 hInt9
  have hBridge11 : (16 : Rat) = N3.frac (16) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (16 : Int)
  have hInt12 : 0 ≤ (4 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 4 rfl
  have hInt13 : ((2 : Int) ^ 4) = 16 := rfl
  have hBridge14 : pow2z (4 : Int) = (16 : Rat) := by rw [root129_pow2z_nonneg _ hInt12]; exact_mod_cast hInt13
  have hBridge15 : pow2z (4 : Int) = (16 : Rat) := hBridge14
  have hBridge16 : pow2z (4 : Int) = N3.frac (16) (1) := hBridge15.trans hBridge11
  have hInt17 : (6295417929987668396101649332458025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (100726686879802694337626389319328400000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (16 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (94645442061305918379525503111831196527321 : Int) * 1 * (100726686879802694337626389319328400000000 : Int) = (94645442061305918379525503111831196527321 : Int) * 6295417929987668396101649332458025000000 * (16 : Int) := rfl
  have hBridge22 : (q11EdgeS003G016082F01LogArgument / pow2z (4 : Int)) = N3.frac (94645442061305918379525503111831196527321) (100726686879802694337626389319328400000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt39 : 0 < (100726686879802694337626389319328400000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 100726686879802694337626389319328399999999 rfl
  have hInt40 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt41 : (94645442061305918379525503111831196527321 : Int) * 3 ≤ (4 : Int) * 100726686879802694337626389319328400000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 118970421335293022211929047941820010418037 rfl
  have hBridge42 : (q11EdgeS003G016082F01LogArgument / pow2z (4 : Int)) ≤ ((4 : Rat) / (3 : Rat)) := by simpa only [hBridge22, hBridge30] using N3.le hInt39 hInt40 hInt41
  have hInt43 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt44 : 0 < (100726686879802694337626389319328400000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 100726686879802694337626389319328399999999 rfl
  have hInt45 : (2 : Int) * 100726686879802694337626389319328400000000 ≤ (94645442061305918379525503111831196527321 : Int) * 3 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 82482952424312366463323730696836789581963 rfl
  have hBridge46 : ((2 : Rat) / (3 : Rat)) ≤ (q11EdgeS003G016082F01LogArgument / pow2z (4 : Int)) := by simpa only [hBridge38, hBridge22] using N3.le hInt43 hInt44 hInt45
  have hInt47 : (136 : Int) - 132 = 4 := rfl
  have he : (Nat.log2 q11EdgeS003G016082F01LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS003G016082F01LogArgument.den : Int) = 4 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 94645442061305918379525503111831196527321 : Int) - (Nat.log2 6295417929987668396101649332458025000000 : Int)) = 4
    rw [hBridge7, hBridge10]
    exact hInt47
  exact root129_logRed_middle q11EdgeS003G016082F01LogArgument (4) he hBridge42 hBridge46
theorem q11EdgeS003G016082F01LogDown_exact : rdn (q11EdgeS003G016082F01LogArgument / pow2z q11EdgeS003G016082F01LogK) = q11EdgeS003G016082F01LogDown := by
  have hBridge1 : (16 : Rat) = N3.frac (16) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (16 : Int)
  have hInt2 : 0 ≤ (4 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 4 rfl
  have hInt3 : ((2 : Int) ^ 4) = 16 := rfl
  have hBridge4 : pow2z (4 : Int) = (16 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (4 : Int) = (16 : Rat) := hBridge4
  have hBridge6 : pow2z (4 : Int) = N3.frac (16) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS003G016082F01LogK = pow2z (4 : Int) := by simp only [q11EdgeS003G016082F01LogK]
  have hBridge8 : pow2z q11EdgeS003G016082F01LogK = N3.frac (16) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G016082F01LogArgument = N3.frac (94645442061305918379525503111831196527321) (6295417929987668396101649332458025000000) := rfl
  have hInt10 : (6295417929987668396101649332458025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (100726686879802694337626389319328400000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (16 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (94645442061305918379525503111831196527321 : Int) * 1 * (100726686879802694337626389319328400000000 : Int) = (94645442061305918379525503111831196527321 : Int) * 6295417929987668396101649332458025000000 * (16 : Int) := rfl
  have hBridge15 : (q11EdgeS003G016082F01LogArgument / pow2z q11EdgeS003G016082F01LogK) = N3.frac (94645442061305918379525503111831196527321) (100726686879802694337626389319328400000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (100726686879802694337626389319328400000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : (1033130020315 : Int) * 100726686879802694337626389319328400000000 ≤ (94645442061305918379525503111831196527321 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 12365537550995010637023343736025166468096 rfl
  have hInt18 : (94645442061305918379525503111831196527321 : Int) * 1099511627776 < ((1033130020315 : Int)+1) * 100726686879802694337626389319328400000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 88361149328807683700603045583303233531903 rfl
  have hBridge19 : (rdn (q11EdgeS003G016082F01LogArgument / pow2z q11EdgeS003G016082F01LogK)) = N3.frac (1033130020315) 1099511627776 := root129_rdn_cert (1033130020315 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS003G016082F01LogDown = N3.frac (1033130020315) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1033130020315 : Int) * 1099511627776 = (1033130020315 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn (q11EdgeS003G016082F01LogArgument / pow2z q11EdgeS003G016082F01LogK)) = q11EdgeS003G016082F01LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS003G016082F01LogUp_exact : rup (q11EdgeS003G016082F01LogArgument / pow2z q11EdgeS003G016082F01LogK) = q11EdgeS003G016082F01LogUp := by
  have hBridge1 : (16 : Rat) = N3.frac (16) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (16 : Int)
  have hInt2 : 0 ≤ (4 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 4 rfl
  have hInt3 : ((2 : Int) ^ 4) = 16 := rfl
  have hBridge4 : pow2z (4 : Int) = (16 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (4 : Int) = (16 : Rat) := hBridge4
  have hBridge6 : pow2z (4 : Int) = N3.frac (16) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS003G016082F01LogK = pow2z (4 : Int) := by simp only [q11EdgeS003G016082F01LogK]
  have hBridge8 : pow2z q11EdgeS003G016082F01LogK = N3.frac (16) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G016082F01LogArgument = N3.frac (94645442061305918379525503111831196527321) (6295417929987668396101649332458025000000) := rfl
  have hInt10 : (6295417929987668396101649332458025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (100726686879802694337626389319328400000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (16 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (94645442061305918379525503111831196527321 : Int) * 1 * (100726686879802694337626389319328400000000 : Int) = (94645442061305918379525503111831196527321 : Int) * 6295417929987668396101649332458025000000 * (16 : Int) := rfl
  have hBridge15 : (q11EdgeS003G016082F01LogArgument / pow2z q11EdgeS003G016082F01LogK) = N3.frac (94645442061305918379525503111831196527321) (100726686879802694337626389319328400000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (100726686879802694337626389319328400000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : ((1033130020316 : Int)-1) * 100726686879802694337626389319328400000000 < (94645442061305918379525503111831196527321 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 12365537550995010637023343736025166468095 rfl
  have hInt18 : (94645442061305918379525503111831196527321 : Int) * 1099511627776 ≤ (1033130020316 : Int) * 100726686879802694337626389319328400000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 88361149328807683700603045583303233531904 rfl
  have hBridge19 : (rup (q11EdgeS003G016082F01LogArgument / pow2z q11EdgeS003G016082F01LogK)) = N3.frac (1033130020316) 1099511627776 := root129_rup_cert (1033130020316 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS003G016082F01LogUp = N3.frac (258282505079) (274877906944) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1033130020316 : Int) * 274877906944 = (258282505079 : Int) * 1099511627776 := rfl
  have hBridge24 : (rup (q11EdgeS003G016082F01LogArgument / pow2z q11EdgeS003G016082F01LogK)) = q11EdgeS003G016082F01LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS003G016082F01LogY_exact : logCoordinate q11EdgeS003G016082F01LogDown = q11EdgeS003G016082F01LogY := by
  have hBridge1 : q11EdgeS003G016082F01LogDown = N3.frac (1033130020315) (1099511627776) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((1033130020315 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (-66381607461 : Int) * 1099511627776 * 1 := rfl
  have hBridge7 : (q11EdgeS003G016082F01LogDown - (1 : Rat)) = N3.frac (-66381607461) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : ((1033130020315 : Int) * 1 + (1 : Int) * 1099511627776) * (1099511627776 : Int) = (2132641648091 : Int) * 1099511627776 * 1 := rfl
  have hBridge13 : (q11EdgeS003G016082F01LogDown + (1 : Rat)) = N3.frac (2132641648091) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (2132641648091 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (2132641648091 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (-66381607461 : Int) * 1099511627776 * (2132641648091 : Int) = (-66381607461 : Int) * 1099511627776 * (2132641648091 : Int) := rfl
  have hBridge19 : ((q11EdgeS003G016082F01LogDown - (1 : Rat)) / (q11EdgeS003G016082F01LogDown + (1 : Rat))) = N3.frac (-66381607461) (2132641648091) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS003G016082F01LogDown = ((q11EdgeS003G016082F01LogDown - (1 : Rat)) / (q11EdgeS003G016082F01LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS003G016082F01LogDown = N3.frac (-66381607461) (2132641648091) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS003G016082F01LogY = N3.frac (-66381607461) (2132641648091) := rfl
  have hInt23 : (2132641648091 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (2132641648091 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (-66381607461 : Int) * 2132641648091 = (-66381607461 : Int) * 2132641648091 := rfl
  have hBridge26 : logCoordinate q11EdgeS003G016082F01LogDown = q11EdgeS003G016082F01LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS003G016082F01LogH0 : Rat := ((749514272483545257023611017398101734213387299075705643464484070925849982610301640214118613974702408749302703008321486739142572 : Rat) / 749272152487946937217961025305006617092118742666003242450332554657252997601803712878393431549114329779798392422223334049779385)
def q11EdgeS003G016082F01LogH1 : Rat := ((164837637849528246758000368024015308296955470548184657229835551469225535421814547431182849730226298241 : Rat) / 494225414273628701821329131141289900480682998999165150712871629696630111730493597032115858627832126755)
def q11EdgeS003G016082F01LogH2 : Rat := ((7249344100684135792389234198382644711121611230838184565935297966871439593312 : Rat) / 36221634748822183389794745424199673068590442808115174825302544158555044915785)
def q11EdgeS003G016082F01LogH3 : Rat := ((227714995697097581353392964393503044752070694554311 : Rat) / 1592803752278131093517623120218091376276126470735997)
def q11EdgeS003G016082F01LogH4 : Rat := ((50069423051177220141185780 : Rat) / 450267879518057371710483819)
def q11EdgeS003G016082F01LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS003G016082F01LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS003G016082F01LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS003G016082F01LogP1 : Rat := ((4406517809106290866521 : Rat) / 4548160399172296683944281)
def q11EdgeS003G016082F01LogP2 : Rat := ((19417399201970905673528954493283785038643441 : Rat) / 20685763016599105110618482080754433458131512606961)
def q11EdgeS003G016082F01LogP3 : Rat := ((85563115390011075937026139306876117368784385954056875814243138761 : Rat) / 94082168178758917895570767335583566411923228073026428117668945866376740041)
def q11EdgeS003G016082F01LogP4 : Rat := ((377035391768700364500797633483398567717077738236409269973835373432018685301685532320481 : Rat) / 427900791578899308936215697957826753662929003462480649967854224845567196303457659768065678465655521)
def q11EdgeS003G016082F01LogP5 : Rat := ((1661413168492145583457736039198448822549012124406836189919461292719471776442534723634823983478322077365516601 : Rat) / 1946161435033628408358340325467549654784724006924683746624240401707150643121568085398424497530167090337138681616164504025401)
def q11EdgeS003G016082F01LogP6 : Rat := ((7321046715244350235455639984597292708724596249183453894921550133817156089971567408485225306314324699324248546013952769365100615121 : Rat) / 8851454369216277121853341503905981679994223788969474673028686138850530911727711652746957299968465975722928875750842772261906792936109174070492681681)
theorem q11EdgeS003G016082F01LogH6_exact : hsum (q11EdgeS003G016082F01LogY ^ 2) 6 0 = q11EdgeS003G016082F01LogH6 := by
  have hBridge1 : q11EdgeS003G016082F01LogY = N3.frac (-66381607461) (2132641648091) := rfl
  have hInt2 : (2132641648091 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2132641648091 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4548160399172296683944281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-66381607461 : Int) * (-66381607461 : Int) * (4548160399172296683944281 : Int) = (4406517809106290866521 : Int) * 2132641648091 * 2132641648091 := rfl
  have hBridge6 : (q11EdgeS003G016082F01LogY * q11EdgeS003G016082F01LogY) = N3.frac (4406517809106290866521) (4548160399172296683944281) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G016082F01LogY ^ 2) = (q11EdgeS003G016082F01LogY * q11EdgeS003G016082F01LogY) := pow_two q11EdgeS003G016082F01LogY
  have hBridge8 : (q11EdgeS003G016082F01LogY ^ 2) = N3.frac (4406517809106290866521) (4548160399172296683944281) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G016082F01LogH6 = N3.frac (0) (1) := rfl
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge14 : (0 : Rat) = q11EdgeS003G016082F01LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS003G016082F01LogH5_exact : hsum (q11EdgeS003G016082F01LogY ^ 2) 5 1 = q11EdgeS003G016082F01LogH5 := by
  have hBridge1 : q11EdgeS003G016082F01LogY = N3.frac (-66381607461) (2132641648091) := rfl
  have hInt2 : (2132641648091 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2132641648091 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4548160399172296683944281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-66381607461 : Int) * (-66381607461 : Int) * (4548160399172296683944281 : Int) = (4406517809106290866521 : Int) * 2132641648091 * 2132641648091 := rfl
  have hBridge6 : (q11EdgeS003G016082F01LogY * q11EdgeS003G016082F01LogY) = N3.frac (4406517809106290866521) (4548160399172296683944281) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G016082F01LogY ^ 2) = (q11EdgeS003G016082F01LogY * q11EdgeS003G016082F01LogY) := pow_two q11EdgeS003G016082F01LogY
  have hBridge8 : (q11EdgeS003G016082F01LogY ^ 2) = N3.frac (4406517809106290866521) (4548160399172296683944281) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G016082F01LogH5 = N3.frac (1) (11) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G016082F01LogH6 = N3.frac (0) (1) := rfl
  have hInt19 : (4548160399172296683944281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (4406517809106290866521 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 4548160399172296683944281 * 1 := rfl
  have hBridge23 : ((q11EdgeS003G016082F01LogY ^ 2) * q11EdgeS003G016082F01LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS003G016082F01LogY ^ 2) * q11EdgeS003G016082F01LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS003G016082F01LogY ^ 2) * q11EdgeS003G016082F01LogH6)) = q11EdgeS003G016082F01LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G016082F01LogY ^ 2) 5 0 q11EdgeS003G016082F01LogH6 q11EdgeS003G016082F01LogH5 q11EdgeS003G016082F01LogH6_exact hBridge32
theorem q11EdgeS003G016082F01LogH4_exact : hsum (q11EdgeS003G016082F01LogY ^ 2) 4 2 = q11EdgeS003G016082F01LogH4 := by
  have hBridge1 : q11EdgeS003G016082F01LogY = N3.frac (-66381607461) (2132641648091) := rfl
  have hInt2 : (2132641648091 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2132641648091 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4548160399172296683944281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-66381607461 : Int) * (-66381607461 : Int) * (4548160399172296683944281 : Int) = (4406517809106290866521 : Int) * 2132641648091 * 2132641648091 := rfl
  have hBridge6 : (q11EdgeS003G016082F01LogY * q11EdgeS003G016082F01LogY) = N3.frac (4406517809106290866521) (4548160399172296683944281) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G016082F01LogY ^ 2) = (q11EdgeS003G016082F01LogY * q11EdgeS003G016082F01LogY) := pow_two q11EdgeS003G016082F01LogY
  have hBridge8 : (q11EdgeS003G016082F01LogY ^ 2) = N3.frac (4406517809106290866521) (4548160399172296683944281) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G016082F01LogH4 = N3.frac (50069423051177220141185780) (450267879518057371710483819) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G016082F01LogH5 = N3.frac (1) (11) := rfl
  have hInt19 : (4548160399172296683944281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (50029764390895263523387091 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (4406517809106290866521 : Int) * (1 : Int) * (50029764390895263523387091 : Int) = (4406517809106290866521 : Int) * 4548160399172296683944281 * 11 := rfl
  have hBridge23 : ((q11EdgeS003G016082F01LogY ^ 2) * q11EdgeS003G016082F01LogH5) = N3.frac (4406517809106290866521) (50029764390895263523387091) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (50029764390895263523387091 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (450267879518057371710483819 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 50029764390895263523387091 + (4406517809106290866521 : Int) * 9) * (450267879518057371710483819 : Int) = (50069423051177220141185780 : Int) * 9 * 50029764390895263523387091 := rfl
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS003G016082F01LogY ^ 2) * q11EdgeS003G016082F01LogH5)) = N3.frac (50069423051177220141185780) (450267879518057371710483819) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (450267879518057371710483819 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (450267879518057371710483819 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (50069423051177220141185780 : Int) * 450267879518057371710483819 = (50069423051177220141185780 : Int) * 450267879518057371710483819 := rfl
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS003G016082F01LogY ^ 2) * q11EdgeS003G016082F01LogH5)) = q11EdgeS003G016082F01LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G016082F01LogY ^ 2) 4 1 q11EdgeS003G016082F01LogH5 q11EdgeS003G016082F01LogH4 q11EdgeS003G016082F01LogH5_exact hBridge32
theorem q11EdgeS003G016082F01LogH3_exact : hsum (q11EdgeS003G016082F01LogY ^ 2) 3 3 = q11EdgeS003G016082F01LogH3 := by
  have hBridge1 : q11EdgeS003G016082F01LogY = N3.frac (-66381607461) (2132641648091) := rfl
  have hInt2 : (2132641648091 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2132641648091 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4548160399172296683944281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-66381607461 : Int) * (-66381607461 : Int) * (4548160399172296683944281 : Int) = (4406517809106290866521 : Int) * 2132641648091 * 2132641648091 := rfl
  have hBridge6 : (q11EdgeS003G016082F01LogY * q11EdgeS003G016082F01LogY) = N3.frac (4406517809106290866521) (4548160399172296683944281) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G016082F01LogY ^ 2) = (q11EdgeS003G016082F01LogY * q11EdgeS003G016082F01LogY) := pow_two q11EdgeS003G016082F01LogY
  have hBridge8 : (q11EdgeS003G016082F01LogY ^ 2) = N3.frac (4406517809106290866521) (4548160399172296683944281) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G016082F01LogH3 = N3.frac (227714995697097581353392964393503044752070694554311) (1592803752278131093517623120218091376276126470735997) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G016082F01LogH4 = N3.frac (50069423051177220141185780) (450267879518057371710483819) := rfl
  have hInt19 : (4548160399172296683944281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (450267879518057371710483819 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (227543393182590156216803302888298768039446638676571 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (4406517809106290866521 : Int) * (50069423051177220141185780 : Int) * (227543393182590156216803302888298768039446638676571 : Int) = (24514644929632162369951643600610958946293696820 : Int) * 4548160399172296683944281 * 450267879518057371710483819 := rfl
  have hBridge23 : ((q11EdgeS003G016082F01LogY ^ 2) * q11EdgeS003G016082F01LogH4) = N3.frac (24514644929632162369951643600610958946293696820) (227543393182590156216803302888298768039446638676571) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (227543393182590156216803302888298768039446638676571 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1592803752278131093517623120218091376276126470735997 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 227543393182590156216803302888298768039446638676571 + (24514644929632162369951643600610958946293696820 : Int) * 7) * (1592803752278131093517623120218091376276126470735997 : Int) = (227714995697097581353392964393503044752070694554311 : Int) * 7 * 227543393182590156216803302888298768039446638676571 := rfl
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS003G016082F01LogY ^ 2) * q11EdgeS003G016082F01LogH4)) = N3.frac (227714995697097581353392964393503044752070694554311) (1592803752278131093517623120218091376276126470735997) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (1592803752278131093517623120218091376276126470735997 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (1592803752278131093517623120218091376276126470735997 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (227714995697097581353392964393503044752070694554311 : Int) * 1592803752278131093517623120218091376276126470735997 = (227714995697097581353392964393503044752070694554311 : Int) * 1592803752278131093517623120218091376276126470735997 := rfl
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS003G016082F01LogY ^ 2) * q11EdgeS003G016082F01LogH4)) = q11EdgeS003G016082F01LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G016082F01LogY ^ 2) 3 2 q11EdgeS003G016082F01LogH4 q11EdgeS003G016082F01LogH3 q11EdgeS003G016082F01LogH4_exact hBridge32
theorem q11EdgeS003G016082F01LogH2_exact : hsum (q11EdgeS003G016082F01LogY ^ 2) 2 4 = q11EdgeS003G016082F01LogH2 := by
  have hBridge1 : q11EdgeS003G016082F01LogY = N3.frac (-66381607461) (2132641648091) := rfl
  have hInt2 : (2132641648091 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2132641648091 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4548160399172296683944281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-66381607461 : Int) * (-66381607461 : Int) * (4548160399172296683944281 : Int) = (4406517809106290866521 : Int) * 2132641648091 * 2132641648091 := rfl
  have hBridge6 : (q11EdgeS003G016082F01LogY * q11EdgeS003G016082F01LogY) = N3.frac (4406517809106290866521) (4548160399172296683944281) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G016082F01LogY ^ 2) = (q11EdgeS003G016082F01LogY * q11EdgeS003G016082F01LogY) := pow_two q11EdgeS003G016082F01LogY
  have hBridge8 : (q11EdgeS003G016082F01LogY ^ 2) = N3.frac (4406517809106290866521) (4548160399172296683944281) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G016082F01LogH2 = N3.frac (7249344100684135792389234198382644711121611230838184565935297966871439593312) (36221634748822183389794745424199673068590442808115174825302544158555044915785) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G016082F01LogH3 = N3.frac (227714995697097581353392964393503044752070694554311) (1592803752278131093517623120218091376276126470735997) := rfl
  have hInt19 : (4548160399172296683944281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1592803752278131093517623120218091376276126470735997 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (7244326949764436677958949084839934613718088561623034965060508831711008983157 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (4406517809106290866521 : Int) * (227714995697097581353392964393503044752070694554311 : Int) * (7244326949764436677958949084839934613718088561623034965060508831711008983157 : Int) = (1003430183939822886057022708542019480704533843029920174957827032086122031 : Int) * 4548160399172296683944281 * 1592803752278131093517623120218091376276126470735997 := rfl
  have hBridge23 : ((q11EdgeS003G016082F01LogY ^ 2) * q11EdgeS003G016082F01LogH3) = N3.frac (1003430183939822886057022708542019480704533843029920174957827032086122031) (7244326949764436677958949084839934613718088561623034965060508831711008983157) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (7244326949764436677958949084839934613718088561623034965060508831711008983157 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (36221634748822183389794745424199673068590442808115174825302544158555044915785 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 7244326949764436677958949084839934613718088561623034965060508831711008983157 + (1003430183939822886057022708542019480704533843029920174957827032086122031 : Int) * 5) * (36221634748822183389794745424199673068590442808115174825302544158555044915785 : Int) = (7249344100684135792389234198382644711121611230838184565935297966871439593312 : Int) * 5 * 7244326949764436677958949084839934613718088561623034965060508831711008983157 := rfl
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS003G016082F01LogY ^ 2) * q11EdgeS003G016082F01LogH3)) = N3.frac (7249344100684135792389234198382644711121611230838184565935297966871439593312) (36221634748822183389794745424199673068590442808115174825302544158555044915785) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (36221634748822183389794745424199673068590442808115174825302544158555044915785 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (36221634748822183389794745424199673068590442808115174825302544158555044915785 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (7249344100684135792389234198382644711121611230838184565935297966871439593312 : Int) * 36221634748822183389794745424199673068590442808115174825302544158555044915785 = (7249344100684135792389234198382644711121611230838184565935297966871439593312 : Int) * 36221634748822183389794745424199673068590442808115174825302544158555044915785 := rfl
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS003G016082F01LogY ^ 2) * q11EdgeS003G016082F01LogH3)) = q11EdgeS003G016082F01LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G016082F01LogY ^ 2) 2 3 q11EdgeS003G016082F01LogH3 q11EdgeS003G016082F01LogH2 q11EdgeS003G016082F01LogH3_exact hBridge32
theorem q11EdgeS003G016082F01LogH1_exact : hsum (q11EdgeS003G016082F01LogY ^ 2) 1 5 = q11EdgeS003G016082F01LogH1 := by
  have hBridge1 : q11EdgeS003G016082F01LogY = N3.frac (-66381607461) (2132641648091) := rfl
  have hInt2 : (2132641648091 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2132641648091 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4548160399172296683944281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-66381607461 : Int) * (-66381607461 : Int) * (4548160399172296683944281 : Int) = (4406517809106290866521 : Int) * 2132641648091 * 2132641648091 := rfl
  have hBridge6 : (q11EdgeS003G016082F01LogY * q11EdgeS003G016082F01LogY) = N3.frac (4406517809106290866521) (4548160399172296683944281) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G016082F01LogY ^ 2) = (q11EdgeS003G016082F01LogY * q11EdgeS003G016082F01LogY) := pow_two q11EdgeS003G016082F01LogY
  have hBridge8 : (q11EdgeS003G016082F01LogY ^ 2) = N3.frac (4406517809106290866521) (4548160399172296683944281) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G016082F01LogH1 = N3.frac (164837637849528246758000368024015308296955470548184657229835551469225535421814547431182849730226298241) (494225414273628701821329131141289900480682998999165150712871629696630111730493597032115858627832126755) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G016082F01LogH2 = N3.frac (7249344100684135792389234198382644711121611230838184565935297966871439593312) (36221634748822183389794745424199673068590442808115174825302544158555044915785) := rfl
  have hInt19 : (4548160399172296683944281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (36221634748822183389794745424199673068590442808115174825302544158555044915785 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (164741804757876233940443043713763300160227666333055050237623876565543370576831199010705286209277375585 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (4406517809106290866521 : Int) * (7249344100684135792389234198382644711121611230838184565935297966871439593312 : Int) * (164741804757876233940443043713763300160227666333055050237623876565543370576831199010705286209277375585 : Int) = (31944363884004272519108103417336045575934738376535664070558301227388281661116140159187840316307552 : Int) * 4548160399172296683944281 * 36221634748822183389794745424199673068590442808115174825302544158555044915785 := rfl
  have hBridge23 : ((q11EdgeS003G016082F01LogY ^ 2) * q11EdgeS003G016082F01LogH2) = N3.frac (31944363884004272519108103417336045575934738376535664070558301227388281661116140159187840316307552) (164741804757876233940443043713763300160227666333055050237623876565543370576831199010705286209277375585) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (164741804757876233940443043713763300160227666333055050237623876565543370576831199010705286209277375585 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (494225414273628701821329131141289900480682998999165150712871629696630111730493597032115858627832126755 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 164741804757876233940443043713763300160227666333055050237623876565543370576831199010705286209277375585 + (31944363884004272519108103417336045575934738376535664070558301227388281661116140159187840316307552 : Int) * 3) * (494225414273628701821329131141289900480682998999165150712871629696630111730493597032115858627832126755 : Int) = (164837637849528246758000368024015308296955470548184657229835551469225535421814547431182849730226298241 : Int) * 3 * 164741804757876233940443043713763300160227666333055050237623876565543370576831199010705286209277375585 := rfl
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS003G016082F01LogY ^ 2) * q11EdgeS003G016082F01LogH2)) = N3.frac (164837637849528246758000368024015308296955470548184657229835551469225535421814547431182849730226298241) (494225414273628701821329131141289900480682998999165150712871629696630111730493597032115858627832126755) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (494225414273628701821329131141289900480682998999165150712871629696630111730493597032115858627832126755 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (494225414273628701821329131141289900480682998999165150712871629696630111730493597032115858627832126755 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (164837637849528246758000368024015308296955470548184657229835551469225535421814547431182849730226298241 : Int) * 494225414273628701821329131141289900480682998999165150712871629696630111730493597032115858627832126755 = (164837637849528246758000368024015308296955470548184657229835551469225535421814547431182849730226298241 : Int) * 494225414273628701821329131141289900480682998999165150712871629696630111730493597032115858627832126755 := rfl
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS003G016082F01LogY ^ 2) * q11EdgeS003G016082F01LogH2)) = q11EdgeS003G016082F01LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G016082F01LogY ^ 2) 1 4 q11EdgeS003G016082F01LogH2 q11EdgeS003G016082F01LogH1 q11EdgeS003G016082F01LogH2_exact hBridge32
theorem q11EdgeS003G016082F01LogH0_exact : hsum (q11EdgeS003G016082F01LogY ^ 2) 0 6 = q11EdgeS003G016082F01LogH0 := by
  have hBridge1 : q11EdgeS003G016082F01LogY = N3.frac (-66381607461) (2132641648091) := rfl
  have hInt2 : (2132641648091 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2132641648091 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4548160399172296683944281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-66381607461 : Int) * (-66381607461 : Int) * (4548160399172296683944281 : Int) = (4406517809106290866521 : Int) * 2132641648091 * 2132641648091 := rfl
  have hBridge6 : (q11EdgeS003G016082F01LogY * q11EdgeS003G016082F01LogY) = N3.frac (4406517809106290866521) (4548160399172296683944281) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G016082F01LogY ^ 2) = (q11EdgeS003G016082F01LogY * q11EdgeS003G016082F01LogY) := pow_two q11EdgeS003G016082F01LogY
  have hBridge8 : (q11EdgeS003G016082F01LogY ^ 2) = N3.frac (4406517809106290866521) (4548160399172296683944281) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G016082F01LogH0 = N3.frac (749514272483545257023611017398101734213387299075705643464484070925849982610301640214118613974702408749302703008321486739142572) (749272152487946937217961025305006617092118742666003242450332554657252997601803712878393431549114329779798392422223334049779385) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G016082F01LogH1 = N3.frac (164837637849528246758000368024015308296955470548184657229835551469225535421814547431182849730226298241) (494225414273628701821329131141289900480682998999165150712871629696630111730493597032115858627832126755) := rfl
  have hInt19 : (4548160399172296683944281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (494225414273628701821329131141289900480682998999165150712871629696630111730493597032115858627832126755 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (749272152487946937217961025305006617092118742666003242450332554657252997601803712878393431549114329779798392422223334049779385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (4406517809106290866521 : Int) * (164837637849528246758000368024015308296955470548184657229835551469225535421814547431182849730226298241 : Int) * (749272152487946937217961025305006617092118742666003242450332554657252997601803712878393431549114329779798392422223334049779385 : Int) = (242119995598319805649992093095117121268556409702401014151516268596985008497927335725182425588078969504310586098152689363187 : Int) * 4548160399172296683944281 * 494225414273628701821329131141289900480682998999165150712871629696630111730493597032115858627832126755 := rfl
  have hBridge23 : ((q11EdgeS003G016082F01LogY ^ 2) * q11EdgeS003G016082F01LogH1) = N3.frac (242119995598319805649992093095117121268556409702401014151516268596985008497927335725182425588078969504310586098152689363187) (749272152487946937217961025305006617092118742666003242450332554657252997601803712878393431549114329779798392422223334049779385) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (749272152487946937217961025305006617092118742666003242450332554657252997601803712878393431549114329779798392422223334049779385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (749272152487946937217961025305006617092118742666003242450332554657252997601803712878393431549114329779798392422223334049779385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 749272152487946937217961025305006617092118742666003242450332554657252997601803712878393431549114329779798392422223334049779385 + (242119995598319805649992093095117121268556409702401014151516268596985008497927335725182425588078969504310586098152689363187 : Int) * 1) * (749272152487946937217961025305006617092118742666003242450332554657252997601803712878393431549114329779798392422223334049779385 : Int) = (749514272483545257023611017398101734213387299075705643464484070925849982610301640214118613974702408749302703008321486739142572 : Int) * 1 * 749272152487946937217961025305006617092118742666003242450332554657252997601803712878393431549114329779798392422223334049779385 := rfl
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS003G016082F01LogY ^ 2) * q11EdgeS003G016082F01LogH1)) = N3.frac (749514272483545257023611017398101734213387299075705643464484070925849982610301640214118613974702408749302703008321486739142572) (749272152487946937217961025305006617092118742666003242450332554657252997601803712878393431549114329779798392422223334049779385) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (749272152487946937217961025305006617092118742666003242450332554657252997601803712878393431549114329779798392422223334049779385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (749272152487946937217961025305006617092118742666003242450332554657252997601803712878393431549114329779798392422223334049779385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (749514272483545257023611017398101734213387299075705643464484070925849982610301640214118613974702408749302703008321486739142572 : Int) * 749272152487946937217961025305006617092118742666003242450332554657252997601803712878393431549114329779798392422223334049779385 = (749514272483545257023611017398101734213387299075705643464484070925849982610301640214118613974702408749302703008321486739142572 : Int) * 749272152487946937217961025305006617092118742666003242450332554657252997601803712878393431549114329779798392422223334049779385 := rfl
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS003G016082F01LogY ^ 2) * q11EdgeS003G016082F01LogH1)) = q11EdgeS003G016082F01LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G016082F01LogY ^ 2) 0 5 q11EdgeS003G016082F01LogH1 q11EdgeS003G016082F01LogH0 q11EdgeS003G016082F01LogH1_exact hBridge32
theorem q11EdgeS003G016082F01LogP0_exact : (q11EdgeS003G016082F01LogY ^ 2) ^ (0 : Nat) = q11EdgeS003G016082F01LogP0 := by
  have hBridge1 : q11EdgeS003G016082F01LogP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS003G016082F01LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS003G016082F01LogP1_exact : (q11EdgeS003G016082F01LogY ^ 2) ^ (1 : Nat) = q11EdgeS003G016082F01LogP1 := by
  have hBridge1 : q11EdgeS003G016082F01LogP1 = N3.frac (4406517809106290866521) (4548160399172296683944281) := rfl
  have hBridge2 : q11EdgeS003G016082F01LogP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS003G016082F01LogY = N3.frac (-66381607461) (2132641648091) := rfl
  have hInt4 : (2132641648091 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2132641648091 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4548160399172296683944281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-66381607461 : Int) * (-66381607461 : Int) * (4548160399172296683944281 : Int) = (4406517809106290866521 : Int) * 2132641648091 * 2132641648091 := rfl
  have hBridge8 : (q11EdgeS003G016082F01LogY * q11EdgeS003G016082F01LogY) = N3.frac (4406517809106290866521) (4548160399172296683944281) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G016082F01LogY ^ 2) = (q11EdgeS003G016082F01LogY * q11EdgeS003G016082F01LogY) := pow_two q11EdgeS003G016082F01LogY
  have hBridge10 : (q11EdgeS003G016082F01LogY ^ 2) = N3.frac (4406517809106290866521) (4548160399172296683944281) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4548160399172296683944281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4548160399172296683944281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) * (4406517809106290866521 : Int) * (4548160399172296683944281 : Int) = (4406517809106290866521 : Int) * 1 * 4548160399172296683944281 := rfl
  have hBridge15 : (q11EdgeS003G016082F01LogP0 * (q11EdgeS003G016082F01LogY ^ 2)) = N3.frac (4406517809106290866521) (4548160399172296683944281) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (4548160399172296683944281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (4548160399172296683944281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (4406517809106290866521 : Int) * 4548160399172296683944281 = (4406517809106290866521 : Int) * 4548160399172296683944281 := rfl
  have hBridge19 : (q11EdgeS003G016082F01LogP0 * (q11EdgeS003G016082F01LogY ^ 2)) = q11EdgeS003G016082F01LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G016082F01LogY ^ 2) 0 q11EdgeS003G016082F01LogP0 q11EdgeS003G016082F01LogP1 q11EdgeS003G016082F01LogP0_exact hBridge19
theorem q11EdgeS003G016082F01LogP2_exact : (q11EdgeS003G016082F01LogY ^ 2) ^ (2 : Nat) = q11EdgeS003G016082F01LogP2 := by
  have hBridge1 : q11EdgeS003G016082F01LogP2 = N3.frac (19417399201970905673528954493283785038643441) (20685763016599105110618482080754433458131512606961) := rfl
  have hBridge2 : q11EdgeS003G016082F01LogP1 = N3.frac (4406517809106290866521) (4548160399172296683944281) := rfl
  have hBridge3 : q11EdgeS003G016082F01LogY = N3.frac (-66381607461) (2132641648091) := rfl
  have hInt4 : (2132641648091 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2132641648091 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4548160399172296683944281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-66381607461 : Int) * (-66381607461 : Int) * (4548160399172296683944281 : Int) = (4406517809106290866521 : Int) * 2132641648091 * 2132641648091 := rfl
  have hBridge8 : (q11EdgeS003G016082F01LogY * q11EdgeS003G016082F01LogY) = N3.frac (4406517809106290866521) (4548160399172296683944281) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G016082F01LogY ^ 2) = (q11EdgeS003G016082F01LogY * q11EdgeS003G016082F01LogY) := pow_two q11EdgeS003G016082F01LogY
  have hBridge10 : (q11EdgeS003G016082F01LogY ^ 2) = N3.frac (4406517809106290866521) (4548160399172296683944281) := hBridge9.trans hBridge8
  have hInt11 : (4548160399172296683944281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4548160399172296683944281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (20685763016599105110618482080754433458131512606961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (4406517809106290866521 : Int) * (4406517809106290866521 : Int) * (20685763016599105110618482080754433458131512606961 : Int) = (19417399201970905673528954493283785038643441 : Int) * 4548160399172296683944281 * 4548160399172296683944281 := rfl
  have hBridge15 : (q11EdgeS003G016082F01LogP1 * (q11EdgeS003G016082F01LogY ^ 2)) = N3.frac (19417399201970905673528954493283785038643441) (20685763016599105110618482080754433458131512606961) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (20685763016599105110618482080754433458131512606961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (20685763016599105110618482080754433458131512606961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (19417399201970905673528954493283785038643441 : Int) * 20685763016599105110618482080754433458131512606961 = (19417399201970905673528954493283785038643441 : Int) * 20685763016599105110618482080754433458131512606961 := rfl
  have hBridge19 : (q11EdgeS003G016082F01LogP1 * (q11EdgeS003G016082F01LogY ^ 2)) = q11EdgeS003G016082F01LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G016082F01LogY ^ 2) 1 q11EdgeS003G016082F01LogP1 q11EdgeS003G016082F01LogP2 q11EdgeS003G016082F01LogP1_exact hBridge19
theorem q11EdgeS003G016082F01LogP3_exact : (q11EdgeS003G016082F01LogY ^ 2) ^ (3 : Nat) = q11EdgeS003G016082F01LogP3 := by
  have hBridge1 : q11EdgeS003G016082F01LogP3 = N3.frac (85563115390011075937026139306876117368784385954056875814243138761) (94082168178758917895570767335583566411923228073026428117668945866376740041) := rfl
  have hBridge2 : q11EdgeS003G016082F01LogP2 = N3.frac (19417399201970905673528954493283785038643441) (20685763016599105110618482080754433458131512606961) := rfl
  have hBridge3 : q11EdgeS003G016082F01LogY = N3.frac (-66381607461) (2132641648091) := rfl
  have hInt4 : (2132641648091 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2132641648091 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4548160399172296683944281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-66381607461 : Int) * (-66381607461 : Int) * (4548160399172296683944281 : Int) = (4406517809106290866521 : Int) * 2132641648091 * 2132641648091 := rfl
  have hBridge8 : (q11EdgeS003G016082F01LogY * q11EdgeS003G016082F01LogY) = N3.frac (4406517809106290866521) (4548160399172296683944281) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G016082F01LogY ^ 2) = (q11EdgeS003G016082F01LogY * q11EdgeS003G016082F01LogY) := pow_two q11EdgeS003G016082F01LogY
  have hBridge10 : (q11EdgeS003G016082F01LogY ^ 2) = N3.frac (4406517809106290866521) (4548160399172296683944281) := hBridge9.trans hBridge8
  have hInt11 : (20685763016599105110618482080754433458131512606961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4548160399172296683944281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (94082168178758917895570767335583566411923228073026428117668945866376740041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (19417399201970905673528954493283785038643441 : Int) * (4406517809106290866521 : Int) * (94082168178758917895570767335583566411923228073026428117668945866376740041 : Int) = (85563115390011075937026139306876117368784385954056875814243138761 : Int) * 20685763016599105110618482080754433458131512606961 * 4548160399172296683944281 := rfl
  have hBridge15 : (q11EdgeS003G016082F01LogP2 * (q11EdgeS003G016082F01LogY ^ 2)) = N3.frac (85563115390011075937026139306876117368784385954056875814243138761) (94082168178758917895570767335583566411923228073026428117668945866376740041) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (94082168178758917895570767335583566411923228073026428117668945866376740041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (94082168178758917895570767335583566411923228073026428117668945866376740041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (85563115390011075937026139306876117368784385954056875814243138761 : Int) * 94082168178758917895570767335583566411923228073026428117668945866376740041 = (85563115390011075937026139306876117368784385954056875814243138761 : Int) * 94082168178758917895570767335583566411923228073026428117668945866376740041 := rfl
  have hBridge19 : (q11EdgeS003G016082F01LogP2 * (q11EdgeS003G016082F01LogY ^ 2)) = q11EdgeS003G016082F01LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G016082F01LogY ^ 2) 2 q11EdgeS003G016082F01LogP2 q11EdgeS003G016082F01LogP3 q11EdgeS003G016082F01LogP2_exact hBridge19
theorem q11EdgeS003G016082F01LogP4_exact : (q11EdgeS003G016082F01LogY ^ 2) ^ (4 : Nat) = q11EdgeS003G016082F01LogP4 := by
  have hBridge1 : q11EdgeS003G016082F01LogP4 = N3.frac (377035391768700364500797633483398567717077738236409269973835373432018685301685532320481) (427900791578899308936215697957826753662929003462480649967854224845567196303457659768065678465655521) := rfl
  have hBridge2 : q11EdgeS003G016082F01LogP3 = N3.frac (85563115390011075937026139306876117368784385954056875814243138761) (94082168178758917895570767335583566411923228073026428117668945866376740041) := rfl
  have hBridge3 : q11EdgeS003G016082F01LogY = N3.frac (-66381607461) (2132641648091) := rfl
  have hInt4 : (2132641648091 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2132641648091 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4548160399172296683944281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-66381607461 : Int) * (-66381607461 : Int) * (4548160399172296683944281 : Int) = (4406517809106290866521 : Int) * 2132641648091 * 2132641648091 := rfl
  have hBridge8 : (q11EdgeS003G016082F01LogY * q11EdgeS003G016082F01LogY) = N3.frac (4406517809106290866521) (4548160399172296683944281) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G016082F01LogY ^ 2) = (q11EdgeS003G016082F01LogY * q11EdgeS003G016082F01LogY) := pow_two q11EdgeS003G016082F01LogY
  have hBridge10 : (q11EdgeS003G016082F01LogY ^ 2) = N3.frac (4406517809106290866521) (4548160399172296683944281) := hBridge9.trans hBridge8
  have hInt11 : (94082168178758917895570767335583566411923228073026428117668945866376740041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4548160399172296683944281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (427900791578899308936215697957826753662929003462480649967854224845567196303457659768065678465655521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (85563115390011075937026139306876117368784385954056875814243138761 : Int) * (4406517809106290866521 : Int) * (427900791578899308936215697957826753662929003462480649967854224845567196303457659768065678465655521 : Int) = (377035391768700364500797633483398567717077738236409269973835373432018685301685532320481 : Int) * 94082168178758917895570767335583566411923228073026428117668945866376740041 * 4548160399172296683944281 := rfl
  have hBridge15 : (q11EdgeS003G016082F01LogP3 * (q11EdgeS003G016082F01LogY ^ 2)) = N3.frac (377035391768700364500797633483398567717077738236409269973835373432018685301685532320481) (427900791578899308936215697957826753662929003462480649967854224845567196303457659768065678465655521) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (427900791578899308936215697957826753662929003462480649967854224845567196303457659768065678465655521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (427900791578899308936215697957826753662929003462480649967854224845567196303457659768065678465655521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (377035391768700364500797633483398567717077738236409269973835373432018685301685532320481 : Int) * 427900791578899308936215697957826753662929003462480649967854224845567196303457659768065678465655521 = (377035391768700364500797633483398567717077738236409269973835373432018685301685532320481 : Int) * 427900791578899308936215697957826753662929003462480649967854224845567196303457659768065678465655521 := rfl
  have hBridge19 : (q11EdgeS003G016082F01LogP3 * (q11EdgeS003G016082F01LogY ^ 2)) = q11EdgeS003G016082F01LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G016082F01LogY ^ 2) 3 q11EdgeS003G016082F01LogP3 q11EdgeS003G016082F01LogP4 q11EdgeS003G016082F01LogP3_exact hBridge19
theorem q11EdgeS003G016082F01LogP5_exact : (q11EdgeS003G016082F01LogY ^ 2) ^ (5 : Nat) = q11EdgeS003G016082F01LogP5 := by
  have hBridge1 : q11EdgeS003G016082F01LogP5 = N3.frac (1661413168492145583457736039198448822549012124406836189919461292719471776442534723634823983478322077365516601) (1946161435033628408358340325467549654784724006924683746624240401707150643121568085398424497530167090337138681616164504025401) := rfl
  have hBridge2 : q11EdgeS003G016082F01LogP4 = N3.frac (377035391768700364500797633483398567717077738236409269973835373432018685301685532320481) (427900791578899308936215697957826753662929003462480649967854224845567196303457659768065678465655521) := rfl
  have hBridge3 : q11EdgeS003G016082F01LogY = N3.frac (-66381607461) (2132641648091) := rfl
  have hInt4 : (2132641648091 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2132641648091 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4548160399172296683944281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-66381607461 : Int) * (-66381607461 : Int) * (4548160399172296683944281 : Int) = (4406517809106290866521 : Int) * 2132641648091 * 2132641648091 := rfl
  have hBridge8 : (q11EdgeS003G016082F01LogY * q11EdgeS003G016082F01LogY) = N3.frac (4406517809106290866521) (4548160399172296683944281) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G016082F01LogY ^ 2) = (q11EdgeS003G016082F01LogY * q11EdgeS003G016082F01LogY) := pow_two q11EdgeS003G016082F01LogY
  have hBridge10 : (q11EdgeS003G016082F01LogY ^ 2) = N3.frac (4406517809106290866521) (4548160399172296683944281) := hBridge9.trans hBridge8
  have hInt11 : (427900791578899308936215697957826753662929003462480649967854224845567196303457659768065678465655521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4548160399172296683944281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1946161435033628408358340325467549654784724006924683746624240401707150643121568085398424497530167090337138681616164504025401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (377035391768700364500797633483398567717077738236409269973835373432018685301685532320481 : Int) * (4406517809106290866521 : Int) * (1946161435033628408358340325467549654784724006924683746624240401707150643121568085398424497530167090337138681616164504025401 : Int) = (1661413168492145583457736039198448822549012124406836189919461292719471776442534723634823983478322077365516601 : Int) * 427900791578899308936215697957826753662929003462480649967854224845567196303457659768065678465655521 * 4548160399172296683944281 := rfl
  have hBridge15 : (q11EdgeS003G016082F01LogP4 * (q11EdgeS003G016082F01LogY ^ 2)) = N3.frac (1661413168492145583457736039198448822549012124406836189919461292719471776442534723634823983478322077365516601) (1946161435033628408358340325467549654784724006924683746624240401707150643121568085398424497530167090337138681616164504025401) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1946161435033628408358340325467549654784724006924683746624240401707150643121568085398424497530167090337138681616164504025401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1946161435033628408358340325467549654784724006924683746624240401707150643121568085398424497530167090337138681616164504025401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1661413168492145583457736039198448822549012124406836189919461292719471776442534723634823983478322077365516601 : Int) * 1946161435033628408358340325467549654784724006924683746624240401707150643121568085398424497530167090337138681616164504025401 = (1661413168492145583457736039198448822549012124406836189919461292719471776442534723634823983478322077365516601 : Int) * 1946161435033628408358340325467549654784724006924683746624240401707150643121568085398424497530167090337138681616164504025401 := rfl
  have hBridge19 : (q11EdgeS003G016082F01LogP4 * (q11EdgeS003G016082F01LogY ^ 2)) = q11EdgeS003G016082F01LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G016082F01LogY ^ 2) 4 q11EdgeS003G016082F01LogP4 q11EdgeS003G016082F01LogP5 q11EdgeS003G016082F01LogP4_exact hBridge19
theorem q11EdgeS003G016082F01LogP6_exact : (q11EdgeS003G016082F01LogY ^ 2) ^ (6 : Nat) = q11EdgeS003G016082F01LogP6 := by
  have hBridge1 : q11EdgeS003G016082F01LogP6 = N3.frac (7321046715244350235455639984597292708724596249183453894921550133817156089971567408485225306314324699324248546013952769365100615121) (8851454369216277121853341503905981679994223788969474673028686138850530911727711652746957299968465975722928875750842772261906792936109174070492681681) := rfl
  have hBridge2 : q11EdgeS003G016082F01LogP5 = N3.frac (1661413168492145583457736039198448822549012124406836189919461292719471776442534723634823983478322077365516601) (1946161435033628408358340325467549654784724006924683746624240401707150643121568085398424497530167090337138681616164504025401) := rfl
  have hBridge3 : q11EdgeS003G016082F01LogY = N3.frac (-66381607461) (2132641648091) := rfl
  have hInt4 : (2132641648091 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2132641648091 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4548160399172296683944281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-66381607461 : Int) * (-66381607461 : Int) * (4548160399172296683944281 : Int) = (4406517809106290866521 : Int) * 2132641648091 * 2132641648091 := rfl
  have hBridge8 : (q11EdgeS003G016082F01LogY * q11EdgeS003G016082F01LogY) = N3.frac (4406517809106290866521) (4548160399172296683944281) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G016082F01LogY ^ 2) = (q11EdgeS003G016082F01LogY * q11EdgeS003G016082F01LogY) := pow_two q11EdgeS003G016082F01LogY
  have hBridge10 : (q11EdgeS003G016082F01LogY ^ 2) = N3.frac (4406517809106290866521) (4548160399172296683944281) := hBridge9.trans hBridge8
  have hInt11 : (1946161435033628408358340325467549654784724006924683746624240401707150643121568085398424497530167090337138681616164504025401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4548160399172296683944281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (8851454369216277121853341503905981679994223788969474673028686138850530911727711652746957299968465975722928875750842772261906792936109174070492681681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1661413168492145583457736039198448822549012124406836189919461292719471776442534723634823983478322077365516601 : Int) * (4406517809106290866521 : Int) * (8851454369216277121853341503905981679994223788969474673028686138850530911727711652746957299968465975722928875750842772261906792936109174070492681681 : Int) = (7321046715244350235455639984597292708724596249183453894921550133817156089971567408485225306314324699324248546013952769365100615121 : Int) * 1946161435033628408358340325467549654784724006924683746624240401707150643121568085398424497530167090337138681616164504025401 * 4548160399172296683944281 := rfl
  have hBridge15 : (q11EdgeS003G016082F01LogP5 * (q11EdgeS003G016082F01LogY ^ 2)) = N3.frac (7321046715244350235455639984597292708724596249183453894921550133817156089971567408485225306314324699324248546013952769365100615121) (8851454369216277121853341503905981679994223788969474673028686138850530911727711652746957299968465975722928875750842772261906792936109174070492681681) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (8851454369216277121853341503905981679994223788969474673028686138850530911727711652746957299968465975722928875750842772261906792936109174070492681681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (8851454369216277121853341503905981679994223788969474673028686138850530911727711652746957299968465975722928875750842772261906792936109174070492681681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (7321046715244350235455639984597292708724596249183453894921550133817156089971567408485225306314324699324248546013952769365100615121 : Int) * 8851454369216277121853341503905981679994223788969474673028686138850530911727711652746957299968465975722928875750842772261906792936109174070492681681 = (7321046715244350235455639984597292708724596249183453894921550133817156089971567408485225306314324699324248546013952769365100615121 : Int) * 8851454369216277121853341503905981679994223788969474673028686138850530911727711652746957299968465975722928875750842772261906792936109174070492681681 := rfl
  have hBridge19 : (q11EdgeS003G016082F01LogP5 * (q11EdgeS003G016082F01LogY ^ 2)) = q11EdgeS003G016082F01LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G016082F01LogY ^ 2) 5 q11EdgeS003G016082F01LogP5 q11EdgeS003G016082F01LogP6 q11EdgeS003G016082F01LogP5_exact hBridge19
def q11EdgeS003G016082F01LogPositive : QI := ⟨((1490011794141 : Rat) / 549755813888), ((745005897071 : Rat) / 274877906944)⟩
theorem q11EdgeS003G016082F01LogPositive_exact : logPos q11EdgeS003G016082F01LogArgument q11EdgeS003G016082F01LogK = q11EdgeS003G016082F01LogPositive := by
  refine q11LogPos082_exact q11EdgeS003G016082F01LogArgument q11EdgeS003G016082F01LogK q11EdgeS003G016082F01LogDown q11EdgeS003G016082F01LogUp q11EdgeS003G016082F01LogY q11EdgeS003G016082F01LogH0 q11EdgeS003G016082F01LogP6 q11EdgeS003G016082F01LogPositive
    q11EdgeS003G016082F01LogDown_exact q11EdgeS003G016082F01LogUp_exact q11EdgeS003G016082F01LogY_exact q11EdgeS003G016082F01LogH0_exact q11EdgeS003G016082F01LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G016082F01LogDown = N3.frac (1033130020315) (1099511627776) := rfl
  have hBridge5 : q11EdgeS003G016082F01LogUp = N3.frac (258282505079) (274877906944) := rfl
  have hBridge6 : q11EdgeS003G016082F01LogY = N3.frac (-66381607461) (2132641648091) := rfl
  have hBridge7 : q11EdgeS003G016082F01LogH0 = N3.frac (749514272483545257023611017398101734213387299075705643464484070925849982610301640214118613974702408749302703008321486739142572) (749272152487946937217961025305006617092118742666003242450332554657252997601803712878393431549114329779798392422223334049779385) := rfl
  have hBridge8 : q11EdgeS003G016082F01LogP6 = N3.frac (7321046715244350235455639984597292708724596249183453894921550133817156089971567408485225306314324699324248546013952769365100615121) (8851454369216277121853341503905981679994223788969474673028686138850530911727711652746957299968465975722928875750842772261906792936109174070492681681) := rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt11 : (0 : Int) * 1099511627776 < (1033130020315 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1033130020314 rfl
  have hBridge12 : (0 : Rat) < q11EdgeS003G016082F01LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (2132641648091 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2132641648090 rfl
  have hInt14 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt15 : (-66381607461 : Int) * 1 < (0 : Int) * 2132641648091 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 66381607460 rfl
  have hBridge16 : q11EdgeS003G016082F01LogY < (0 : Rat) := by simpa only [hBridge6, hBridge1] using N3.lt hInt13 hInt14 hInt15
  have hBridge17 : (-q11EdgeS003G016082F01LogY) = N3.frac (66381607461) (2132641648091) := (congrArg (fun a : Rat => -a) hBridge6).trans (N3.neg (-66381607461) (2132641648091))
  have hInt18 : (2132641648091 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (749272152487946937217961025305006617092118742666003242450332554657252997601803712878393431549114329779798392422223334049779385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1597928998150586222201468107493073467828996685326295874135227072575274370432260740787259929323212179472974124733042736662398345061356404035 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (-66381607461 : Int) * (749514272483545257023611017398101734213387299075705643464484070925849982610301640214118613974702408749302703008321486739142572 : Int) * (1597928998150586222201468107493073467828996685326295874135227072575274370432260740787259929323212179472974124733042736662398345061356404035 : Int) = (-49753962222419694833369699765675630887096429298406500146041801691087056383410719615498073822962084281887383988564660749209679118217929692 : Int) * 2132641648091 * 749272152487946937217961025305006617092118742666003242450332554657252997601803712878393431549114329779798392422223334049779385 := rfl
  have hBridge22 : (q11EdgeS003G016082F01LogY * q11EdgeS003G016082F01LogH0) = N3.frac (-49753962222419694833369699765675630887096429298406500146041801691087056383410719615498073822962084281887383988564660749209679118217929692) (1597928998150586222201468107493073467828996685326295874135227072575274370432260740787259929323212179472974124733042736662398345061356404035) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1597928998150586222201468107493073467828996685326295874135227072575274370432260740787259929323212179472974124733042736662398345061356404035 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1597928998150586222201468107493073467828996685326295874135227072575274370432260740787259929323212179472974124733042736662398345061356404035 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (2 : Int) * (-49753962222419694833369699765675630887096429298406500146041801691087056383410719615498073822962084281887383988564660749209679118217929692 : Int) * (1597928998150586222201468107493073467828996685326295874135227072575274370432260740787259929323212179472974124733042736662398345061356404035 : Int) = (-99507924444839389666739399531351261774192858596813000292083603382174112766821439230996147645924168563774767977129321498419358236435859384 : Int) * 1 * 1597928998150586222201468107493073467828996685326295874135227072575274370432260740787259929323212179472974124733042736662398345061356404035 := rfl
  have hBridge27 : ((2 : Rat) * (q11EdgeS003G016082F01LogY * q11EdgeS003G016082F01LogH0)) = N3.frac (-99507924444839389666739399531351261774192858596813000292083603382174112766821439230996147645924168563774767977129321498419358236435859384) (1597928998150586222201468107493073467828996685326295874135227072575274370432260740787259929323212179472974124733042736662398345061356404035) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge22).trans (N3.mul hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (2132641648091 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (8851454369216277121853341503905981679994223788969474673028686138850530911727711652746957299968465975722928875750842772261906792936109174070492681681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (18876980233967684057172688257285505283936134384668139053178380553678563507897327819350296503590352740794805432758851094918848282785492145854800315672522084320971 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (66381607461 : Int) * (7321046715244350235455639984597292708724596249183453894921550133817156089971567408485225306314324699324248546013952769365100615121 : Int) * (18876980233967684057172688257285505283936134384668139053178380553678563507897327819350296503590352740794805432758851094918848282785492145854800315672522084320971 : Int) = (485982849254993902028019217936073570753873558169008978228873882372682477111858186360967266901900986871839118940298208964987975225731863017781 : Int) * 2132641648091 * 8851454369216277121853341503905981679994223788969474673028686138850530911727711652746957299968465975722928875750842772261906792936109174070492681681 := rfl
  have hBridge32 : ((-q11EdgeS003G016082F01LogY) * q11EdgeS003G016082F01LogP6) = N3.frac (485982849254993902028019217936073570753873558169008978228873882372682477111858186360967266901900986871839118940298208964987975225731863017781) (18876980233967684057172688257285505283936134384668139053178380553678563507897327819350296503590352740794805432758851094918848282785492145854800315672522084320971) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge8).trans (N3.mul hInt28 hInt29 hInt30 hInt31)
  have hInt33 : (2132641648091 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (2132641648091 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (4548160399172296683944281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (-66381607461 : Int) * (-66381607461 : Int) * (4548160399172296683944281 : Int) = (4406517809106290866521 : Int) * 2132641648091 * 2132641648091 := rfl
  have hBridge37 : (q11EdgeS003G016082F01LogY * q11EdgeS003G016082F01LogY) = N3.frac (4406517809106290866521) (4548160399172296683944281) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt33 hInt34 hInt35 hInt36)
  have hBridge38 : (q11EdgeS003G016082F01LogY ^ 2) = (q11EdgeS003G016082F01LogY * q11EdgeS003G016082F01LogY) := pow_two q11EdgeS003G016082F01LogY
  have hBridge39 : (q11EdgeS003G016082F01LogY ^ 2) = N3.frac (4406517809106290866521) (4548160399172296683944281) := hBridge38.trans hBridge37
  have hInt40 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (4548160399172296683944281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : (4548160399172296683944281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt43 : ((1 : Int) * 4548160399172296683944281 - (4406517809106290866521 : Int) * 1) * (4548160399172296683944281 : Int) = (4543753881363190393077760 : Int) * 1 * 4548160399172296683944281 := rfl
  have hBridge44 : ((1 : Rat) - (q11EdgeS003G016082F01LogY ^ 2)) = N3.frac (4543753881363190393077760) (4548160399172296683944281) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge39).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (18876980233967684057172688257285505283936134384668139053178380553678563507897327819350296503590352740794805432758851094918848282785492145854800315672522084320971 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (4548160399172296683944281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (18858691136336416702601848621915074965823101534765818662997306607383366254797467704934080500228414810894705718071922098610588952451866780328537783484440285020160 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt48 : (4543753881363190393077760 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (485982849254993902028019217936073570753873558169008978228873882372682477111858186360967266901900986871839118940298208964987975225731863017781 : Int) * 4548160399172296683944281 * (18858691136336416702601848621915074965823101534765818662997306607383366254797467704934080500228414810894705718071922098610588952451866780328537783484440285020160 : Int) = (485982849254993902028019217936073570753873558169008978228873882372682477111858186360967266901900986871839118940298208964987975225731863017781 : Int) * 18876980233967684057172688257285505283936134384668139053178380553678563507897327819350296503590352740794805432758851094918848282785492145854800315672522084320971 * (4543753881363190393077760 : Int) := rfl
  have hBridge50 : (((-q11EdgeS003G016082F01LogY) * q11EdgeS003G016082F01LogP6) / ((1 : Rat) - (q11EdgeS003G016082F01LogY ^ 2))) = N3.frac (485982849254993902028019217936073570753873558169008978228873882372682477111858186360967266901900986871839118940298208964987975225731863017781) (18858691136336416702601848621915074965823101534765818662997306607383366254797467704934080500228414810894705718071922098610588952451866780328537783484440285020160) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge32 hBridge44).trans (N3.div hInt45 hInt48 hInt46 hInt47 hInt49)
  have hInt51 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt52 : (18858691136336416702601848621915074965823101534765818662997306607383366254797467704934080500228414810894705718071922098610588952451866780328537783484440285020160 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt53 : (9429345568168208351300924310957537482911550767382909331498653303691683127398733852467040250114207405447352859035961049305294476225933390164268891742220142510080 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (2 : Int) * (485982849254993902028019217936073570753873558169008978228873882372682477111858186360967266901900986871839118940298208964987975225731863017781 : Int) * (9429345568168208351300924310957537482911550767382909331498653303691683127398733852467040250114207405447352859035961049305294476225933390164268891742220142510080 : Int) = (485982849254993902028019217936073570753873558169008978228873882372682477111858186360967266901900986871839118940298208964987975225731863017781 : Int) * 1 * 18858691136336416702601848621915074965823101534765818662997306607383366254797467704934080500228414810894705718071922098610588952451866780328537783484440285020160 := rfl
  have hBridge55 : ((2 : Rat) * (((-q11EdgeS003G016082F01LogY) * q11EdgeS003G016082F01LogP6) / ((1 : Rat) - (q11EdgeS003G016082F01LogY ^ 2)))) = N3.frac (485982849254993902028019217936073570753873558169008978228873882372682477111858186360967266901900986871839118940298208964987975225731863017781) (9429345568168208351300924310957537482911550767382909331498653303691683127398733852467040250114207405447352859035961049305294476225933390164268891742220142510080) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge50).trans (N3.mul hInt51 hInt52 hInt53 hInt54)
  have hInt56 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge57 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt56
  have hBridge58 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge60 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hBridge61 : (q11EdgeS003G016082F01LogK : Rat) = (4 : Rat) := by simp only [q11EdgeS003G016082F01LogK, Int.cast_ofNat]
  have hBridge62 : (q11EdgeS003G016082F01LogK : Rat) = N3.frac (4) (1) := hBridge61.trans hBridge60
  have hInt63 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt64 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt65 : (0 : Int) * 1 ≤ (4 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 4 rfl
  have hBridge66 : (0 : Rat) ≤ (q11EdgeS003G016082F01LogK : Rat) := by simpa only [hBridge1, hBridge62] using N3.le hInt63 hInt64 hInt65
  have hInt67 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt68 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : ((258282505079 : Int) * 1099511627776 - (1033130020315 : Int) * 274877906944) * (1099511627776 : Int) = (1 : Int) * 274877906944 * 1099511627776 := rfl
  have hBridge71 : (q11EdgeS003G016082F01LogUp - q11EdgeS003G016082F01LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt67 hInt68 hInt69 hInt70)
  have hInt72 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt73 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (1033130020315 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (1033130020315 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : (1 : Int) * 1099511627776 * (1033130020315 : Int) = (1 : Int) * 1099511627776 * (1033130020315 : Int) := rfl
  have hBridge77 : ((q11EdgeS003G016082F01LogUp - q11EdgeS003G016082F01LogDown) / q11EdgeS003G016082F01LogDown) = N3.frac (1) (1033130020315) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge71 hBridge4).trans (N3.div hInt72 hInt75 hInt73 hInt74 hInt76)
  have hInt78 : (1597928998150586222201468107493073467828996685326295874135227072575274370432260740787259929323212179472974124733042736662398345061356404035 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt79 : (9429345568168208351300924310957537482911550767382909331498653303691683127398733852467040250114207405447352859035961049305294476225933390164268891742220142510080 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt80 : (726059608748952043050171171943730386184189409088484018525396304384259600809702506639962099258793970219446170145769000796507674669396871042648704664150950973276160 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt81 : ((-99507924444839389666739399531351261774192858596813000292083603382174112766821439230996147645924168563774767977129321498419358236435859384 : Int) * 9429345568168208351300924310957537482911550767382909331498653303691683127398733852467040250114207405447352859035961049305294476225933390164268891742220142510080 - (485982849254993902028019217936073570753873558169008978228873882372682477111858186360967266901900986871839118940298208964987975225731863017781 : Int) * 1597928998150586222201468107493073467828996685326295874135227072575274370432260740787259929323212179472974124733042736662398345061356404035) * (726059608748952043050171171943730386184189409088484018525396304384259600809702506639962099258793970219446170145769000796507674669396871042648704664150950973276160 : Int) = (-45213951792263406978759849812230611390717168099490278947602282504243440194214981817601596362222690200090607759024230058127235518110022422307702621324648486139121 : Int) * 1597928998150586222201468107493073467828996685326295874135227072575274370432260740787259929323212179472974124733042736662398345061356404035 * 9429345568168208351300924310957537482911550767382909331498653303691683127398733852467040250114207405447352859035961049305294476225933390164268891742220142510080 := rfl
  have hBridge82 : (((2 : Rat) * (q11EdgeS003G016082F01LogY * q11EdgeS003G016082F01LogH0)) - ((2 : Rat) * (((-q11EdgeS003G016082F01LogY) * q11EdgeS003G016082F01LogP6) / ((1 : Rat) - (q11EdgeS003G016082F01LogY ^ 2))))) = N3.frac (-45213951792263406978759849812230611390717168099490278947602282504243440194214981817601596362222690200090607759024230058127235518110022422307702621324648486139121) (726059608748952043050171171943730386184189409088484018525396304384259600809702506639962099258793970219446170145769000796507674669396871042648704664150950973276160) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge27 hBridge55).trans (N3.sub hInt78 hInt79 hInt80 hInt81)
  have hInt83 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt84 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt85 : (250000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt86 : (4 : Int) * (693147180559945309417 : Int) * (250000000000000000000 : Int) = (693147180559945309417 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge87 : ((q11EdgeS003G016082F01LogK : Rat) * L2.lo) = N3.frac (693147180559945309417) (250000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge58).trans (N3.mul hInt83 hInt84 hInt85 hInt86)
  have hInt88 : (726059608748952043050171171943730386184189409088484018525396304384259600809702506639962099258793970219446170145769000796507674669396871042648704664150950973276160 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (250000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt90 : (69242440104384617142693631357548750513476315411423112728633528173852882462473154701229295659903904935783974661423587875033156840266882995858068910994620416000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt91 : ((-45213951792263406978759849812230611390717168099490278947602282504243440194214981817601596362222690200090607759024230058127235518110022422307702621324648486139121 : Int) * 250000000000000000000 + (693147180559945309417 : Int) * 726059608748952043050171171943730386184189409088484018525396304384259600809702506639962099258793970219446170145769000796507674669396871042648704664150950973276160) * (69242440104384617142693631357548750513476315411423112728633528173852882462473154701229295659903904935783974661423587875033156840266882995858068910994620416000000000000000000000 : Int) = (187668870077029135561711386076834329355258246565173087617657170038212933491367271233315421727673161619266013363405450230267902683383856660548892154703328314328041353437315639263 : Int) * 726059608748952043050171171943730386184189409088484018525396304384259600809702506639962099258793970219446170145769000796507674669396871042648704664150950973276160 * 250000000000000000000 := rfl
  have hBridge92 : ((((2 : Rat) * (q11EdgeS003G016082F01LogY * q11EdgeS003G016082F01LogH0)) - ((2 : Rat) * (((-q11EdgeS003G016082F01LogY) * q11EdgeS003G016082F01LogP6) / ((1 : Rat) - (q11EdgeS003G016082F01LogY ^ 2))))) + ((q11EdgeS003G016082F01LogK : Rat) * L2.lo)) = N3.frac (187668870077029135561711386076834329355258246565173087617657170038212933491367271233315421727673161619266013363405450230267902683383856660548892154703328314328041353437315639263) (69242440104384617142693631357548750513476315411423112728633528173852882462473154701229295659903904935783974661423587875033156840266882995858068910994620416000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge82 hBridge87).trans (N3.add hInt88 hInt89 hInt90 hInt91)
  have hInt93 : (1597928998150586222201468107493073467828996685326295874135227072575274370432260740787259929323212179472974124733042736662398345061356404035 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (9429345568168208351300924310957537482911550767382909331498653303691683127398733852467040250114207405447352859035961049305294476225933390164268891742220142510080 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt95 : (726059608748952043050171171943730386184189409088484018525396304384259600809702506639962099258793970219446170145769000796507674669396871042648704664150950973276160 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt96 : ((-99507924444839389666739399531351261774192858596813000292083603382174112766821439230996147645924168563774767977129321498419358236435859384 : Int) * 9429345568168208351300924310957537482911550767382909331498653303691683127398733852467040250114207405447352859035961049305294476225933390164268891742220142510080 + (485982849254993902028019217936073570753873558169008978228873882372682477111858186360967266901900986871839118940298208964987975225731863017781 : Int) * 1597928998150586222201468107493073467828996685326295874135227072575274370432260740787259929323212179472974124733042736662398345061356404035) * (726059608748952043050171171943730386184189409088484018525396304384259600809702506639962099258793970219446170145769000796507674669396871042648704664150950973276160 : Int) = (-45213951792263406903918491026961550478402208537334949051505754546216057546968403932208494886996529500501648656131478079864011201304098241699554436561941581400847 : Int) * 1597928998150586222201468107493073467828996685326295874135227072575274370432260740787259929323212179472974124733042736662398345061356404035 * 9429345568168208351300924310957537482911550767382909331498653303691683127398733852467040250114207405447352859035961049305294476225933390164268891742220142510080 := rfl
  have hBridge97 : (((2 : Rat) * (q11EdgeS003G016082F01LogY * q11EdgeS003G016082F01LogH0)) + ((2 : Rat) * (((-q11EdgeS003G016082F01LogY) * q11EdgeS003G016082F01LogP6) / ((1 : Rat) - (q11EdgeS003G016082F01LogY ^ 2))))) = N3.frac (-45213951792263406903918491026961550478402208537334949051505754546216057546968403932208494886996529500501648656131478079864011201304098241699554436561941581400847) (726059608748952043050171171943730386184189409088484018525396304384259600809702506639962099258793970219446170145769000796507674669396871042648704664150950973276160) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge27 hBridge55).trans (N3.add hInt93 hInt94 hInt95 hInt96)
  have hInt98 : (726059608748952043050171171943730386184189409088484018525396304384259600809702506639962099258793970219446170145769000796507674669396871042648704664150950973276160 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (1033130020315 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt100 : (726059608748952043050171171943730386184189409088484018525396304384259600809702506639962099258793970219446170145769000796507674669396871042648704664150950973276160 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt101 : ((-45213951792263406903918491026961550478402208537334949051505754546216057546968403932208494886996529500501648656131478079864011201304098241699554436561941581400847 : Int) * 1033130020315 + (1 : Int) * 726059608748952043050171171943730386184189409088484018525396304384259600809702506639962099258793970219446170145769000796507674669396871042648704664150950973276160) * (726059608748952043050171171943730386184189409088484018525396304384259600809702506639962099258793970219446170145769000796507674669396871042648704664150950973276160 : Int) = (-45213951791560630298387681446665000626767544796831822125787344934109251013004154647678979442257865596256455161142134706389948528967679314599338232403939667610383 : Int) * 726059608748952043050171171943730386184189409088484018525396304384259600809702506639962099258793970219446170145769000796507674669396871042648704664150950973276160 * 1033130020315 := rfl
  have hBridge102 : ((((2 : Rat) * (q11EdgeS003G016082F01LogY * q11EdgeS003G016082F01LogH0)) + ((2 : Rat) * (((-q11EdgeS003G016082F01LogY) * q11EdgeS003G016082F01LogP6) / ((1 : Rat) - (q11EdgeS003G016082F01LogY ^ 2))))) + ((q11EdgeS003G016082F01LogUp - q11EdgeS003G016082F01LogDown) / q11EdgeS003G016082F01LogDown)) = N3.frac (-45213951791560630298387681446665000626767544796831822125787344934109251013004154647678979442257865596256455161142134706389948528967679314599338232403939667610383) (726059608748952043050171171943730386184189409088484018525396304384259600809702506639962099258793970219446170145769000796507674669396871042648704664150950973276160) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge97 hBridge77).trans (N3.add hInt98 hInt99 hInt100 hInt101)
  have hInt103 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt105 : (125000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt106 : (4 : Int) * (693147180559945309418 : Int) * (125000000000000000000 : Int) = (346573590279972654709 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge107 : ((q11EdgeS003G016082F01LogK : Rat) * L2.hi) = N3.frac (346573590279972654709) (125000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge59).trans (N3.mul hInt103 hInt104 hInt105 hInt106)
  have hInt108 : (726059608748952043050171171943730386184189409088484018525396304384259600809702506639962099258793970219446170145769000796507674669396871042648704664150950973276160 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (125000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt110 : (69242440104384617142693631357548750513476315411423112728633528173852882462473154701229295659903904935783974661423587875033156840266882995858068910994620416000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt111 : ((-45213951791560630298387681446665000626767544796831822125787344934109251013004154647678979442257865596256455161142134706389948528967679314599338232403939667610383 : Int) * 125000000000000000000 + (346573590279972654709 : Int) * 726059608748952043050171171943730386184189409088484018525396304384259600809702506639962099258793970219446170145769000796507674669396871042648704664150950973276160) * (69242440104384617142693631357548750513476315411423112728633528173852882462473154701229295659903904935783974661423587875033156840266882995858068910994620416000000000000000000000 : Int) = (187668870077096157569012373969038749343523313474050782545497564554822900270629090346804539857708908635256652191198311332621482363800480644971041344423319645685933658683344902177 : Int) * 726059608748952043050171171943730386184189409088484018525396304384259600809702506639962099258793970219446170145769000796507674669396871042648704664150950973276160 * 125000000000000000000 := rfl
  have hBridge112 : (((((2 : Rat) * (q11EdgeS003G016082F01LogY * q11EdgeS003G016082F01LogH0)) + ((2 : Rat) * (((-q11EdgeS003G016082F01LogY) * q11EdgeS003G016082F01LogP6) / ((1 : Rat) - (q11EdgeS003G016082F01LogY ^ 2))))) + ((q11EdgeS003G016082F01LogUp - q11EdgeS003G016082F01LogDown) / q11EdgeS003G016082F01LogDown)) + ((q11EdgeS003G016082F01LogK : Rat) * L2.hi)) = N3.frac (187668870077096157569012373969038749343523313474050782545497564554822900270629090346804539857708908635256652191198311332621482363800480644971041344423319645685933658683344902177) (69242440104384617142693631357548750513476315411423112728633528173852882462473154701229295659903904935783974661423587875033156840266882995858068910994620416000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge102 hBridge107).trans (N3.add hInt108 hInt109 hInt110 hInt111)
  have hInt113 : 0 < (69242440104384617142693631357548750513476315411423112728633528173852882462473154701229295659903904935783974661423587875033156840266882995858068910994620416000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt114 : (2980023588282 : Int) * 69242440104384617142693631357548750513476315411423112728633528173852882462473154701229295659903904935783974661423587875033156840266882995858068910994620416000000000000000000000 ≤ (187668870077029135561711386076834329355258246565173087617657170038212933491367271233315421727673161619266013363405450230267902683383856660548892154703328314328041353437315639263 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 7253928622808868541953641562015815551900911945830193014309100201216556740115136151512218868731360224408831640960257114732812832359234925915715564919366847705051305963146969088 rfl
  have hInt115 : (187668870077029135561711386076834329355258246565173087617657170038212933491367271233315421727673161619266013363405450230267902683383856660548892154703328314328041353437315639263 : Int) * 1099511627776 < ((2980023588282 : Int)+1) * 69242440104384617142693631357548750513476315411423112728633528173852882462473154701229295659903904935783974661423587875033156840266882995858068910994620416000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 61988511481575748600739989795532934961575403465592919714324427972636325722358018549717076791172544711375143020463330760300344007907648069942353346075253568294948694036853030911 rfl
  have hBridge116 : (rdn ((((2 : Rat) * (q11EdgeS003G016082F01LogY * q11EdgeS003G016082F01LogH0)) - ((2 : Rat) * (((-q11EdgeS003G016082F01LogY) * q11EdgeS003G016082F01LogP6) / ((1 : Rat) - (q11EdgeS003G016082F01LogY ^ 2))))) + ((q11EdgeS003G016082F01LogK : Rat) * L2.lo))) = N3.frac (2980023588282) 1099511627776 := root129_rdn_cert (2980023588282 : Int) hInt113 hBridge92 hInt114 hInt115
  have hInt117 : 0 < (69242440104384617142693631357548750513476315411423112728633528173852882462473154701229295659903904935783974661423587875033156840266882995858068910994620416000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt118 : ((2980023588284 : Int)-1) * 69242440104384617142693631357548750513476315411423112728633528173852882462473154701229295659903904935783974661423587875033156840266882995858068910994620416000000000000000000000 < (187668870077096157569012373969038749343523313474050782545497564554822900270629090346804539857708908635256652191198311332621482363800480644971041344423319645685933658683344902177 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 11702964862748405129809052443741600176091611942938115569524814798810487436931535468640361828829454013262116980594808355099762954612474267404761043850307397271750333064756068351 rfl
  have hInt119 : (187668870077096157569012373969038749343523313474050782545497564554822900270629090346804539857708908635256652191198311332621482363800480644971041344423319645685933658683344902177 : Int) * 1099511627776 ≤ (2980023588284 : Int) * 69242440104384617142693631357548750513476315411423112728633528173852882462473154701229295659903904935783974661423587875033156840266882995858068910994620416000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 57539475241636212012884578913807150337384703468484997159108713375042395025541619232588933831074450922521857680828779519933393885654408728453307867144313018728249666935243931648 rfl
  have hBridge120 : (rup (((((2 : Rat) * (q11EdgeS003G016082F01LogY * q11EdgeS003G016082F01LogH0)) + ((2 : Rat) * (((-q11EdgeS003G016082F01LogY) * q11EdgeS003G016082F01LogP6) / ((1 : Rat) - (q11EdgeS003G016082F01LogY ^ 2))))) + ((q11EdgeS003G016082F01LogUp - q11EdgeS003G016082F01LogDown) / q11EdgeS003G016082F01LogDown)) + ((q11EdgeS003G016082F01LogK : Rat) * L2.hi))) = N3.frac (2980023588284) 1099511627776 := root129_rup_cert (2980023588284 : Int) hInt117 hBridge112 hInt118 hInt119
  have hBridge121 : q11EdgeS003G016082F01LogPositive.lo = N3.frac (1490011794141) (549755813888) := rfl
  have hBridge122 : q11EdgeS003G016082F01LogPositive.hi = N3.frac (745005897071) (274877906944) := rfl
  have hInt123 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt124 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt125 : (2980023588282 : Int) * 549755813888 = (1490011794141 : Int) * 1099511627776 := rfl
  have hBridge126 : (rdn ((((2 : Rat) * (q11EdgeS003G016082F01LogY * q11EdgeS003G016082F01LogH0)) - ((2 : Rat) * (((-q11EdgeS003G016082F01LogY) * q11EdgeS003G016082F01LogP6) / ((1 : Rat) - (q11EdgeS003G016082F01LogY ^ 2))))) + ((q11EdgeS003G016082F01LogK : Rat) * L2.lo))) = q11EdgeS003G016082F01LogPositive.lo := by simpa only [hBridge116, hBridge121] using N3.eq hInt123 hInt124 hInt125
  have hInt127 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt128 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt129 : (2980023588284 : Int) * 274877906944 = (745005897071 : Int) * 1099511627776 := rfl
  have hBridge130 : (rup (((((2 : Rat) * (q11EdgeS003G016082F01LogY * q11EdgeS003G016082F01LogH0)) + ((2 : Rat) * (((-q11EdgeS003G016082F01LogY) * q11EdgeS003G016082F01LogP6) / ((1 : Rat) - (q11EdgeS003G016082F01LogY ^ 2))))) + ((q11EdgeS003G016082F01LogUp - q11EdgeS003G016082F01LogDown) / q11EdgeS003G016082F01LogDown)) + ((q11EdgeS003G016082F01LogK : Rat) * L2.hi))) = q11EdgeS003G016082F01LogPositive.hi := by simpa only [hBridge120, hBridge122] using N3.eq hInt127 hInt128 hInt129
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge66, abs_of_neg hBridge16]
  exact ⟨hBridge126, hBridge130⟩
def q11EdgeS003G016082F01LogValue : QI := ⟨((1490011794141 : Rat) / 549755813888), ((745005897071 : Rat) / 274877906944)⟩
theorem q11EdgeS003G016082F01LogValue_exact : logI q11EdgeS003G016082F01LogArgument = q11EdgeS003G016082F01LogValue := by
  refine q11LogI082_exact q11EdgeS003G016082F01LogArgument q11EdgeS003G016082F01LogK q11EdgeS003G016082F01LogPositive q11EdgeS003G016082F01LogValue q11EdgeS003G016082F01LogK_exact q11EdgeS003G016082F01LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G016082F01LogArgument = N3.frac (94645442061305918379525503111831196527321) (6295417929987668396101649332458025000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (6295417929987668396101649332458025000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 6295417929987668396101649332458024999999 rfl
  have hInt7 : (0 : Int) * 6295417929987668396101649332458025000000 < (94645442061305918379525503111831196527321 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 94645442061305918379525503111831196527320 rfl
  have hBridge8 : (0 : Rat) < q11EdgeS003G016082F01LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS003G016082F01LogPositive.lo = N3.frac (1490011794141) (549755813888) := rfl
  have hBridge10 : q11EdgeS003G016082F01LogPositive.hi = N3.frac (745005897071) (274877906944) := rfl
  have hBridge11 : q11EdgeS003G016082F01LogValue.lo = N3.frac (1490011794141) (549755813888) := rfl
  have hBridge12 : q11EdgeS003G016082F01LogValue.hi = N3.frac (745005897071) (274877906944) := rfl
  have hInt13 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1490011794141 : Int) * 549755813888 = (1490011794141 : Int) * 549755813888 := rfl
  have hBridge16 : q11EdgeS003G016082F01LogPositive.lo = q11EdgeS003G016082F01LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (745005897071 : Int) * 274877906944 = (745005897071 : Int) * 274877906944 := rfl
  have hBridge20 : q11EdgeS003G016082F01LogPositive.hi = q11EdgeS003G016082F01LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS003G016082F01AtanMagnitude : Rat := ((306832460433573692389 : Rat) / 22344647806250000000)
def q11EdgeS003G016082F01AtanReduced : Rat := ((22344647806250000000 : Rat) / 306832460433573692389)
def q11EdgeS003G016082F01AtanRatio : Rat := ((22344647806250000000 : Rat) / 306832460433573692389)
def q11EdgeS003G016082F01AtanDown : Rat := ((80070407305 : Rat) / 1099511627776)
def q11EdgeS003G016082F01AtanUp : Rat := ((40035203653 : Rat) / 549755813888)
def q11EdgeS003G016082F01AtanIndex : Nat := 0
theorem q11EdgeS003G016082F01AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS003G016082F01AtanArgument = q11EdgeS003G016082F01AtanMagnitude := by
  have hBridge1 : q11EdgeS003G016082F01AtanArgument = N3.frac (306832460433573692389) (22344647806250000000) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (22344647806250000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 22344647806249999999 rfl
  have hInt5 : (0 : Int) * 22344647806250000000 ≤ (306832460433573692389 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 306832460433573692389 rfl
  have hBridge6 : (0 : Rat) ≤ q11EdgeS003G016082F01AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS003G016082F01AtanMagnitude = N3.frac (306832460433573692389) (22344647806250000000) := rfl
  have hInt8 : (22344647806250000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (22344647806250000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (306832460433573692389 : Int) * 22344647806250000000 = (306832460433573692389 : Int) * 22344647806250000000 := rfl
  have hBridge11 : q11EdgeS003G016082F01AtanArgument = q11EdgeS003G016082F01AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS003G016082F01AtanReduced_exact : q11AtanPArg082 q11EdgeS003G016082F01AtanMagnitude = q11EdgeS003G016082F01AtanReduced := by
  have hBridge1 : q11EdgeS003G016082F01AtanMagnitude = N3.frac (306832460433573692389) (22344647806250000000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (22344647806250000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 22344647806249999999 rfl
  have hInt5 : (1 : Int) * 22344647806250000000 < (306832460433573692389 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 284487812627323692388 rfl
  have hBridge6 : (1 : Rat) < q11EdgeS003G016082F01AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (22344647806250000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (306832460433573692389 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (306832460433573692389 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) * 22344647806250000000 * (306832460433573692389 : Int) = (22344647806250000000 : Int) * 1 * (306832460433573692389 : Int) := rfl
  have hBridge12 : ((1 : Rat) / q11EdgeS003G016082F01AtanMagnitude) = N3.frac (22344647806250000000) (306832460433573692389) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS003G016082F01AtanReduced = N3.frac (22344647806250000000) (306832460433573692389) := rfl
  have hInt14 : (306832460433573692389 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (306832460433573692389 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (22344647806250000000 : Int) * 306832460433573692389 = (22344647806250000000 : Int) * 306832460433573692389 := rfl
  have hBridge17 : ((1 : Rat) / q11EdgeS003G016082F01AtanMagnitude) = q11EdgeS003G016082F01AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS003G016082F01AtanIndex_exact : atIdx q11EdgeS003G016082F01AtanReduced = q11EdgeS003G016082F01AtanIndex := by
  have hBridge1 : q11EdgeS003G016082F01AtanReduced = N3.frac (22344647806250000000) (306832460433573692389) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (306832460433573692389 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 306832460433573692388 rfl
  have hInt11 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt12 : (22344647806250000000 : Int) * 8 < (1 : Int) * 306832460433573692389 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 128075277983573692388 rfl
  have hBridge13 : q11EdgeS003G016082F01AtanReduced < ((1 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge9] using N3.lt hInt10 hInt11 hInt12
  simp only [atIdx, if_pos hBridge13, q11EdgeS003G016082F01AtanIndex]
theorem q11EdgeS003G016082F01AtanRatio_exact : (q11EdgeS003G016082F01AtanReduced - (q11EdgeS003G016082F01AtanIndex : Rat) / 4) / (1 + q11EdgeS003G016082F01AtanReduced * ((q11EdgeS003G016082F01AtanIndex : Rat) / 4)) = q11EdgeS003G016082F01AtanRatio := by
  have hBridge1 : q11EdgeS003G016082F01AtanReduced = N3.frac (22344647806250000000) (306832460433573692389) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge3 : (q11EdgeS003G016082F01AtanIndex : Rat) = (0 : Rat) := by simp only [q11EdgeS003G016082F01AtanIndex, Nat.cast_zero]
  have hBridge4 : (q11EdgeS003G016082F01AtanIndex : Rat) = N3.frac (0) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (0 : Int) * 1 * (1 : Int) = (0 : Int) * 1 * (4 : Int) := rfl
  have hBridge11 : ((q11EdgeS003G016082F01AtanIndex : Rat) / (4 : Rat)) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (306832460433573692389 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (306832460433573692389 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : ((22344647806250000000 : Int) * 1 - (0 : Int) * 306832460433573692389) * (306832460433573692389 : Int) = (22344647806250000000 : Int) * 306832460433573692389 * 1 := rfl
  have hBridge16 : (q11EdgeS003G016082F01AtanReduced - ((q11EdgeS003G016082F01AtanIndex : Rat) / (4 : Rat))) = N3.frac (22344647806250000000) (306832460433573692389) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (306832460433573692389 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (22344647806250000000 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 306832460433573692389 * 1 := rfl
  have hBridge22 : (q11EdgeS003G016082F01AtanReduced * ((q11EdgeS003G016082F01AtanIndex : Rat) / (4 : Rat))) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : ((1 : Int) * 1 + (0 : Int) * 1) * (1 : Int) = (1 : Int) * 1 * 1 := rfl
  have hBridge27 : ((1 : Rat) + (q11EdgeS003G016082F01AtanReduced * ((q11EdgeS003G016082F01AtanIndex : Rat) / (4 : Rat)))) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (306832460433573692389 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (306832460433573692389 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (22344647806250000000 : Int) * 1 * (306832460433573692389 : Int) = (22344647806250000000 : Int) * 306832460433573692389 * (1 : Int) := rfl
  have hBridge33 : ((q11EdgeS003G016082F01AtanReduced - ((q11EdgeS003G016082F01AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS003G016082F01AtanReduced * ((q11EdgeS003G016082F01AtanIndex : Rat) / (4 : Rat))))) = N3.frac (22344647806250000000) (306832460433573692389) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS003G016082F01AtanRatio = N3.frac (22344647806250000000) (306832460433573692389) := rfl
  have hInt35 : (306832460433573692389 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (306832460433573692389 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (22344647806250000000 : Int) * 306832460433573692389 = (22344647806250000000 : Int) * 306832460433573692389 := rfl
  have hBridge38 : ((q11EdgeS003G016082F01AtanReduced - ((q11EdgeS003G016082F01AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS003G016082F01AtanReduced * ((q11EdgeS003G016082F01AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS003G016082F01AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS003G016082F01AtanDown_exact : rdn q11EdgeS003G016082F01AtanRatio = q11EdgeS003G016082F01AtanDown := by
  have hBridge1 : q11EdgeS003G016082F01AtanRatio = N3.frac (22344647806250000000) (306832460433573692389) := rfl
  have hInt2 : 0 < (306832460433573692389 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : (80070407305 : Int) * 306832460433573692389 ≤ (22344647806250000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 219822520079991498355 rfl
  have hInt4 : (22344647806250000000 : Int) * 1099511627776 < ((80070407305 : Int)+1) * 306832460433573692389 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 87009940353582194033 rfl
  have hBridge5 : (rdn q11EdgeS003G016082F01AtanRatio) = N3.frac (80070407305) 1099511627776 := root129_rdn_cert (80070407305 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS003G016082F01AtanDown = N3.frac (80070407305) (1099511627776) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (80070407305 : Int) * 1099511627776 = (80070407305 : Int) * 1099511627776 := rfl
  have hBridge10 : (rdn q11EdgeS003G016082F01AtanRatio) = q11EdgeS003G016082F01AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS003G016082F01AtanUp_exact : rup q11EdgeS003G016082F01AtanRatio = q11EdgeS003G016082F01AtanUp := by
  have hBridge1 : q11EdgeS003G016082F01AtanRatio = N3.frac (22344647806250000000) (306832460433573692389) := rfl
  have hInt2 : 0 < (306832460433573692389 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : ((80070407306 : Int)-1) * 306832460433573692389 < (22344647806250000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 219822520079991498354 rfl
  have hInt4 : (22344647806250000000 : Int) * 1099511627776 ≤ (80070407306 : Int) * 306832460433573692389 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 87009940353582194034 rfl
  have hBridge5 : (rup q11EdgeS003G016082F01AtanRatio) = N3.frac (80070407306) 1099511627776 := root129_rup_cert (80070407306 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS003G016082F01AtanUp = N3.frac (40035203653) (549755813888) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (80070407306 : Int) * 549755813888 = (40035203653 : Int) * 1099511627776 := rfl
  have hBridge10 : (rup q11EdgeS003G016082F01AtanRatio) = q11EdgeS003G016082F01AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS003G016082F01AtanH0 : Rat := ((255192255618221484712612727641593230348161756017269443932903200655699665528370916719564044331818478158943156051452751047399 : Rat) / (99 * 2 ^ 400))
def q11EdgeS003G016082F01AtanH1 : Rat := ((70264129186570926224104218475377990706885136168043494502546761728546765685491566360850553603831113 : Rat) / (99 * 2 ^ 320))
def q11EdgeS003G016082F01AtanH2 : Rat := ((174257981981887168290875518710218350229801686677659160135578522210941345699 : Rat) / (495 * 2 ^ 240))
def q11EdgeS003G016082F01AtanH3 : Rat := ((144094443922619948216711831449546450697952283479199 : Rat) / (693 * 2 ^ 160))
def q11EdgeS003G016082F01AtanH4 : Rat := ((13240482584627023545500711 : Rat) / (99 * 2 ^ 80))
def q11EdgeS003G016082F01AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS003G016082F01AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS003G016082F01AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS003G016082F01AtanP1 : Rat := ((6411270125988597363025 : Rat) / (1 * 2 ^ 80))
def q11EdgeS003G016082F01AtanP2 : Rat := ((41104384628393845104409249002429983637150625 : Rat) / (1 * 2 ^ 160))
def q11EdgeS003G016082F01AtanP3 : Rat := ((263531313215166372104172023714324695861325535828459131299730640625 : Rat) / (1 * 2 ^ 240))
def q11EdgeS003G016082F01AtanP4 : Rat := ((1689570435678940219695140293399281840370386711003758709086525332738069780339668937890625 : Rat) / (1 * 2 ^ 320))
def q11EdgeS003G016082F01AtanP5 : Rat := ((10832292460021928399549590247471780223083634095774340266072824516505588283361748301760882280878299380869140625 : Rat) / (1 * 2 ^ 400))
def q11EdgeS003G016082F01AtanP6 : Rat := ((69448753044910122154414620059077264841191797756312243390573743979538518746298206619456790314311479768346051972360050679472900390625 : Rat) / (1 * 2 ^ 480))
theorem q11EdgeS003G016082F01AtanH6_exact : hsum (-q11EdgeS003G016082F01AtanDown ^ 2) 6 0 = q11EdgeS003G016082F01AtanH6 := by
  have hBridge1 : q11EdgeS003G016082F01AtanDown = N3.frac (80070407305) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (80070407305 : Int) * (80070407305 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (6411270125988597363025 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS003G016082F01AtanDown * q11EdgeS003G016082F01AtanDown) = N3.frac (6411270125988597363025) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G016082F01AtanDown ^ 2) = (q11EdgeS003G016082F01AtanDown * q11EdgeS003G016082F01AtanDown) := pow_two q11EdgeS003G016082F01AtanDown
  have hBridge8 : (q11EdgeS003G016082F01AtanDown ^ 2) = N3.frac (6411270125988597363025) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G016082F01AtanDown ^ 2)) = N3.frac (-6411270125988597363025) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (6411270125988597363025) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G016082F01AtanH6 = N3.frac (0) (1) := rfl
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge15 : (0 : Rat) = q11EdgeS003G016082F01AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS003G016082F01AtanH5_exact : hsum (-q11EdgeS003G016082F01AtanDown ^ 2) 5 1 = q11EdgeS003G016082F01AtanH5 := by
  have hBridge1 : q11EdgeS003G016082F01AtanDown = N3.frac (80070407305) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (80070407305 : Int) * (80070407305 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (6411270125988597363025 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS003G016082F01AtanDown * q11EdgeS003G016082F01AtanDown) = N3.frac (6411270125988597363025) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G016082F01AtanDown ^ 2) = (q11EdgeS003G016082F01AtanDown * q11EdgeS003G016082F01AtanDown) := pow_two q11EdgeS003G016082F01AtanDown
  have hBridge8 : (q11EdgeS003G016082F01AtanDown ^ 2) = N3.frac (6411270125988597363025) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G016082F01AtanDown ^ 2)) = N3.frac (-6411270125988597363025) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (6411270125988597363025) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G016082F01AtanH5 = N3.frac (1) (11) := rfl
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G016082F01AtanH6 = N3.frac (0) (1) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (-6411270125988597363025 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS003G016082F01AtanDown ^ 2)) * q11EdgeS003G016082F01AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS003G016082F01AtanDown ^ 2)) * q11EdgeS003G016082F01AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS003G016082F01AtanDown ^ 2)) * q11EdgeS003G016082F01AtanH6)) = q11EdgeS003G016082F01AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G016082F01AtanDown ^ 2) 5 0 q11EdgeS003G016082F01AtanH6 q11EdgeS003G016082F01AtanH5 q11EdgeS003G016082F01AtanH6_exact hBridge33
private theorem root158SharedFracBridge_233534b03e98d731 : q11EdgeS003G016082F01AtanH4 = N3.frac (13240482584627023545500711) (((99 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS003G016082F01AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G016082F01AtanH4_exact : hsum (-q11EdgeS003G016082F01AtanDown ^ 2) 4 2 = q11EdgeS003G016082F01AtanH4 := by
  have hBridge1 : q11EdgeS003G016082F01AtanDown = N3.frac (80070407305) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (80070407305 : Int) * (80070407305 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (6411270125988597363025 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS003G016082F01AtanDown * q11EdgeS003G016082F01AtanDown) = N3.frac (6411270125988597363025) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G016082F01AtanDown ^ 2) = (q11EdgeS003G016082F01AtanDown * q11EdgeS003G016082F01AtanDown) := pow_two q11EdgeS003G016082F01AtanDown
  have hBridge8 : (q11EdgeS003G016082F01AtanDown ^ 2) = N3.frac (6411270125988597363025) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G016082F01AtanDown ^ 2)) = N3.frac (-6411270125988597363025) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (6411270125988597363025) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G016082F01AtanH4 = N3.frac (13240482584627023545500711) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_233534b03e98d731
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G016082F01AtanH5 = N3.frac (1) (11) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-6411270125988597363025 : Int) * (1 : Int) * (((11 * 2 ^ 80 : Nat) : Int) : Int) = (-6411270125988597363025 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS003G016082F01AtanDown ^ 2)) * q11EdgeS003G016082F01AtanH5) = N3.frac (-6411270125988597363025) (((11 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 80 : Nat) : Int) + (-6411270125988597363025 : Int) * 9) * (((99 * 2 ^ 80 : Nat) : Int) : Int) = (13240482584627023545500711 : Int) * 9 * ((11 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS003G016082F01AtanDown ^ 2)) * q11EdgeS003G016082F01AtanH5)) = N3.frac (13240482584627023545500711) (((99 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (13240482584627023545500711 : Int) * ((99 * 2 ^ 80 : Nat) : Int) = (13240482584627023545500711 : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS003G016082F01AtanDown ^ 2)) * q11EdgeS003G016082F01AtanH5)) = q11EdgeS003G016082F01AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G016082F01AtanDown ^ 2) 4 1 q11EdgeS003G016082F01AtanH5 q11EdgeS003G016082F01AtanH4 q11EdgeS003G016082F01AtanH5_exact hBridge33
private theorem root158SharedFracBridge_5c22281b5a7eb4a4 : q11EdgeS003G016082F01AtanH3 = N3.frac (144094443922619948216711831449546450697952283479199) (((693 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS003G016082F01AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G016082F01AtanH3_exact : hsum (-q11EdgeS003G016082F01AtanDown ^ 2) 3 3 = q11EdgeS003G016082F01AtanH3 := by
  have hBridge1 : q11EdgeS003G016082F01AtanDown = N3.frac (80070407305) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (80070407305 : Int) * (80070407305 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (6411270125988597363025 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS003G016082F01AtanDown * q11EdgeS003G016082F01AtanDown) = N3.frac (6411270125988597363025) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G016082F01AtanDown ^ 2) = (q11EdgeS003G016082F01AtanDown * q11EdgeS003G016082F01AtanDown) := pow_two q11EdgeS003G016082F01AtanDown
  have hBridge8 : (q11EdgeS003G016082F01AtanDown ^ 2) = N3.frac (6411270125988597363025) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G016082F01AtanDown ^ 2)) = N3.frac (-6411270125988597363025) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (6411270125988597363025) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G016082F01AtanH3 = N3.frac (144094443922619948216711831449546450697952283479199) (((693 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_5c22281b5a7eb4a4
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G016082F01AtanH4 = N3.frac (13240482584627023545500711) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_233534b03e98d731
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((99 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt23 : (-6411270125988597363025 : Int) * (13240482584627023545500711 : Int) * (((99 * 2 ^ 160 : Nat) : Int) : Int) = (-84888310448491526493280998480795463997862610775 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS003G016082F01AtanDown ^ 2)) * q11EdgeS003G016082F01AtanH4) = N3.frac (-84888310448491526493280998480795463997862610775) (((99 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((99 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt27 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt28 : ((1 : Int) * ((99 * 2 ^ 160 : Nat) : Int) + (-84888310448491526493280998480795463997862610775 : Int) * 7) * (((693 * 2 ^ 160 : Nat) : Int) : Int) = (144094443922619948216711831449546450697952283479199 : Int) * 7 * ((99 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS003G016082F01AtanDown ^ 2)) * q11EdgeS003G016082F01AtanH4)) = N3.frac (144094443922619948216711831449546450697952283479199) (((693 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt31 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt32 : (144094443922619948216711831449546450697952283479199 : Int) * ((693 * 2 ^ 160 : Nat) : Int) = (144094443922619948216711831449546450697952283479199 : Int) * ((693 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS003G016082F01AtanDown ^ 2)) * q11EdgeS003G016082F01AtanH4)) = q11EdgeS003G016082F01AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G016082F01AtanDown ^ 2) 3 2 q11EdgeS003G016082F01AtanH4 q11EdgeS003G016082F01AtanH3 q11EdgeS003G016082F01AtanH4_exact hBridge33
private theorem root158SharedFracBridge_6f0bec0d12b706cf : q11EdgeS003G016082F01AtanH2 = N3.frac (174257981981887168290875518710218350229801686677659160135578522210941345699) (((495 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS003G016082F01AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G016082F01AtanH2_exact : hsum (-q11EdgeS003G016082F01AtanDown ^ 2) 2 4 = q11EdgeS003G016082F01AtanH2 := by
  have hBridge1 : q11EdgeS003G016082F01AtanDown = N3.frac (80070407305) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (80070407305 : Int) * (80070407305 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (6411270125988597363025 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS003G016082F01AtanDown * q11EdgeS003G016082F01AtanDown) = N3.frac (6411270125988597363025) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G016082F01AtanDown ^ 2) = (q11EdgeS003G016082F01AtanDown * q11EdgeS003G016082F01AtanDown) := pow_two q11EdgeS003G016082F01AtanDown
  have hBridge8 : (q11EdgeS003G016082F01AtanDown ^ 2) = N3.frac (6411270125988597363025) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G016082F01AtanDown ^ 2)) = N3.frac (-6411270125988597363025) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (6411270125988597363025) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G016082F01AtanH2 = N3.frac (174257981981887168290875518710218350229801686677659160135578522210941345699) (((495 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_6f0bec0d12b706cf
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G016082F01AtanH3 = N3.frac (144094443922619948216711831449546450697952283479199) (((693 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_5c22281b5a7eb4a4
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt22 : (((99 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt23 : (-6411270125988597363025 : Int) * (144094443922619948216711831449546450697952283479199 : Int) * (((99 * 2 ^ 240 : Nat) : Int) : Int) = (-131975486234576067574186772666116567423843822605423343692098343405602425 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((693 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS003G016082F01AtanDown ^ 2)) * q11EdgeS003G016082F01AtanH3) = N3.frac (-131975486234576067574186772666116567423843822605423343692098343405602425) (((99 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((99 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt27 : (((495 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt28 : ((1 : Int) * ((99 * 2 ^ 240 : Nat) : Int) + (-131975486234576067574186772666116567423843822605423343692098343405602425 : Int) * 5) * (((495 * 2 ^ 240 : Nat) : Int) : Int) = (174257981981887168290875518710218350229801686677659160135578522210941345699 : Int) * 5 * ((99 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS003G016082F01AtanDown ^ 2)) * q11EdgeS003G016082F01AtanH3)) = N3.frac (174257981981887168290875518710218350229801686677659160135578522210941345699) (((495 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((495 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt31 : (((495 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt32 : (174257981981887168290875518710218350229801686677659160135578522210941345699 : Int) * ((495 * 2 ^ 240 : Nat) : Int) = (174257981981887168290875518710218350229801686677659160135578522210941345699 : Int) * ((495 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS003G016082F01AtanDown ^ 2)) * q11EdgeS003G016082F01AtanH3)) = q11EdgeS003G016082F01AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G016082F01AtanDown ^ 2) 2 3 q11EdgeS003G016082F01AtanH3 q11EdgeS003G016082F01AtanH2 q11EdgeS003G016082F01AtanH3_exact hBridge33
private theorem root158SharedFracBridge_455941f27e249e40 : q11EdgeS003G016082F01AtanH1 = N3.frac (70264129186570926224104218475377990706885136168043494502546761728546765685491566360850553603831113) (((99 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS003G016082F01AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G016082F01AtanH1_exact : hsum (-q11EdgeS003G016082F01AtanDown ^ 2) 1 5 = q11EdgeS003G016082F01AtanH1 := by
  have hBridge1 : q11EdgeS003G016082F01AtanDown = N3.frac (80070407305) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (80070407305 : Int) * (80070407305 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (6411270125988597363025 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS003G016082F01AtanDown * q11EdgeS003G016082F01AtanDown) = N3.frac (6411270125988597363025) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G016082F01AtanDown ^ 2) = (q11EdgeS003G016082F01AtanDown * q11EdgeS003G016082F01AtanDown) := pow_two q11EdgeS003G016082F01AtanDown
  have hBridge8 : (q11EdgeS003G016082F01AtanDown ^ 2) = N3.frac (6411270125988597363025) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G016082F01AtanDown ^ 2)) = N3.frac (-6411270125988597363025) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (6411270125988597363025) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G016082F01AtanH1 = N3.frac (70264129186570926224104218475377990706885136168043494502546761728546765685491566360850553603831113) (((99 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_455941f27e249e40
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G016082F01AtanH2 = N3.frac (174257981981887168290875518710218350229801686677659160135578522210941345699) (((495 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_6f0bec0d12b706cf
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((495 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt22 : (((99 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt23 : (-6411270125988597363025 : Int) * (174257981981887168290875518710218350229801686677659160135578522210941345699 : Int) * (((99 * 2 ^ 320 : Nat) : Int) : Int) = (-223442998819106494931497828217229075004113069726046905705611329586485265269571789907195265075895 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((495 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS003G016082F01AtanDown ^ 2)) * q11EdgeS003G016082F01AtanH2) = N3.frac (-223442998819106494931497828217229075004113069726046905705611329586485265269571789907195265075895) (((99 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((99 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt27 : (((99 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((99 * 2 ^ 320 : Nat) : Int) + (-223442998819106494931497828217229075004113069726046905705611329586485265269571789907195265075895 : Int) * 3) * (((99 * 2 ^ 320 : Nat) : Int) : Int) = (70264129186570926224104218475377990706885136168043494502546761728546765685491566360850553603831113 : Int) * 3 * ((99 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS003G016082F01AtanDown ^ 2)) * q11EdgeS003G016082F01AtanH2)) = N3.frac (70264129186570926224104218475377990706885136168043494502546761728546765685491566360850553603831113) (((99 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (70264129186570926224104218475377990706885136168043494502546761728546765685491566360850553603831113 : Int) * ((99 * 2 ^ 320 : Nat) : Int) = (70264129186570926224104218475377990706885136168043494502546761728546765685491566360850553603831113 : Int) * ((99 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS003G016082F01AtanDown ^ 2)) * q11EdgeS003G016082F01AtanH2)) = q11EdgeS003G016082F01AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G016082F01AtanDown ^ 2) 1 4 q11EdgeS003G016082F01AtanH2 q11EdgeS003G016082F01AtanH1 q11EdgeS003G016082F01AtanH2_exact hBridge33
private theorem root158SharedFracBridge_0efae3e4cafd1c1e : q11EdgeS003G016082F01AtanH0 = N3.frac (255192255618221484712612727641593230348161756017269443932903200655699665528370916719564044331818478158943156051452751047399) (((99 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS003G016082F01AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G016082F01AtanH0_exact : hsum (-q11EdgeS003G016082F01AtanDown ^ 2) 0 6 = q11EdgeS003G016082F01AtanH0 := by
  have hBridge1 : q11EdgeS003G016082F01AtanDown = N3.frac (80070407305) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (80070407305 : Int) * (80070407305 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (6411270125988597363025 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS003G016082F01AtanDown * q11EdgeS003G016082F01AtanDown) = N3.frac (6411270125988597363025) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G016082F01AtanDown ^ 2) = (q11EdgeS003G016082F01AtanDown * q11EdgeS003G016082F01AtanDown) := pow_two q11EdgeS003G016082F01AtanDown
  have hBridge8 : (q11EdgeS003G016082F01AtanDown ^ 2) = N3.frac (6411270125988597363025) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G016082F01AtanDown ^ 2)) = N3.frac (-6411270125988597363025) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (6411270125988597363025) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G016082F01AtanH0 = N3.frac (255192255618221484712612727641593230348161756017269443932903200655699665528370916719564044331818478158943156051452751047399) (((99 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_0efae3e4cafd1c1e
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G016082F01AtanH1 = N3.frac (70264129186570926224104218475377990706885136168043494502546761728546765685491566360850553603831113) (((99 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_455941f27e249e40
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((99 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt23 : (-6411270125988597363025 : Int) * (70264129186570926224104218475377990706885136168043494502546761728546765685491566360850553603831113 : Int) * (((99 * 2 ^ 400 : Nat) : Int) : Int) = (-450482312382465663323270386704945210479117472823683837332075641824449051296361548770845642915167153211257973849250796825 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((99 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS003G016082F01AtanDown ^ 2)) * q11EdgeS003G016082F01AtanH1) = N3.frac (-450482312382465663323270386704945210479117472823683837332075641824449051296361548770845642915167153211257973849250796825) (((99 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((99 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt27 : (((99 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((99 * 2 ^ 400 : Nat) : Int) + (-450482312382465663323270386704945210479117472823683837332075641824449051296361548770845642915167153211257973849250796825 : Int) * 1) * (((99 * 2 ^ 400 : Nat) : Int) : Int) = (255192255618221484712612727641593230348161756017269443932903200655699665528370916719564044331818478158943156051452751047399 : Int) * 1 * ((99 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS003G016082F01AtanDown ^ 2)) * q11EdgeS003G016082F01AtanH1)) = N3.frac (255192255618221484712612727641593230348161756017269443932903200655699665528370916719564044331818478158943156051452751047399) (((99 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (255192255618221484712612727641593230348161756017269443932903200655699665528370916719564044331818478158943156051452751047399 : Int) * ((99 * 2 ^ 400 : Nat) : Int) = (255192255618221484712612727641593230348161756017269443932903200655699665528370916719564044331818478158943156051452751047399 : Int) * ((99 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS003G016082F01AtanDown ^ 2)) * q11EdgeS003G016082F01AtanH1)) = q11EdgeS003G016082F01AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G016082F01AtanDown ^ 2) 0 5 q11EdgeS003G016082F01AtanH1 q11EdgeS003G016082F01AtanH0 q11EdgeS003G016082F01AtanH1_exact hBridge33
theorem q11EdgeS003G016082F01AtanP0_exact : (q11EdgeS003G016082F01AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS003G016082F01AtanP0 := by
  have hBridge1 : q11EdgeS003G016082F01AtanP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS003G016082F01AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_f276d79a309e68dc : q11EdgeS003G016082F01AtanP1 = N3.frac (6411270125988597363025) (((1 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS003G016082F01AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G016082F01AtanP1_exact : (q11EdgeS003G016082F01AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS003G016082F01AtanP1 := by
  have hBridge1 : q11EdgeS003G016082F01AtanP1 = N3.frac (6411270125988597363025) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_f276d79a309e68dc
  have hBridge2 : q11EdgeS003G016082F01AtanP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS003G016082F01AtanDown = N3.frac (80070407305) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (80070407305 : Int) * (80070407305 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (6411270125988597363025 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS003G016082F01AtanDown * q11EdgeS003G016082F01AtanDown) = N3.frac (6411270125988597363025) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G016082F01AtanDown ^ 2) = (q11EdgeS003G016082F01AtanDown * q11EdgeS003G016082F01AtanDown) := pow_two q11EdgeS003G016082F01AtanDown
  have hBridge10 : (q11EdgeS003G016082F01AtanDown ^ 2) = N3.frac (6411270125988597363025) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (6411270125988597363025 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (6411270125988597363025 : Int) * 1 * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G016082F01AtanP0 * (q11EdgeS003G016082F01AtanDown ^ 2)) = N3.frac (6411270125988597363025) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (6411270125988597363025 : Int) * ((1 * 2 ^ 80 : Nat) : Int) = (6411270125988597363025 : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G016082F01AtanP0 * (q11EdgeS003G016082F01AtanDown ^ 2)) = q11EdgeS003G016082F01AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G016082F01AtanDown ^ 2) 0 q11EdgeS003G016082F01AtanP0 q11EdgeS003G016082F01AtanP1 q11EdgeS003G016082F01AtanP0_exact hBridge19
private theorem root158SharedFracBridge_04c73f572f0742f0 : q11EdgeS003G016082F01AtanP2 = N3.frac (41104384628393845104409249002429983637150625) (((1 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS003G016082F01AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G016082F01AtanP2_exact : (q11EdgeS003G016082F01AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS003G016082F01AtanP2 := by
  have hBridge1 : q11EdgeS003G016082F01AtanP2 = N3.frac (41104384628393845104409249002429983637150625) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_04c73f572f0742f0
  have hBridge2 : q11EdgeS003G016082F01AtanP1 = N3.frac (6411270125988597363025) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_f276d79a309e68dc
  have hBridge3 : q11EdgeS003G016082F01AtanDown = N3.frac (80070407305) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (80070407305 : Int) * (80070407305 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (6411270125988597363025 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS003G016082F01AtanDown * q11EdgeS003G016082F01AtanDown) = N3.frac (6411270125988597363025) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G016082F01AtanDown ^ 2) = (q11EdgeS003G016082F01AtanDown * q11EdgeS003G016082F01AtanDown) := pow_two q11EdgeS003G016082F01AtanDown
  have hBridge10 : (q11EdgeS003G016082F01AtanDown ^ 2) = N3.frac (6411270125988597363025) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (6411270125988597363025 : Int) * (6411270125988597363025 : Int) * (((1 * 2 ^ 160 : Nat) : Int) : Int) = (41104384628393845104409249002429983637150625 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G016082F01AtanP1 * (q11EdgeS003G016082F01AtanDown ^ 2)) = N3.frac (41104384628393845104409249002429983637150625) (((1 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (41104384628393845104409249002429983637150625 : Int) * ((1 * 2 ^ 160 : Nat) : Int) = (41104384628393845104409249002429983637150625 : Int) * ((1 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G016082F01AtanP1 * (q11EdgeS003G016082F01AtanDown ^ 2)) = q11EdgeS003G016082F01AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G016082F01AtanDown ^ 2) 1 q11EdgeS003G016082F01AtanP1 q11EdgeS003G016082F01AtanP2 q11EdgeS003G016082F01AtanP1_exact hBridge19
private theorem root158SharedFracBridge_5fbeb01bbf46b8d1 : q11EdgeS003G016082F01AtanP3 = N3.frac (263531313215166372104172023714324695861325535828459131299730640625) (((1 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS003G016082F01AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G016082F01AtanP3_exact : (q11EdgeS003G016082F01AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS003G016082F01AtanP3 := by
  have hBridge1 : q11EdgeS003G016082F01AtanP3 = N3.frac (263531313215166372104172023714324695861325535828459131299730640625) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_5fbeb01bbf46b8d1
  have hBridge2 : q11EdgeS003G016082F01AtanP2 = N3.frac (41104384628393845104409249002429983637150625) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_04c73f572f0742f0
  have hBridge3 : q11EdgeS003G016082F01AtanDown = N3.frac (80070407305) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (80070407305 : Int) * (80070407305 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (6411270125988597363025 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS003G016082F01AtanDown * q11EdgeS003G016082F01AtanDown) = N3.frac (6411270125988597363025) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G016082F01AtanDown ^ 2) = (q11EdgeS003G016082F01AtanDown * q11EdgeS003G016082F01AtanDown) := pow_two q11EdgeS003G016082F01AtanDown
  have hBridge10 : (q11EdgeS003G016082F01AtanDown ^ 2) = N3.frac (6411270125988597363025) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (41104384628393845104409249002429983637150625 : Int) * (6411270125988597363025 : Int) * (((1 * 2 ^ 240 : Nat) : Int) : Int) = (263531313215166372104172023714324695861325535828459131299730640625 : Int) * ((1 * 2 ^ 160 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G016082F01AtanP2 * (q11EdgeS003G016082F01AtanDown ^ 2)) = N3.frac (263531313215166372104172023714324695861325535828459131299730640625) (((1 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (263531313215166372104172023714324695861325535828459131299730640625 : Int) * ((1 * 2 ^ 240 : Nat) : Int) = (263531313215166372104172023714324695861325535828459131299730640625 : Int) * ((1 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G016082F01AtanP2 * (q11EdgeS003G016082F01AtanDown ^ 2)) = q11EdgeS003G016082F01AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G016082F01AtanDown ^ 2) 2 q11EdgeS003G016082F01AtanP2 q11EdgeS003G016082F01AtanP3 q11EdgeS003G016082F01AtanP2_exact hBridge19
private theorem root158SharedFracBridge_534c4849f53117b1 : q11EdgeS003G016082F01AtanP4 = N3.frac (1689570435678940219695140293399281840370386711003758709086525332738069780339668937890625) (((1 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS003G016082F01AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G016082F01AtanP4_exact : (q11EdgeS003G016082F01AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS003G016082F01AtanP4 := by
  have hBridge1 : q11EdgeS003G016082F01AtanP4 = N3.frac (1689570435678940219695140293399281840370386711003758709086525332738069780339668937890625) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_534c4849f53117b1
  have hBridge2 : q11EdgeS003G016082F01AtanP3 = N3.frac (263531313215166372104172023714324695861325535828459131299730640625) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_5fbeb01bbf46b8d1
  have hBridge3 : q11EdgeS003G016082F01AtanDown = N3.frac (80070407305) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (80070407305 : Int) * (80070407305 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (6411270125988597363025 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS003G016082F01AtanDown * q11EdgeS003G016082F01AtanDown) = N3.frac (6411270125988597363025) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G016082F01AtanDown ^ 2) = (q11EdgeS003G016082F01AtanDown * q11EdgeS003G016082F01AtanDown) := pow_two q11EdgeS003G016082F01AtanDown
  have hBridge10 : (q11EdgeS003G016082F01AtanDown ^ 2) = N3.frac (6411270125988597363025) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (263531313215166372104172023714324695861325535828459131299730640625 : Int) * (6411270125988597363025 : Int) * (((1 * 2 ^ 320 : Nat) : Int) : Int) = (1689570435678940219695140293399281840370386711003758709086525332738069780339668937890625 : Int) * ((1 * 2 ^ 240 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G016082F01AtanP3 * (q11EdgeS003G016082F01AtanDown ^ 2)) = N3.frac (1689570435678940219695140293399281840370386711003758709086525332738069780339668937890625) (((1 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (1689570435678940219695140293399281840370386711003758709086525332738069780339668937890625 : Int) * ((1 * 2 ^ 320 : Nat) : Int) = (1689570435678940219695140293399281840370386711003758709086525332738069780339668937890625 : Int) * ((1 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G016082F01AtanP3 * (q11EdgeS003G016082F01AtanDown ^ 2)) = q11EdgeS003G016082F01AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G016082F01AtanDown ^ 2) 3 q11EdgeS003G016082F01AtanP3 q11EdgeS003G016082F01AtanP4 q11EdgeS003G016082F01AtanP3_exact hBridge19
private theorem root158SharedFracBridge_179d7ac7e0b3487d : q11EdgeS003G016082F01AtanP5 = N3.frac (10832292460021928399549590247471780223083634095774340266072824516505588283361748301760882280878299380869140625) (((1 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS003G016082F01AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G016082F01AtanP5_exact : (q11EdgeS003G016082F01AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS003G016082F01AtanP5 := by
  have hBridge1 : q11EdgeS003G016082F01AtanP5 = N3.frac (10832292460021928399549590247471780223083634095774340266072824516505588283361748301760882280878299380869140625) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_179d7ac7e0b3487d
  have hBridge2 : q11EdgeS003G016082F01AtanP4 = N3.frac (1689570435678940219695140293399281840370386711003758709086525332738069780339668937890625) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_534c4849f53117b1
  have hBridge3 : q11EdgeS003G016082F01AtanDown = N3.frac (80070407305) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (80070407305 : Int) * (80070407305 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (6411270125988597363025 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS003G016082F01AtanDown * q11EdgeS003G016082F01AtanDown) = N3.frac (6411270125988597363025) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G016082F01AtanDown ^ 2) = (q11EdgeS003G016082F01AtanDown * q11EdgeS003G016082F01AtanDown) := pow_two q11EdgeS003G016082F01AtanDown
  have hBridge10 : (q11EdgeS003G016082F01AtanDown ^ 2) = N3.frac (6411270125988597363025) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1689570435678940219695140293399281840370386711003758709086525332738069780339668937890625 : Int) * (6411270125988597363025 : Int) * (((1 * 2 ^ 400 : Nat) : Int) : Int) = (10832292460021928399549590247471780223083634095774340266072824516505588283361748301760882280878299380869140625 : Int) * ((1 * 2 ^ 320 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G016082F01AtanP4 * (q11EdgeS003G016082F01AtanDown ^ 2)) = N3.frac (10832292460021928399549590247471780223083634095774340266072824516505588283361748301760882280878299380869140625) (((1 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (10832292460021928399549590247471780223083634095774340266072824516505588283361748301760882280878299380869140625 : Int) * ((1 * 2 ^ 400 : Nat) : Int) = (10832292460021928399549590247471780223083634095774340266072824516505588283361748301760882280878299380869140625 : Int) * ((1 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G016082F01AtanP4 * (q11EdgeS003G016082F01AtanDown ^ 2)) = q11EdgeS003G016082F01AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G016082F01AtanDown ^ 2) 4 q11EdgeS003G016082F01AtanP4 q11EdgeS003G016082F01AtanP5 q11EdgeS003G016082F01AtanP4_exact hBridge19
private theorem root158SharedFracBridge_991a9dacc43929f5 : q11EdgeS003G016082F01AtanP6 = N3.frac (69448753044910122154414620059077264841191797756312243390573743979538518746298206619456790314311479768346051972360050679472900390625) (((1 * 2 ^ 480 : Nat) : Int)) := by simp only [q11EdgeS003G016082F01AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G016082F01AtanP6_exact : (q11EdgeS003G016082F01AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS003G016082F01AtanP6 := by
  have hBridge1 : q11EdgeS003G016082F01AtanP6 = N3.frac (69448753044910122154414620059077264841191797756312243390573743979538518746298206619456790314311479768346051972360050679472900390625) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_991a9dacc43929f5
  have hBridge2 : q11EdgeS003G016082F01AtanP5 = N3.frac (10832292460021928399549590247471780223083634095774340266072824516505588283361748301760882280878299380869140625) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_179d7ac7e0b3487d
  have hBridge3 : q11EdgeS003G016082F01AtanDown = N3.frac (80070407305) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (80070407305 : Int) * (80070407305 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (6411270125988597363025 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS003G016082F01AtanDown * q11EdgeS003G016082F01AtanDown) = N3.frac (6411270125988597363025) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G016082F01AtanDown ^ 2) = (q11EdgeS003G016082F01AtanDown * q11EdgeS003G016082F01AtanDown) := pow_two q11EdgeS003G016082F01AtanDown
  have hBridge10 : (q11EdgeS003G016082F01AtanDown ^ 2) = N3.frac (6411270125988597363025) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (10832292460021928399549590247471780223083634095774340266072824516505588283361748301760882280878299380869140625 : Int) * (6411270125988597363025 : Int) * (((1 * 2 ^ 480 : Nat) : Int) : Int) = (69448753044910122154414620059077264841191797756312243390573743979538518746298206619456790314311479768346051972360050679472900390625 : Int) * ((1 * 2 ^ 400 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G016082F01AtanP5 * (q11EdgeS003G016082F01AtanDown ^ 2)) = N3.frac (69448753044910122154414620059077264841191797756312243390573743979538518746298206619456790314311479768346051972360050679472900390625) (((1 * 2 ^ 480 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (69448753044910122154414620059077264841191797756312243390573743979538518746298206619456790314311479768346051972360050679472900390625 : Int) * ((1 * 2 ^ 480 : Nat) : Int) = (69448753044910122154414620059077264841191797756312243390573743979538518746298206619456790314311479768346051972360050679472900390625 : Int) * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G016082F01AtanP5 * (q11EdgeS003G016082F01AtanDown ^ 2)) = q11EdgeS003G016082F01AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G016082F01AtanDown ^ 2) 5 q11EdgeS003G016082F01AtanP5 q11EdgeS003G016082F01AtanP6 q11EdgeS003G016082F01AtanP5_exact hBridge19
def q11EdgeS003G016082F01AtanSeries : QI := ⟨((321131223336784138794335297033139712476622452226491297230982048696716508570494345953732258116569922808943840643343817173023483850258451421193399306275056765285 : Rat) / (1287 * 2 ^ 520)), ((321131223340802930215000718836790556325347188735661886358102685242951925801240059308868123059787028932149541160259340802991402056361176101645766762860248315547 : Rat) / (1287 * 2 ^ 520))⟩
def q11EdgeS003G016082F01AtanShifted : QI := ⟨((321131223336784138794335297033139712476622452226491297230982048696716508570494345953732258116569922808943840643343817173023483850258451421193399306275056765285 : Rat) / (1287 * 2 ^ 520)), ((321131223340802930215000718836790556325347188735661886358102685242951925801240059308868123059787028932149541160259340802991402056361176101645766762860248315547 : Rat) / (1287 * 2 ^ 520))⟩
def q11EdgeS003G016082F01AtanPositive : QI := ⟨((631128053680675609400363187408551382479927111536480146683567042830950449937058517251823511382677963208061497427711953122652070253444124639179749111073010977766427808299874901 : Rat) / (122737884521484375 * 2 ^ 520)), ((631128053681058871218557854106541903015079451694009498090015888181640004379032432307581544194395861049601837485155929874037508131862552520533776616277619880862527369612232107 : Rat) / (122737884521484375 * 2 ^ 520))⟩
def q11EdgeS003G016082F01AtanValue : QI := ⟨((823589757699 : Rat) / 549755813888), ((205897439425 : Rat) / 137438953472)⟩
private theorem root158SharedFracBridge_f67181a7b3998705 : q11EdgeS003G016082F01AtanSeries.lo = N3.frac (321131223336784138794335297033139712476622452226491297230982048696716508570494345953732258116569922808943840643343817173023483850258451421193399306275056765285) (((1287 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS003G016082F01AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_9986e7742d601bfa : q11EdgeS003G016082F01AtanSeries.hi = N3.frac (321131223340802930215000718836790556325347188735661886358102685242951925801240059308868123059787028932149541160259340802991402056361176101645766762860248315547) (((1287 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS003G016082F01AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G016082F01AtanSeries_exact : atser q11EdgeS003G016082F01AtanRatio = q11EdgeS003G016082F01AtanSeries := by
  refine q11Atser082_exact q11EdgeS003G016082F01AtanRatio q11EdgeS003G016082F01AtanDown q11EdgeS003G016082F01AtanUp q11EdgeS003G016082F01AtanH0 q11EdgeS003G016082F01AtanP6 q11EdgeS003G016082F01AtanSeries
    q11EdgeS003G016082F01AtanDown_exact q11EdgeS003G016082F01AtanUp_exact q11EdgeS003G016082F01AtanH0_exact q11EdgeS003G016082F01AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G016082F01AtanDown = N3.frac (80070407305) (1099511627776) := rfl
  have hBridge5 : q11EdgeS003G016082F01AtanUp = N3.frac (40035203653) (549755813888) := rfl
  have hBridge6 : q11EdgeS003G016082F01AtanH0 = N3.frac (255192255618221484712612727641593230348161756017269443932903200655699665528370916719564044331818478158943156051452751047399) (((99 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_0efae3e4cafd1c1e
  have hBridge7 : q11EdgeS003G016082F01AtanP6 = N3.frac (69448753044910122154414620059077264841191797756312243390573743979538518746298206619456790314311479768346051972360050679472900390625) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_991a9dacc43929f5
  have hInt8 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt9 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt10 : (0 : Int) * 1099511627776 ≤ (80070407305 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 80070407305 rfl
  have hBridge11 : (0 : Rat) ≤ q11EdgeS003G016082F01AtanDown := by simpa only [hBridge1, hBridge4] using N3.le hInt8 hInt9 hInt10
  have hInt12 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((99 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt14 : (((99 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt15 : (80070407305 : Int) * (255192255618221484712612727641593230348161756017269443932903200655699665528370916719564044331818478158943156051452751047399 : Int) * (((99 * 2 ^ 440 : Nat) : Int) : Int) = (20433347848432668860640731972989402013107998762326798989638420367640015288608927334851727491681782117511825033381997313328003290849695 : Int) * 1099511627776 * ((99 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS003G016082F01AtanDown * q11EdgeS003G016082F01AtanH0) = N3.frac (20433347848432668860640731972989402013107998762326798989638420367640015288608927334851727491681782117511825033381997313328003290849695) (((99 * 2 ^ 440 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hInt17 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt19 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (80070407305 : Int) * (69448753044910122154414620059077264841191797756312243390573743979538518746298206619456790314311479768346051972360050679472900390625 : Int) * (((1 * 2 ^ 520 : Nat) : Int) : Int) = (5560789943130312438021282731977139758299583387973106463041533878080440781952475365010952338314899155688735427615567860015837136987037353515625 : Int) * 1099511627776 * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge21 : (q11EdgeS003G016082F01AtanDown * q11EdgeS003G016082F01AtanP6) = N3.frac (5560789943130312438021282731977139758299583387973106463041533878080440781952475365010952338314899155688735427615567860015837136987037353515625) (((1 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt23 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt26 : (13 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (5560789943130312438021282731977139758299583387973106463041533878080440781952475365010952338314899155688735427615567860015837136987037353515625 : Int) * 1 * (((13 * 2 ^ 520 : Nat) : Int) : Int) = (5560789943130312438021282731977139758299583387973106463041533878080440781952475365010952338314899155688735427615567860015837136987037353515625 : Int) * ((1 * 2 ^ 520 : Nat) : Int) * (13 : Int) := rfl
  have hBridge28 : ((q11EdgeS003G016082F01AtanDown * q11EdgeS003G016082F01AtanP6) / (13 : Rat)) = N3.frac (5560789943130312438021282731977139758299583387973106463041533878080440781952475365010952338314899155688735427615567860015837136987037353515625) (((13 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge21 hBridge22).trans (N3.div hInt23 hInt26 hInt24 hInt25 hInt27)
  have hInt29 : (((99 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt30 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt31 : (((1287 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1287 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1286)
  have hInt32 : ((20433347848432668860640731972989402013107998762326798989638420367640015288608927334851727491681782117511825033381997313328003290849695 : Int) * ((13 * 2 ^ 520 : Nat) : Int) - (5560789943130312438021282731977139758299583387973106463041533878080440781952475365010952338314899155688735427615567860015837136987037353515625 : Int) * ((99 * 2 ^ 440 : Nat) : Int)) * (((1287 * 2 ^ 520 : Nat) : Int) : Int) = (321131223336784138794335297033139712476622452226491297230982048696716508570494345953732258116569922808943840643343817173023483850258451421193399306275056765285 : Int) * ((99 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge33 : ((q11EdgeS003G016082F01AtanDown * q11EdgeS003G016082F01AtanH0) - ((q11EdgeS003G016082F01AtanDown * q11EdgeS003G016082F01AtanP6) / (13 : Rat))) = N3.frac (321131223336784138794335297033139712476622452226491297230982048696716508570494345953732258116569922808943840643343817173023483850258451421193399306275056765285) (((1287 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge28).trans (N3.sub hInt29 hInt30 hInt31 hInt32)
  have hInt34 : (((99 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt35 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt36 : (((1287 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1287 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1286)
  have hInt37 : ((20433347848432668860640731972989402013107998762326798989638420367640015288608927334851727491681782117511825033381997313328003290849695 : Int) * ((13 * 2 ^ 520 : Nat) : Int) + (5560789943130312438021282731977139758299583387973106463041533878080440781952475365010952338314899155688735427615567860015837136987037353515625 : Int) * ((99 * 2 ^ 440 : Nat) : Int)) * (((1287 * 2 ^ 520 : Nat) : Int) : Int) = (321131223336785239830744036835002440690603383700163440548492867371796190794202205881007084706692194977506826993376643542638151732694734556946522739671052859035 : Int) * ((99 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge38 : ((q11EdgeS003G016082F01AtanDown * q11EdgeS003G016082F01AtanH0) + ((q11EdgeS003G016082F01AtanDown * q11EdgeS003G016082F01AtanP6) / (13 : Rat))) = N3.frac (321131223336785239830744036835002440690603383700163440548492867371796190794202205881007084706692194977506826993376643542638151732694734556946522739671052859035) (((1287 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge28).trans (N3.add hInt34 hInt35 hInt36 hInt37)
  have hInt39 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((40035203653 : Int) * 1099511627776 - (80070407305 : Int) * 549755813888) * (1099511627776 : Int) = (1 : Int) * 549755813888 * 1099511627776 := rfl
  have hBridge43 : (q11EdgeS003G016082F01AtanUp - q11EdgeS003G016082F01AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (((1287 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1287 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1286)
  have hInt45 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (((1287 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1287 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1286)
  have hInt47 : ((321131223336785239830744036835002440690603383700163440548492867371796190794202205881007084706692194977506826993376643542638151732694734556946522739671052859035 : Int) * 1099511627776 + (1 : Int) * ((1287 * 2 ^ 520 : Nat) : Int)) * (((1287 * 2 ^ 520 : Nat) : Int) : Int) = (321131223340802930215000718836790556325347188735661886358102685242951925801240059308868123059787028932149541160259340802991402056361176101645766762860248315547 : Int) * ((1287 * 2 ^ 520 : Nat) : Int) * 1099511627776 := rfl
  have hBridge48 : (((q11EdgeS003G016082F01AtanDown * q11EdgeS003G016082F01AtanH0) + ((q11EdgeS003G016082F01AtanDown * q11EdgeS003G016082F01AtanP6) / (13 : Rat))) + (q11EdgeS003G016082F01AtanUp - q11EdgeS003G016082F01AtanDown)) = N3.frac (321131223340802930215000718836790556325347188735661886358102685242951925801240059308868123059787028932149541160259340802991402056361176101645766762860248315547) (((1287 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge38 hBridge43).trans (N3.add hInt44 hInt45 hInt46 hInt47)
  have hInt49 : (2 : Nat) * 6 + 1 = 13 := rfl
  have hBridge50 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt49
  have hBridge51 : q11EdgeS003G016082F01AtanSeries.lo = N3.frac (321131223336784138794335297033139712476622452226491297230982048696716508570494345953732258116569922808943840643343817173023483850258451421193399306275056765285) (((1287 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_f67181a7b3998705
  have hBridge52 : q11EdgeS003G016082F01AtanSeries.hi = N3.frac (321131223340802930215000718836790556325347188735661886358102685242951925801240059308868123059787028932149541160259340802991402056361176101645766762860248315547) (((1287 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_9986e7742d601bfa
  have hInt53 : (((1287 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1287 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1286)
  have hInt54 : (((1287 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1287 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1286)
  have hInt55 : (321131223336784138794335297033139712476622452226491297230982048696716508570494345953732258116569922808943840643343817173023483850258451421193399306275056765285 : Int) * ((1287 * 2 ^ 520 : Nat) : Int) = (321131223336784138794335297033139712476622452226491297230982048696716508570494345953732258116569922808943840643343817173023483850258451421193399306275056765285 : Int) * ((1287 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge56 : ((q11EdgeS003G016082F01AtanDown * q11EdgeS003G016082F01AtanH0) - ((q11EdgeS003G016082F01AtanDown * q11EdgeS003G016082F01AtanP6) / (13 : Rat))) = q11EdgeS003G016082F01AtanSeries.lo := by simpa only [hBridge33, hBridge51] using N3.eq hInt53 hInt54 hInt55
  have hInt57 : (((1287 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1287 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1286)
  have hInt58 : (((1287 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1287 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1286)
  have hInt59 : (321131223340802930215000718836790556325347188735661886358102685242951925801240059308868123059787028932149541160259340802991402056361176101645766762860248315547 : Int) * ((1287 * 2 ^ 520 : Nat) : Int) = (321131223340802930215000718836790556325347188735661886358102685242951925801240059308868123059787028932149541160259340802991402056361176101645766762860248315547 : Int) * ((1287 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge60 : (((q11EdgeS003G016082F01AtanDown * q11EdgeS003G016082F01AtanH0) + ((q11EdgeS003G016082F01AtanDown * q11EdgeS003G016082F01AtanP6) / (13 : Rat))) + (q11EdgeS003G016082F01AtanUp - q11EdgeS003G016082F01AtanDown)) = q11EdgeS003G016082F01AtanSeries.hi := by simpa only [hBridge48, hBridge52] using N3.eq hInt57 hInt58 hInt59
  simp only [q11QIFields082, q11AtserFinish082, abs_of_nonneg hBridge11, nAtan, hBridge50]
  exact ⟨hBridge56, hBridge60⟩
private theorem root158SharedFracBridge_e4dd3996b84f0acb : q11EdgeS003G016082F01AtanShifted.lo = N3.frac (321131223336784138794335297033139712476622452226491297230982048696716508570494345953732258116569922808943840643343817173023483850258451421193399306275056765285) (((1287 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS003G016082F01AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_8553aa4ab0abaaad : q11EdgeS003G016082F01AtanShifted.hi = N3.frac (321131223340802930215000718836790556325347188735661886358102685242951925801240059308868123059787028932149541160259340802991402056361176101645766762860248315547) (((1287 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS003G016082F01AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G016082F01AtanShifted_exact : atanS q11EdgeS003G016082F01AtanReduced = q11EdgeS003G016082F01AtanShifted := by
  refine q11AtanS082_exact q11EdgeS003G016082F01AtanReduced q11EdgeS003G016082F01AtanRatio q11EdgeS003G016082F01AtanIndex q11EdgeS003G016082F01AtanSeries q11EdgeS003G016082F01AtanShifted
    q11EdgeS003G016082F01AtanIndex_exact q11EdgeS003G016082F01AtanRatio_exact q11EdgeS003G016082F01AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G016082F01AtanSeries.lo = N3.frac (321131223336784138794335297033139712476622452226491297230982048696716508570494345953732258116569922808943840643343817173023483850258451421193399306275056765285) (((1287 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_f67181a7b3998705
  have hBridge5 : q11EdgeS003G016082F01AtanSeries.hi = N3.frac (321131223340802930215000718836790556325347188735661886358102685242951925801240059308868123059787028932149541160259340802991402056361176101645766762860248315547) (((1287 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_9986e7742d601bfa
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (((1287 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1287 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1286)
  have hInt8 : (((1287 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1287 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1286)
  have hInt9 : ((0 : Int) * ((1287 * 2 ^ 520 : Nat) : Int) + (321131223336784138794335297033139712476622452226491297230982048696716508570494345953732258116569922808943840643343817173023483850258451421193399306275056765285 : Int) * 1) * (((1287 * 2 ^ 520 : Nat) : Int) : Int) = (321131223336784138794335297033139712476622452226491297230982048696716508570494345953732258116569922808943840643343817173023483850258451421193399306275056765285 : Int) * 1 * ((1287 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge10 : ((0 : Rat) + q11EdgeS003G016082F01AtanSeries.lo) = N3.frac (321131223336784138794335297033139712476622452226491297230982048696716508570494345953732258116569922808943840643343817173023483850258451421193399306275056765285) (((1287 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge4).trans (N3.add hInt6 hInt7 hInt8 hInt9)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1287 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1287 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1286)
  have hInt13 : (((1287 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1287 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1286)
  have hInt14 : ((0 : Int) * ((1287 * 2 ^ 520 : Nat) : Int) + (321131223340802930215000718836790556325347188735661886358102685242951925801240059308868123059787028932149541160259340802991402056361176101645766762860248315547 : Int) * 1) * (((1287 * 2 ^ 520 : Nat) : Int) : Int) = (321131223340802930215000718836790556325347188735661886358102685242951925801240059308868123059787028932149541160259340802991402056361176101645766762860248315547 : Int) * 1 * ((1287 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge15 : ((0 : Rat) + q11EdgeS003G016082F01AtanSeries.hi) = N3.frac (321131223340802930215000718836790556325347188735661886358102685242951925801240059308868123059787028932149541160259340802991402056361176101645766762860248315547) (((1287 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge5).trans (N3.add hInt11 hInt12 hInt13 hInt14)
  have hBridge16 : q11EdgeS003G016082F01AtanShifted.lo = N3.frac (321131223336784138794335297033139712476622452226491297230982048696716508570494345953732258116569922808943840643343817173023483850258451421193399306275056765285) (((1287 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_e4dd3996b84f0acb
  have hBridge17 : q11EdgeS003G016082F01AtanShifted.hi = N3.frac (321131223340802930215000718836790556325347188735661886358102685242951925801240059308868123059787028932149541160259340802991402056361176101645766762860248315547) (((1287 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_8553aa4ab0abaaad
  have hInt18 : (((1287 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1287 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1286)
  have hInt19 : (((1287 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1287 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1286)
  have hInt20 : (321131223336784138794335297033139712476622452226491297230982048696716508570494345953732258116569922808943840643343817173023483850258451421193399306275056765285 : Int) * ((1287 * 2 ^ 520 : Nat) : Int) = (321131223336784138794335297033139712476622452226491297230982048696716508570494345953732258116569922808943840643343817173023483850258451421193399306275056765285 : Int) * ((1287 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge21 : ((0 : Rat) + q11EdgeS003G016082F01AtanSeries.lo) = q11EdgeS003G016082F01AtanShifted.lo := by simpa only [hBridge10, hBridge16] using N3.eq hInt18 hInt19 hInt20
  have hInt22 : (((1287 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1287 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1286)
  have hInt23 : (((1287 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1287 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1286)
  have hInt24 : (321131223340802930215000718836790556325347188735661886358102685242951925801240059308868123059787028932149541160259340802991402056361176101645766762860248315547 : Int) * ((1287 * 2 ^ 520 : Nat) : Int) = (321131223340802930215000718836790556325347188735661886358102685242951925801240059308868123059787028932149541160259340802991402056361176101645766762860248315547 : Int) * ((1287 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge25 : ((0 : Rat) + q11EdgeS003G016082F01AtanSeries.hi) = q11EdgeS003G016082F01AtanShifted.hi := by simpa only [hBridge15, hBridge17] using N3.eq hInt22 hInt23 hInt24
  simp only [q11QIFields082, q11EdgeS003G016082F01AtanIndex, atTab, add, pt]
  exact ⟨hBridge21, hBridge25⟩
private theorem root158SharedFracBridge_0744e0d64fe208a1 : q11EdgeS003G016082F01AtanPositive.lo = N3.frac (631128053680675609400363187408551382479927111536480146683567042830950449937058517251823511382677963208061497427711953122652070253444124639179749111073010977766427808299874901) (((122737884521484375 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS003G016082F01AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_01b2f2a0b912fa7d : q11EdgeS003G016082F01AtanPositive.hi = N3.frac (631128053681058871218557854106541903015079451694009498090015888181640004379032432307581544194395861049601837485155929874037508131862552520533776616277619880862527369612232107) (((122737884521484375 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS003G016082F01AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G016082F01AtanPositive_exact : atanP q11EdgeS003G016082F01AtanMagnitude = q11EdgeS003G016082F01AtanPositive := by
  refine q11AtanP082_exact q11EdgeS003G016082F01AtanMagnitude q11EdgeS003G016082F01AtanReduced q11EdgeS003G016082F01AtanShifted q11EdgeS003G016082F01AtanPositive
    q11EdgeS003G016082F01AtanReduced_exact q11EdgeS003G016082F01AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G016082F01AtanMagnitude = N3.frac (306832460433573692389) (22344647806250000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (22344647806250000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 22344647806249999999 rfl
  have hInt7 : (1 : Int) * 22344647806250000000 < (306832460433573692389 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 284487812627323692388 rfl
  have hBridge8 : (1 : Rat) < q11EdgeS003G016082F01AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS003G016082F01AtanShifted.lo = N3.frac (321131223336784138794335297033139712476622452226491297230982048696716508570494345953732258116569922808943840643343817173023483850258451421193399306275056765285) (((1287 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_e4dd3996b84f0acb
  have hBridge24 : q11EdgeS003G016082F01AtanShifted.hi = N3.frac (321131223340802930215000718836790556325347188735661886358102685242951925801240059308868123059787028932149541160259340802991402056361176101645766762860248315547) (((1287 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_8553aa4ab0abaaad
  have hInt25 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (((1287 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1287 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1286)
  have hInt32 : (((122737884521484375 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 122737884521484375 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 122737884521484374)
  have hInt33 : ((157079632679489661923 : Int) * ((1287 * 2 ^ 520 : Nat) : Int) - (321131223340802930215000718836790556325347188735661886358102685242951925801240059308868123059787028932149541160259340802991402056361176101645766762860248315547 : Int) * 100000000000000000000) * (((122737884521484375 * 2 ^ 520 : Nat) : Int) : Int) = (631128053680675609400363187408551382479927111536480146683567042830950449937058517251823511382677963208061497427711953122652070253444124639179749111073010977766427808299874901 : Int) * 100000000000000000000 * ((1287 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS003G016082F01AtanShifted.hi) = N3.frac (631128053680675609400363187408551382479927111536480146683567042830950449937058517251823511382677963208061497427711953122652070253444124639179749111073010977766427808299874901) (((122737884521484375 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (((1287 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1287 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1286)
  have hInt42 : (((122737884521484375 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 122737884521484375 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 122737884521484374)
  have hInt43 : ((314159265358979323847 : Int) * ((1287 * 2 ^ 520 : Nat) : Int) - (321131223336784138794335297033139712476622452226491297230982048696716508570494345953732258116569922808943840643343817173023483850258451421193399306275056765285 : Int) * 200000000000000000000) * (((122737884521484375 * 2 ^ 520 : Nat) : Int) : Int) = (631128053681058871218557854106541903015079451694009498090015888181640004379032432307581544194395861049601837485155929874037508131862552520533776616277619880862527369612232107 : Int) * 200000000000000000000 * ((1287 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS003G016082F01AtanShifted.lo) = N3.frac (631128053681058871218557854106541903015079451694009498090015888181640004379032432307581544194395861049601837485155929874037508131862552520533776616277619880862527369612232107) (((122737884521484375 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS003G016082F01AtanPositive.lo = N3.frac (631128053680675609400363187408551382479927111536480146683567042830950449937058517251823511382677963208061497427711953122652070253444124639179749111073010977766427808299874901) (((122737884521484375 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_0744e0d64fe208a1
  have hBridge46 : q11EdgeS003G016082F01AtanPositive.hi = N3.frac (631128053681058871218557854106541903015079451694009498090015888181640004379032432307581544194395861049601837485155929874037508131862552520533776616277619880862527369612232107) (((122737884521484375 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_01b2f2a0b912fa7d
  have hInt47 : (((122737884521484375 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 122737884521484375 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 122737884521484374)
  have hInt48 : (((122737884521484375 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 122737884521484375 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 122737884521484374)
  have hInt49 : (631128053680675609400363187408551382479927111536480146683567042830950449937058517251823511382677963208061497427711953122652070253444124639179749111073010977766427808299874901 : Int) * ((122737884521484375 * 2 ^ 520 : Nat) : Int) = (631128053680675609400363187408551382479927111536480146683567042830950449937058517251823511382677963208061497427711953122652070253444124639179749111073010977766427808299874901 : Int) * ((122737884521484375 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS003G016082F01AtanShifted.hi) = q11EdgeS003G016082F01AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((122737884521484375 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 122737884521484375 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 122737884521484374)
  have hInt52 : (((122737884521484375 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 122737884521484375 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 122737884521484374)
  have hInt53 : (631128053681058871218557854106541903015079451694009498090015888181640004379032432307581544194395861049601837485155929874037508131862552520533776616277619880862527369612232107 : Int) * ((122737884521484375 * 2 ^ 520 : Nat) : Int) = (631128053681058871218557854106541903015079451694009498090015888181640004379032432307581544194395861049601837485155929874037508131862552520533776616277619880862527369612232107 : Int) * ((122737884521484375 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS003G016082F01AtanShifted.lo) = q11EdgeS003G016082F01AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS003G016082F01AtanValue_exact : atanI q11EdgeS003G016082F01AtanArgument = q11EdgeS003G016082F01AtanValue := by
  refine q11AtanI082_exact q11EdgeS003G016082F01AtanArgument q11EdgeS003G016082F01AtanMagnitude q11EdgeS003G016082F01AtanPositive q11EdgeS003G016082F01AtanValue
    q11EdgeS003G016082F01AtanMagnitude_exact q11EdgeS003G016082F01AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G016082F01AtanArgument = N3.frac (306832460433573692389) (22344647806250000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (22344647806250000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 22344647806249999999 rfl
  have hInt7 : (0 : Int) * 22344647806250000000 ≤ (306832460433573692389 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 306832460433573692389 rfl
  have hBridge8 : (0 : Rat) ≤ q11EdgeS003G016082F01AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS003G016082F01AtanPositive.lo = N3.frac (631128053680675609400363187408551382479927111536480146683567042830950449937058517251823511382677963208061497427711953122652070253444124639179749111073010977766427808299874901) (((122737884521484375 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_0744e0d64fe208a1
  have hBridge10 : q11EdgeS003G016082F01AtanPositive.hi = N3.frac (631128053681058871218557854106541903015079451694009498090015888181640004379032432307581544194395861049601837485155929874037508131862552520533776616277619880862527369612232107) (((122737884521484375 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_01b2f2a0b912fa7d
  have hInt11 : 0 < ((122737884521484375 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 122737884521484375 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 122737884521484374)
  have hInt12 : (1647179515398 : Int) * ((122737884521484375 * 2 ^ 520 : Nat) : Int) ≤ (631128053680675609400363187408551382479927111536480146683567042830950449937058517251823511382677963208061497427711953122652070253444124639179749111073010977766427808299874901 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 372790775221103130124358159989300580528788908575174316937860736426957783447927077770881490096473101859111110632206551006203200436814428187959463085143286628587535535676850176 rfl
  have hInt13 : (631128053680675609400363187408551382479927111536480146683567042830950449937058517251823511382677963208061497427711953122652070253444124639179749111073010977766427808299874901 : Int) * 1099511627776 < ((1647179515398 : Int)+1) * ((122737884521484375 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 48494596015130328546339353992411430361492922750568121468638862647014636149354537442595370785870763166208005615010430132683060480641021898003918415609404571412464464323149823 rfl
  have hBridge14 : (rdn q11EdgeS003G016082F01AtanPositive.lo) = N3.frac (1647179515398) 1099511627776 := root129_rdn_cert (1647179515398 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((122737884521484375 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 122737884521484375 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 122737884521484374)
  have hInt16 : ((1647179515400 : Int)-1) * ((122737884521484375 * 2 ^ 520 : Nat) : Int) < (631128053681058871218557854106541903015079451694009498090015888181640004379032432307581544194395861049601837485155929874037508131862552520533776616277619880862527369612232107 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 372906229572477026202996867830492724379256504651516813743722705887896045338713920956968611879025444562596218227492834749690559781788759282991928565044870243696921888300204031 rfl
  have hInt17 : (631128053681058871218557854106541903015079451694009498090015888181640004379032432307581544194395861049601837485155929874037508131862552520533776616277619880862527369612232107 : Int) * 1099511627776 ≤ (1647179515400 : Int) * ((122737884521484375 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 48379141663756432467700646151219286511025326674225624662776893186076374258567694256508249003318420462722898019724146389195701135666690802971452935707820956303078111699795968 rfl
  have hBridge18 : (rup q11EdgeS003G016082F01AtanPositive.hi) = N3.frac (1647179515400) 1099511627776 := root129_rup_cert (1647179515400 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS003G016082F01AtanValue.lo = N3.frac (823589757699) (549755813888) := rfl
  have hBridge20 : q11EdgeS003G016082F01AtanValue.hi = N3.frac (205897439425) (137438953472) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1647179515398 : Int) * 549755813888 = (823589757699 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn q11EdgeS003G016082F01AtanPositive.lo) = q11EdgeS003G016082F01AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1647179515400 : Int) * 137438953472 = (205897439425 : Int) * 1099511627776 := rfl
  have hBridge28 : (rup q11EdgeS003G016082F01AtanPositive.hi) = q11EdgeS003G016082F01AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS003G016082F01 : EV := ⟨⟨((1973992045955 : Rat) / 1099511627776), ((246749005745 : Rat) / 137438953472)⟩, ⟨((1490011794141 : Rat) / 1099511627776), ((745005897071 : Rat) / 549755813888)⟩, ⟨((823589757699 : Rat) / 549755813888), ((205897439425 : Rat) / 137438953472)⟩⟩
theorem q11EdgeS003G016082F01AtU_exact : edge q11EdgeS003G016082F01U q11EdgeS003G016082Y = q11EdgeS003G016082F01 := by
  refine q11Edge082_exact q11EdgeS003G016082F01U q11EdgeS003G016082Y q11EdgeS003G016082F01LogArgument q11EdgeS003G016082F01AtanArgument q11EdgeS003G016082F01LogValue q11EdgeS003G016082F01AtanValue q11EdgeS003G016082F01
    q11EdgeS003G016082F01LogArgument_exact q11EdgeS003G016082F01AtanArgument_exact q11EdgeS003G016082F01LogValue_exact q11EdgeS003G016082F01AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G016082F01U = N3.frac (306832460433573692389) (79343669753721805000) := rfl
  have hBridge5 : q11EdgeS003G016082Y = N3.frac (4468929561250000) (15868733950744361) := rfl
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
  have hInt17 : 0 < (79343669753721805000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 79343669753721804999 rfl
  have hInt18 : (0 : Int) * 79343669753721805000 ≤ (306832460433573692389 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 306832460433573692389 rfl
  have hBridge19 : (0 : Rat) ≤ q11EdgeS003G016082F01U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt21 : 0 < (15868733950744361 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 15868733950744360 rfl
  have hInt22 : (0 : Int) * 15868733950744361 ≤ (4468929561250000 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 4468929561250000 rfl
  have hBridge23 : (0 : Rat) ≤ q11EdgeS003G016082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS003G016082F01LogValue.lo = N3.frac (1490011794141) (549755813888) := rfl
  have hBridge25 : q11EdgeS003G016082F01LogValue.hi = N3.frac (745005897071) (274877906944) := rfl
  have hInt26 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) * (1490011794141 : Int) * (1099511627776 : Int) = (1490011794141 : Int) * 2 * 549755813888 := rfl
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS003G016082F01LogValue.lo) = N3.frac (1490011794141) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1 : Int) * (745005897071 : Int) * (549755813888 : Int) = (745005897071 : Int) * 2 * 274877906944 := rfl
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS003G016082F01LogValue.hi) = N3.frac (745005897071) (549755813888) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS003G016082F01AtanValue.lo = N3.frac (823589757699) (549755813888) := rfl
  have hBridge37 : q11EdgeS003G016082F01AtanValue.hi = N3.frac (205897439425) (137438953472) := rfl
  have hInt38 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : ((1490011794141 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (390500166365 : Int) * 1099511627776 * 1 := rfl
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G016082F01LogValue.lo) - (1 : Rat)) = N3.frac (390500166365) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (79343669753721805000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt44 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (17447857496927207769962971136000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (306832460433573692389 : Int) * (390500166365 : Int) * (17447857496927207769962971136000 : Int) = (23963625369098561381878366859197 : Int) * 79343669753721805000 * 1099511627776 := rfl
  have hBridge47 : (q11EdgeS003G016082F01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G016082F01LogValue.lo) - (1 : Rat))) = N3.frac (23963625369098561381878366859197) (17447857496927207769962971136000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (15868733950744361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt50 : (545245546778975242811342848 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (4468929561250000 : Int) * (823589757699 : Int) * (545245546778975242811342848 : Int) = (230035288407736617472734375 : Int) * 15868733950744361 * 549755813888 := rfl
  have hBridge52 : (q11EdgeS003G016082Y * q11EdgeS003G016082F01AtanValue.lo) = N3.frac (230035288407736617472734375) (545245546778975242811342848) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (17447857496927207769962971136000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (545245546778975242811342848 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt55 : (17447857496927207769962971136000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt56 : ((23963625369098561381878366859197 : Int) * 545245546778975242811342848 + (230035288407736617472734375 : Int) * 17447857496927207769962971136000) * (17447857496927207769962971136000 : Int) = (31324754598146133141005866859197 : Int) * 17447857496927207769962971136000 * 545245546778975242811342848 := rfl
  have hBridge57 : ((q11EdgeS003G016082F01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G016082F01LogValue.lo) - (1 : Rat))) + (q11EdgeS003G016082Y * q11EdgeS003G016082F01AtanValue.lo)) = N3.frac (31324754598146133141005866859197) (17447857496927207769962971136000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt59 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt60 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt61 : ((745005897071 : Int) * 1 - (1 : Int) * 549755813888) * (549755813888 : Int) = (195250083183 : Int) * 549755813888 * 1 := rfl
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G016082F01LogValue.hi) - (1 : Rat)) = N3.frac (195250083183) (549755813888) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (79343669753721805000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt64 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt65 : (43619643742318019424907427840000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt66 : (306832460433573692389 : Int) * (195250083183 : Int) * (43619643742318019424907427840000 : Int) = (59909063422899819684912703994187 : Int) * 79343669753721805000 * 549755813888 := rfl
  have hBridge67 : (q11EdgeS003G016082F01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G016082F01LogValue.hi) - (1 : Rat))) = N3.frac (59909063422899819684912703994187) (43619643742318019424907427840000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (15868733950744361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : (136311386694743810702835712 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt71 : (4468929561250000 : Int) * (205897439425 : Int) * (136311386694743810702835712 : Int) = (57508822102003981392578125 : Int) * 15868733950744361 * 137438953472 := rfl
  have hBridge72 : (q11EdgeS003G016082Y * q11EdgeS003G016082F01AtanValue.hi) = N3.frac (57508822102003981392578125) (136311386694743810702835712) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (43619643742318019424907427840000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (136311386694743810702835712 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (43619643742318019424907427840000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : ((59909063422899819684912703994187 : Int) * 136311386694743810702835712 + (57508822102003981392578125 : Int) * 43619643742318019424907427840000) * (43619643742318019424907427840000 : Int) = (78311886495541093730537703994187 : Int) * 43619643742318019424907427840000 * 136311386694743810702835712 := rfl
  have hBridge77 : ((q11EdgeS003G016082F01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G016082F01LogValue.hi) - (1 : Rat))) + (q11EdgeS003G016082Y * q11EdgeS003G016082F01AtanValue.hi)) = N3.frac (78311886495541093730537703994187) (43619643742318019424907427840000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (17447857496927207769962971136000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt79 : (1973992045955 : Int) * 17447857496927207769962971136000 ≤ (31324754598146133141005866859197 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 771610252802016978375511375872 rfl
  have hInt80 : (31324754598146133141005866859197 : Int) * 1099511627776 < ((1973992045955 : Int)+1) * 17447857496927207769962971136000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 16676247244125190791587459760127 rfl
  have hBridge81 : (rdn ((q11EdgeS003G016082F01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G016082F01LogValue.lo) - (1 : Rat))) + (q11EdgeS003G016082Y * q11EdgeS003G016082F01AtanValue.lo))) = N3.frac (1973992045955) 1099511627776 := root129_rdn_cert (1973992045955 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (43619643742318019424907427840000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt83 : ((1973992045960 : Int)-1) * 43619643742318019424907427840000 < (78311886495541093730537703994187 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 20701579757181192332449113178111 rfl
  have hInt84 : (78311886495541093730537703994187 : Int) * 1099511627776 ≤ (1973992045960 : Int) * 43619643742318019424907427840000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 22918063985136827092458314661888 rfl
  have hBridge85 : (rup ((q11EdgeS003G016082F01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G016082F01LogValue.hi) - (1 : Rat))) + (q11EdgeS003G016082Y * q11EdgeS003G016082F01AtanValue.hi))) = N3.frac (1973992045960) 1099511627776 := root129_rup_cert (1973992045960 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS003G016082F01.g.lo = N3.frac (1973992045955) (1099511627776) := rfl
  have hInt87 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (1973992045955 : Int) * 1099511627776 = (1973992045955 : Int) * 1099511627776 := rfl
  have hBridge90 : (rdn ((q11EdgeS003G016082F01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G016082F01LogValue.lo) - (1 : Rat))) + (q11EdgeS003G016082Y * q11EdgeS003G016082F01AtanValue.lo))) = q11EdgeS003G016082F01.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS003G016082F01.g.hi = N3.frac (246749005745) (137438953472) := rfl
  have hInt92 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (1973992045960 : Int) * 137438953472 = (246749005745 : Int) * 1099511627776 := rfl
  have hBridge95 : (rup ((q11EdgeS003G016082F01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G016082F01LogValue.hi) - (1 : Rat))) + (q11EdgeS003G016082Y * q11EdgeS003G016082F01AtanValue.hi))) = q11EdgeS003G016082F01.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS003G016082F01.l.lo = N3.frac (1490011794141) (1099511627776) := rfl
  have hInt97 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (1490011794141 : Int) * 1099511627776 = (1490011794141 : Int) * 1099511627776 := rfl
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS003G016082F01LogValue.lo) = q11EdgeS003G016082F01.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS003G016082F01.l.hi = N3.frac (745005897071) (549755813888) := rfl
  have hInt102 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (745005897071 : Int) * 549755813888 = (745005897071 : Int) * 549755813888 := rfl
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS003G016082F01LogValue.hi) = q11EdgeS003G016082F01.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS003G016082F01.a.lo = N3.frac (823589757699) (549755813888) := rfl
  have hInt107 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (823589757699 : Int) * 549755813888 = (823589757699 : Int) * 549755813888 := rfl
  have hBridge110 : q11EdgeS003G016082F01AtanValue.lo = q11EdgeS003G016082F01.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS003G016082F01.a.hi = N3.frac (205897439425) (137438953472) := rfl
  have hInt112 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt113 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt114 : (205897439425 : Int) * 137438953472 = (205897439425 : Int) * 137438953472 := rfl
  have hBridge115 : q11EdgeS003G016082F01AtanValue.hi = q11EdgeS003G016082F01.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS003G016082F01_exact : edge (q11EdgeS003G016082X + frequencyEdge 1) q11EdgeS003G016082Y = q11EdgeS003G016082F01 := by
  rw [q11EdgeS003G016082F01U_exact]
  exact q11EdgeS003G016082F01AtU_exact

end Li2Lean.P0.Q11Data
end
