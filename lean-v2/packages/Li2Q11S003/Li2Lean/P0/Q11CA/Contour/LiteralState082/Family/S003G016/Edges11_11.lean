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
def q11EdgeS003G016082F02U : Rat := ((386176130187295497389 : Rat) / 79343669753721805000)
def q11EdgeS003G016082F02LogArgument : Rat := ((149631286812020353668836914982192905817321 : Rat) / 6295417929987668396101649332458025000000)
def q11EdgeS003G016082F02AtanArgument : Rat := ((386176130187295497389 : Rat) / 22344647806250000000)
theorem q11EdgeS003G016082F02U_exact : q11EdgeS003G016082X + frequencyEdge 2 = q11EdgeS003G016082F02U := by
  have hBridge1 : q11EdgeS003G016082X = N3.frac (187816955802990984889) (79343669753721805000) := rfl
  have hBridge2 : frequencyEdge 2 = N3.frac (5) (2) := by simp only [frequencyEdge, frequencyEdge2Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (79343669753721805000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (79343669753721805000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((187816955802990984889 : Int) * 2 + (5 : Int) * 79343669753721805000) * (79343669753721805000 : Int) = (386176130187295497389 : Int) * 79343669753721805000 * 2 := rfl
  have hBridge7 : (q11EdgeS003G016082X + frequencyEdge 2) = N3.frac (386176130187295497389) (79343669753721805000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge2).trans (N3.add hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS003G016082F02U = N3.frac (386176130187295497389) (79343669753721805000) := rfl
  have hInt9 : (79343669753721805000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (79343669753721805000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (386176130187295497389 : Int) * 79343669753721805000 = (386176130187295497389 : Int) * 79343669753721805000 := rfl
  have hBridge12 : (q11EdgeS003G016082X + frequencyEdge 2) = q11EdgeS003G016082F02U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS003G016082F02LogArgument_exact : q11EdgeS003G016082F02U ^ 2 + q11EdgeS003G016082Y ^ 2 = q11EdgeS003G016082F02LogArgument := by
  have hBridge1 : q11EdgeS003G016082F02U = N3.frac (386176130187295497389) (79343669753721805000) := rfl
  have hInt2 : (79343669753721805000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (79343669753721805000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (6295417929987668396101649332458025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (386176130187295497389 : Int) * (386176130187295497389 : Int) * (6295417929987668396101649332458025000000 : Int) = (149132003526435000731297852482192905817321 : Int) * 79343669753721805000 * 79343669753721805000 := rfl
  have hBridge6 : (q11EdgeS003G016082F02U * q11EdgeS003G016082F02U) = N3.frac (149132003526435000731297852482192905817321) (6295417929987668396101649332458025000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G016082F02U ^ 2) = (q11EdgeS003G016082F02U * q11EdgeS003G016082F02U) := pow_two q11EdgeS003G016082F02U
  have hBridge8 : (q11EdgeS003G016082F02U ^ 2) = N3.frac (149132003526435000731297852482192905817321) (6295417929987668396101649332458025000000) := hBridge7.trans hBridge6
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
  have hInt20 : ((149132003526435000731297852482192905817321 : Int) * 251816717199506735844065973298321 + (19971331423414117501562500000000 : Int) * 6295417929987668396101649332458025000000) * (6295417929987668396101649332458025000000 : Int) = (149631286812020353668836914982192905817321 : Int) * 6295417929987668396101649332458025000000 * 251816717199506735844065973298321 := rfl
  have hBridge21 : ((q11EdgeS003G016082F02U ^ 2) + (q11EdgeS003G016082Y ^ 2)) = N3.frac (149631286812020353668836914982192905817321) (6295417929987668396101649332458025000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS003G016082F02LogArgument = N3.frac (149631286812020353668836914982192905817321) (6295417929987668396101649332458025000000) := rfl
  have hInt23 : (6295417929987668396101649332458025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (6295417929987668396101649332458025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (149631286812020353668836914982192905817321 : Int) * 6295417929987668396101649332458025000000 = (149631286812020353668836914982192905817321 : Int) * 6295417929987668396101649332458025000000 := rfl
  have hBridge26 : ((q11EdgeS003G016082F02U ^ 2) + (q11EdgeS003G016082Y ^ 2)) = q11EdgeS003G016082F02LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS003G016082F02AtanArgument_exact : q11EdgeS003G016082F02U / q11EdgeS003G016082Y = q11EdgeS003G016082F02AtanArgument := by
  have hBridge1 : q11EdgeS003G016082F02U = N3.frac (386176130187295497389) (79343669753721805000) := rfl
  have hBridge2 : q11EdgeS003G016082Y = N3.frac (4468929561250000) (15868733950744361) := rfl
  have hInt3 : (79343669753721805000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (15868733950744361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (22344647806250000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4468929561250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (386176130187295497389 : Int) * 15868733950744361 * (22344647806250000000 : Int) = (386176130187295497389 : Int) * 79343669753721805000 * (4468929561250000 : Int) := rfl
  have hBridge8 : (q11EdgeS003G016082F02U / q11EdgeS003G016082Y) = N3.frac (386176130187295497389) (22344647806250000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS003G016082F02AtanArgument = N3.frac (386176130187295497389) (22344647806250000000) := rfl
  have hInt10 : (22344647806250000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (22344647806250000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (386176130187295497389 : Int) * 22344647806250000000 = (386176130187295497389 : Int) * 22344647806250000000 := rfl
  have hBridge13 : (q11EdgeS003G016082F02U / q11EdgeS003G016082Y) = q11EdgeS003G016082F02AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS003G016082F02LogK : Int := 5
def q11EdgeS003G016082F02LogDown : Rat := ((408336025003 : Rat) / 549755813888)
def q11EdgeS003G016082F02LogUp : Rat := ((816672050007 : Rat) / 1099511627776)
def q11EdgeS003G016082F02LogY : Rat := ((-141419788885 : Rat) / 958091838891)
theorem q11EdgeS003G016082F02LogK_exact : logRed q11EdgeS003G016082F02LogArgument = q11EdgeS003G016082F02LogK := by
  have hBridge1 : q11EdgeS003G016082F02LogArgument = N3.frac (149631286812020353668836914982192905817321) (6295417929987668396101649332458025000000) := rfl
  have hInt2 : (6295417929987668396101649332458025000000 : Nat) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.natNe0 _ rfl
  have hInt3 : (2049395095593715558641748233315336557081 : Int) * 149631286812020353668836914982192905817321 + (-48710606468112880758907002907638940681539 : Int) * 6295417929987668396101649332458025000000 = 1 := rfl
  have hBridge4 : q11EdgeS003G016082F02LogArgument.num = (149631286812020353668836914982192905817321 : Int) ∧ q11EdgeS003G016082F02LogArgument.den = (6295417929987668396101649332458025000000 : Nat) := N3.canonical hInt2 (2049395095593715558641748233315336557081) (-48710606468112880758907002907638940681539) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 136 ≤ 149631286812020353668836914982192905817321 := Nat.le_of_ble_eq_true rfl
  have hInt6 : (149631286812020353668836914982192905817321 : Nat) < 2 ^ (136 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge7 : Nat.log2 149631286812020353668836914982192905817321 = 136 := N3.log2 hInt5 hInt6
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
  have hInt21 : (149631286812020353668836914982192905817321 : Int) * 1 * (100726686879802694337626389319328400000000 : Int) = (149631286812020353668836914982192905817321 : Int) * 6295417929987668396101649332458025000000 * (16 : Int) := rfl
  have hBridge22 : (q11EdgeS003G016082F02LogArgument / pow2z (4 : Int)) = N3.frac (149631286812020353668836914982192905817321) (100726686879802694337626389319328400000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt40 : 0 < (100726686879802694337626389319328400000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 100726686879802694337626389319328399999999 rfl
  have hInt41 : (4 : Int) * 100726686879802694337626389319328400000000 < (149631286812020353668836914982192905817321 : Int) * 3 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 45987112916850283656005187669265117451962 rfl
  have hBridge42 : ((4 : Rat) / (3 : Rat)) < (q11EdgeS003G016082F02LogArgument / pow2z (4 : Int)) := by simpa only [hBridge30, hBridge22] using N3.lt hInt39 hInt40 hInt41
  have hInt43 : (136 : Int) - 132 = 4 := rfl
  have he : (Nat.log2 q11EdgeS003G016082F02LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS003G016082F02LogArgument.den : Int) = 4 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 149631286812020353668836914982192905817321 : Int) - (Nat.log2 6295417929987668396101649332458025000000 : Int)) = 4
    rw [hBridge7, hBridge10]
    exact hInt43
  exact root129_logRed_upper q11EdgeS003G016082F02LogArgument (4) he hBridge42
theorem q11EdgeS003G016082F02LogDown_exact : rdn (q11EdgeS003G016082F02LogArgument / pow2z q11EdgeS003G016082F02LogK) = q11EdgeS003G016082F02LogDown := by
  have hBridge1 : (32 : Rat) = N3.frac (32) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (32 : Int)
  have hInt2 : 0 ≤ (5 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 5 rfl
  have hInt3 : ((2 : Int) ^ 5) = 32 := rfl
  have hBridge4 : pow2z (5 : Int) = (32 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (5 : Int) = (32 : Rat) := hBridge4
  have hBridge6 : pow2z (5 : Int) = N3.frac (32) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS003G016082F02LogK = pow2z (5 : Int) := by simp only [q11EdgeS003G016082F02LogK]
  have hBridge8 : pow2z q11EdgeS003G016082F02LogK = N3.frac (32) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G016082F02LogArgument = N3.frac (149631286812020353668836914982192905817321) (6295417929987668396101649332458025000000) := rfl
  have hInt10 : (6295417929987668396101649332458025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (201453373759605388675252778638656800000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (32 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (149631286812020353668836914982192905817321 : Int) * 1 * (201453373759605388675252778638656800000000 : Int) = (149631286812020353668836914982192905817321 : Int) * 6295417929987668396101649332458025000000 * (32 : Int) := rfl
  have hBridge15 : (q11EdgeS003G016082F02LogArgument / pow2z q11EdgeS003G016082F02LogK) = N3.frac (149631286812020353668836914982192905817321) (201453373759605388675252778638656800000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (201453373759605388675252778638656800000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : (816672050006 : Int) * 201453373759605388675252778638656800000000 ≤ (149631286812020353668836914982192905817321 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 20160582642986705669469154970131605508096 rfl
  have hInt18 : (149631286812020353668836914982192905817321 : Int) * 1099511627776 < ((816672050006 : Int)+1) * 201453373759605388675252778638656800000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 181292791116618683005783623668525194491903 rfl
  have hBridge19 : (rdn (q11EdgeS003G016082F02LogArgument / pow2z q11EdgeS003G016082F02LogK)) = N3.frac (816672050006) 1099511627776 := root129_rdn_cert (816672050006 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS003G016082F02LogDown = N3.frac (408336025003) (549755813888) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (816672050006 : Int) * 549755813888 = (408336025003 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn (q11EdgeS003G016082F02LogArgument / pow2z q11EdgeS003G016082F02LogK)) = q11EdgeS003G016082F02LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS003G016082F02LogUp_exact : rup (q11EdgeS003G016082F02LogArgument / pow2z q11EdgeS003G016082F02LogK) = q11EdgeS003G016082F02LogUp := by
  have hBridge1 : (32 : Rat) = N3.frac (32) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (32 : Int)
  have hInt2 : 0 ≤ (5 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 5 rfl
  have hInt3 : ((2 : Int) ^ 5) = 32 := rfl
  have hBridge4 : pow2z (5 : Int) = (32 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (5 : Int) = (32 : Rat) := hBridge4
  have hBridge6 : pow2z (5 : Int) = N3.frac (32) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS003G016082F02LogK = pow2z (5 : Int) := by simp only [q11EdgeS003G016082F02LogK]
  have hBridge8 : pow2z q11EdgeS003G016082F02LogK = N3.frac (32) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G016082F02LogArgument = N3.frac (149631286812020353668836914982192905817321) (6295417929987668396101649332458025000000) := rfl
  have hInt10 : (6295417929987668396101649332458025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (201453373759605388675252778638656800000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (32 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (149631286812020353668836914982192905817321 : Int) * 1 * (201453373759605388675252778638656800000000 : Int) = (149631286812020353668836914982192905817321 : Int) * 6295417929987668396101649332458025000000 * (32 : Int) := rfl
  have hBridge15 : (q11EdgeS003G016082F02LogArgument / pow2z q11EdgeS003G016082F02LogK) = N3.frac (149631286812020353668836914982192905817321) (201453373759605388675252778638656800000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (201453373759605388675252778638656800000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : ((816672050007 : Int)-1) * 201453373759605388675252778638656800000000 < (149631286812020353668836914982192905817321 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 20160582642986705669469154970131605508095 rfl
  have hInt18 : (149631286812020353668836914982192905817321 : Int) * 1099511627776 ≤ (816672050007 : Int) * 201453373759605388675252778638656800000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 181292791116618683005783623668525194491904 rfl
  have hBridge19 : (rup (q11EdgeS003G016082F02LogArgument / pow2z q11EdgeS003G016082F02LogK)) = N3.frac (816672050007) 1099511627776 := root129_rup_cert (816672050007 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS003G016082F02LogUp = N3.frac (816672050007) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (816672050007 : Int) * 1099511627776 = (816672050007 : Int) * 1099511627776 := rfl
  have hBridge24 : (rup (q11EdgeS003G016082F02LogArgument / pow2z q11EdgeS003G016082F02LogK)) = q11EdgeS003G016082F02LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS003G016082F02LogY_exact : logCoordinate q11EdgeS003G016082F02LogDown = q11EdgeS003G016082F02LogY := by
  have hBridge1 : q11EdgeS003G016082F02LogDown = N3.frac (408336025003) (549755813888) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((408336025003 : Int) * 1 - (1 : Int) * 549755813888) * (549755813888 : Int) = (-141419788885 : Int) * 549755813888 * 1 := rfl
  have hBridge7 : (q11EdgeS003G016082F02LogDown - (1 : Rat)) = N3.frac (-141419788885) (549755813888) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : ((408336025003 : Int) * 1 + (1 : Int) * 549755813888) * (549755813888 : Int) = (958091838891 : Int) * 549755813888 * 1 := rfl
  have hBridge13 : (q11EdgeS003G016082F02LogDown + (1 : Rat)) = N3.frac (958091838891) (549755813888) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (958091838891 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (958091838891 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (-141419788885 : Int) * 549755813888 * (958091838891 : Int) = (-141419788885 : Int) * 549755813888 * (958091838891 : Int) := rfl
  have hBridge19 : ((q11EdgeS003G016082F02LogDown - (1 : Rat)) / (q11EdgeS003G016082F02LogDown + (1 : Rat))) = N3.frac (-141419788885) (958091838891) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS003G016082F02LogDown = ((q11EdgeS003G016082F02LogDown - (1 : Rat)) / (q11EdgeS003G016082F02LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS003G016082F02LogDown = N3.frac (-141419788885) (958091838891) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS003G016082F02LogY = N3.frac (-141419788885) (958091838891) := rfl
  have hInt23 : (958091838891 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (958091838891 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (-141419788885 : Int) * 958091838891 = (-141419788885 : Int) * 958091838891 := rfl
  have hBridge26 : logCoordinate q11EdgeS003G016082F02LogDown = q11EdgeS003G016082F02LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS003G016082F02LogH0 : Rat := ((16850978126410864059689649380826680060999577328896554558549939280448100145421434117696593390525186167071250634315550788884 : Rat) / 16727879011925448519547059159883266261315068650604622454588375830748858428175786948270611668851697442325785086714187343959)
def q11EdgeS003G016082F02LogH1 : Rat := ((6155092155495912459578176100203680064578661900534079218735844877006393252072830444945426217853093 : Rat) / 18223282051922334208103799152783274601728243399257008201365179717466584937991639369565901884730639)
def q11EdgeS003G016082F02LogH2 : Rat := ((20166648219361082922884644819792903971241247009288052747085653730088032544 : Rat) / 99261839623291837466170269452984587167298269246821966944719175636168754595)
def q11EdgeS003G016082F02LogH3 : Rat := ((3142872610640611568845993001080991572898638333357 : Rat) / 21627087321212255912319987815272819998458095076799)
def q11EdgeS003G016082F02LogH4 : Rat := ((380642062942200689892508 : Rat) / 3365779896414972300402897)
def q11EdgeS003G016082F02LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS003G016082F02LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS003G016082F02LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS003G016082F02LogP1 : Rat := ((19999556688277969543225 : Rat) / 917939971749537900109881)
def q11EdgeS003G016082F02LogP2 : Rat := ((399982267727644064618608974744560715143400625 : Rat) / 842613791735542438142337187608031947991873834161)
def q11EdgeS003G016082F02LogP3 : Rat := ((7999468037724993303284958169456819462712891951823820412104429515625 : Rat) / 773468880181494837398729372360918861043882617507703638530279290671444841)
def q11EdgeS003G016082F02LogP4 : Rat := ((159985814496548734599957300984440674727085329111331053815781305539269668783457489250390625 : Rat) / 709998002022948086030018148809737971495905586984039280572669339641555257324349585827242930573921)
def q11EdgeS003G016082F02LogP5 : Rat := ((3199645366344049781764598278513501364236460785761200784392172417344202773750987005033172650554386429684072265625 : Rat) / 651735545919173318943391915320127256934353324049530744983962694704500977721134556426127727357858341908796821560293013401)
def q11EdgeS003G016082F02LogP6 : Rat := ((63991488886583754882859755248711749225366452627532381673909983450110381657914315115733617622935647805171694545935201398733672119140625 : Rat) / 598254108609215617250095018128596948491474698124406386099495559622732900715545489058768802667215661084110069929557937099073803570123954505515281)
theorem q11EdgeS003G016082F02LogH6_exact : hsum (q11EdgeS003G016082F02LogY ^ 2) 6 0 = q11EdgeS003G016082F02LogH6 := by
  have hBridge1 : q11EdgeS003G016082F02LogY = N3.frac (-141419788885) (958091838891) := rfl
  have hInt2 : (958091838891 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (958091838891 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (917939971749537900109881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-141419788885 : Int) * (-141419788885 : Int) * (917939971749537900109881 : Int) = (19999556688277969543225 : Int) * 958091838891 * 958091838891 := rfl
  have hBridge6 : (q11EdgeS003G016082F02LogY * q11EdgeS003G016082F02LogY) = N3.frac (19999556688277969543225) (917939971749537900109881) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G016082F02LogY ^ 2) = (q11EdgeS003G016082F02LogY * q11EdgeS003G016082F02LogY) := pow_two q11EdgeS003G016082F02LogY
  have hBridge8 : (q11EdgeS003G016082F02LogY ^ 2) = N3.frac (19999556688277969543225) (917939971749537900109881) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G016082F02LogH6 = N3.frac (0) (1) := rfl
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge14 : (0 : Rat) = q11EdgeS003G016082F02LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS003G016082F02LogH5_exact : hsum (q11EdgeS003G016082F02LogY ^ 2) 5 1 = q11EdgeS003G016082F02LogH5 := by
  have hBridge1 : q11EdgeS003G016082F02LogY = N3.frac (-141419788885) (958091838891) := rfl
  have hInt2 : (958091838891 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (958091838891 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (917939971749537900109881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-141419788885 : Int) * (-141419788885 : Int) * (917939971749537900109881 : Int) = (19999556688277969543225 : Int) * 958091838891 * 958091838891 := rfl
  have hBridge6 : (q11EdgeS003G016082F02LogY * q11EdgeS003G016082F02LogY) = N3.frac (19999556688277969543225) (917939971749537900109881) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G016082F02LogY ^ 2) = (q11EdgeS003G016082F02LogY * q11EdgeS003G016082F02LogY) := pow_two q11EdgeS003G016082F02LogY
  have hBridge8 : (q11EdgeS003G016082F02LogY ^ 2) = N3.frac (19999556688277969543225) (917939971749537900109881) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G016082F02LogH5 = N3.frac (1) (11) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G016082F02LogH6 = N3.frac (0) (1) := rfl
  have hInt19 : (917939971749537900109881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (19999556688277969543225 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 917939971749537900109881 * 1 := rfl
  have hBridge23 : ((q11EdgeS003G016082F02LogY ^ 2) * q11EdgeS003G016082F02LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS003G016082F02LogY ^ 2) * q11EdgeS003G016082F02LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS003G016082F02LogY ^ 2) * q11EdgeS003G016082F02LogH6)) = q11EdgeS003G016082F02LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G016082F02LogY ^ 2) 5 0 q11EdgeS003G016082F02LogH6 q11EdgeS003G016082F02LogH5 q11EdgeS003G016082F02LogH6_exact hBridge32
theorem q11EdgeS003G016082F02LogH4_exact : hsum (q11EdgeS003G016082F02LogY ^ 2) 4 2 = q11EdgeS003G016082F02LogH4 := by
  have hBridge1 : q11EdgeS003G016082F02LogY = N3.frac (-141419788885) (958091838891) := rfl
  have hInt2 : (958091838891 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (958091838891 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (917939971749537900109881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-141419788885 : Int) * (-141419788885 : Int) * (917939971749537900109881 : Int) = (19999556688277969543225 : Int) * 958091838891 * 958091838891 := rfl
  have hBridge6 : (q11EdgeS003G016082F02LogY * q11EdgeS003G016082F02LogY) = N3.frac (19999556688277969543225) (917939971749537900109881) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G016082F02LogY ^ 2) = (q11EdgeS003G016082F02LogY * q11EdgeS003G016082F02LogY) := pow_two q11EdgeS003G016082F02LogY
  have hBridge8 : (q11EdgeS003G016082F02LogY ^ 2) = N3.frac (19999556688277969543225) (917939971749537900109881) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G016082F02LogH4 = N3.frac (380642062942200689892508) (3365779896414972300402897) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G016082F02LogH5 = N3.frac (1) (11) := rfl
  have hInt19 : (917939971749537900109881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (10097339689244916901208691 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (19999556688277969543225 : Int) * (1 : Int) * (10097339689244916901208691 : Int) = (19999556688277969543225 : Int) * 917939971749537900109881 * 11 := rfl
  have hBridge23 : ((q11EdgeS003G016082F02LogY ^ 2) * q11EdgeS003G016082F02LogH5) = N3.frac (19999556688277969543225) (10097339689244916901208691) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (10097339689244916901208691 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (3365779896414972300402897 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 10097339689244916901208691 + (19999556688277969543225 : Int) * 9) * (3365779896414972300402897 : Int) = (380642062942200689892508 : Int) * 9 * 10097339689244916901208691 := rfl
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS003G016082F02LogY ^ 2) * q11EdgeS003G016082F02LogH5)) = N3.frac (380642062942200689892508) (3365779896414972300402897) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (3365779896414972300402897 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (3365779896414972300402897 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (380642062942200689892508 : Int) * 3365779896414972300402897 = (380642062942200689892508 : Int) * 3365779896414972300402897 := rfl
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS003G016082F02LogY ^ 2) * q11EdgeS003G016082F02LogH5)) = q11EdgeS003G016082F02LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G016082F02LogY ^ 2) 4 1 q11EdgeS003G016082F02LogH5 q11EdgeS003G016082F02LogH4 q11EdgeS003G016082F02LogH5_exact hBridge32
theorem q11EdgeS003G016082F02LogH3_exact : hsum (q11EdgeS003G016082F02LogY ^ 2) 3 3 = q11EdgeS003G016082F02LogH3 := by
  have hBridge1 : q11EdgeS003G016082F02LogY = N3.frac (-141419788885) (958091838891) := rfl
  have hInt2 : (958091838891 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (958091838891 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (917939971749537900109881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-141419788885 : Int) * (-141419788885 : Int) * (917939971749537900109881 : Int) = (19999556688277969543225 : Int) * 958091838891 * 958091838891 := rfl
  have hBridge6 : (q11EdgeS003G016082F02LogY * q11EdgeS003G016082F02LogY) = N3.frac (19999556688277969543225) (917939971749537900109881) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G016082F02LogY ^ 2) = (q11EdgeS003G016082F02LogY * q11EdgeS003G016082F02LogY) := pow_two q11EdgeS003G016082F02LogY
  have hBridge8 : (q11EdgeS003G016082F02LogY ^ 2) = N3.frac (19999556688277969543225) (917939971749537900109881) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G016082F02LogH3 = N3.frac (3142872610640611568845993001080991572898638333357) (21627087321212255912319987815272819998458095076799) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G016082F02LogH4 = N3.frac (380642062942200689892508) (3365779896414972300402897) := rfl
  have hInt19 : (917939971749537900109881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (3365779896414972300402897 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (3089583903030322273188569687896117142636870725257 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (19999556688277969543225 : Int) * (380642062942200689892508 : Int) * (3089583903030322273188569687896117142636870725257 : Int) = (7612672515755613665346187597839204323109658300 : Int) * 917939971749537900109881 * 3365779896414972300402897 := rfl
  have hBridge23 : ((q11EdgeS003G016082F02LogY ^ 2) * q11EdgeS003G016082F02LogH4) = N3.frac (7612672515755613665346187597839204323109658300) (3089583903030322273188569687896117142636870725257) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (3089583903030322273188569687896117142636870725257 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (21627087321212255912319987815272819998458095076799 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 3089583903030322273188569687896117142636870725257 + (7612672515755613665346187597839204323109658300 : Int) * 7) * (21627087321212255912319987815272819998458095076799 : Int) = (3142872610640611568845993001080991572898638333357 : Int) * 7 * 3089583903030322273188569687896117142636870725257 := rfl
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS003G016082F02LogY ^ 2) * q11EdgeS003G016082F02LogH4)) = N3.frac (3142872610640611568845993001080991572898638333357) (21627087321212255912319987815272819998458095076799) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (21627087321212255912319987815272819998458095076799 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (21627087321212255912319987815272819998458095076799 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (3142872610640611568845993001080991572898638333357 : Int) * 21627087321212255912319987815272819998458095076799 = (3142872610640611568845993001080991572898638333357 : Int) * 21627087321212255912319987815272819998458095076799 := rfl
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS003G016082F02LogY ^ 2) * q11EdgeS003G016082F02LogH4)) = q11EdgeS003G016082F02LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G016082F02LogY ^ 2) 3 2 q11EdgeS003G016082F02LogH4 q11EdgeS003G016082F02LogH3 q11EdgeS003G016082F02LogH4_exact hBridge32
theorem q11EdgeS003G016082F02LogH2_exact : hsum (q11EdgeS003G016082F02LogY ^ 2) 2 4 = q11EdgeS003G016082F02LogH2 := by
  have hBridge1 : q11EdgeS003G016082F02LogY = N3.frac (-141419788885) (958091838891) := rfl
  have hInt2 : (958091838891 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (958091838891 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (917939971749537900109881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-141419788885 : Int) * (-141419788885 : Int) * (917939971749537900109881 : Int) = (19999556688277969543225 : Int) * 958091838891 * 958091838891 := rfl
  have hBridge6 : (q11EdgeS003G016082F02LogY * q11EdgeS003G016082F02LogY) = N3.frac (19999556688277969543225) (917939971749537900109881) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G016082F02LogY ^ 2) = (q11EdgeS003G016082F02LogY * q11EdgeS003G016082F02LogY) := pow_two q11EdgeS003G016082F02LogY
  have hBridge8 : (q11EdgeS003G016082F02LogY ^ 2) = N3.frac (19999556688277969543225) (917939971749537900109881) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G016082F02LogH2 = N3.frac (20166648219361082922884644819792903971241247009288052747085653730088032544) (99261839623291837466170269452984587167298269246821966944719175636168754595) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G016082F02LogH3 = N3.frac (3142872610640611568845993001080991572898638333357) (21627087321212255912319987815272819998458095076799) := rfl
  have hInt19 : (917939971749537900109881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (21627087321212255912319987815272819998458095076799 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (19852367924658367493234053890596917433459653849364393388943835127233750919 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (19999556688277969543225 : Int) * (3142872610640611568845993001080991572898638333357 : Int) * (19852367924658367493234053890596917433459653849364393388943835127233750919 : Int) = (62856058940543085930118185839197307556318631984731871628363720570856325 : Int) * 917939971749537900109881 * 21627087321212255912319987815272819998458095076799 := rfl
  have hBridge23 : ((q11EdgeS003G016082F02LogY ^ 2) * q11EdgeS003G016082F02LogH3) = N3.frac (62856058940543085930118185839197307556318631984731871628363720570856325) (19852367924658367493234053890596917433459653849364393388943835127233750919) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (19852367924658367493234053890596917433459653849364393388943835127233750919 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (99261839623291837466170269452984587167298269246821966944719175636168754595 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 19852367924658367493234053890596917433459653849364393388943835127233750919 + (62856058940543085930118185839197307556318631984731871628363720570856325 : Int) * 5) * (99261839623291837466170269452984587167298269246821966944719175636168754595 : Int) = (20166648219361082922884644819792903971241247009288052747085653730088032544 : Int) * 5 * 19852367924658367493234053890596917433459653849364393388943835127233750919 := rfl
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS003G016082F02LogY ^ 2) * q11EdgeS003G016082F02LogH3)) = N3.frac (20166648219361082922884644819792903971241247009288052747085653730088032544) (99261839623291837466170269452984587167298269246821966944719175636168754595) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (99261839623291837466170269452984587167298269246821966944719175636168754595 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (99261839623291837466170269452984587167298269246821966944719175636168754595 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (20166648219361082922884644819792903971241247009288052747085653730088032544 : Int) * 99261839623291837466170269452984587167298269246821966944719175636168754595 = (20166648219361082922884644819792903971241247009288052747085653730088032544 : Int) * 99261839623291837466170269452984587167298269246821966944719175636168754595 := rfl
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS003G016082F02LogY ^ 2) * q11EdgeS003G016082F02LogH3)) = q11EdgeS003G016082F02LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G016082F02LogY ^ 2) 2 3 q11EdgeS003G016082F02LogH3 q11EdgeS003G016082F02LogH2 q11EdgeS003G016082F02LogH3_exact hBridge32
theorem q11EdgeS003G016082F02LogH1_exact : hsum (q11EdgeS003G016082F02LogY ^ 2) 1 5 = q11EdgeS003G016082F02LogH1 := by
  have hBridge1 : q11EdgeS003G016082F02LogY = N3.frac (-141419788885) (958091838891) := rfl
  have hInt2 : (958091838891 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (958091838891 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (917939971749537900109881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-141419788885 : Int) * (-141419788885 : Int) * (917939971749537900109881 : Int) = (19999556688277969543225 : Int) * 958091838891 * 958091838891 := rfl
  have hBridge6 : (q11EdgeS003G016082F02LogY * q11EdgeS003G016082F02LogY) = N3.frac (19999556688277969543225) (917939971749537900109881) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G016082F02LogY ^ 2) = (q11EdgeS003G016082F02LogY * q11EdgeS003G016082F02LogY) := pow_two q11EdgeS003G016082F02LogY
  have hBridge8 : (q11EdgeS003G016082F02LogY ^ 2) = N3.frac (19999556688277969543225) (917939971749537900109881) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G016082F02LogH1 = N3.frac (6155092155495912459578176100203680064578661900534079218735844877006393252072830444945426217853093) (18223282051922334208103799152783274601728243399257008201365179717466584937991639369565901884730639) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G016082F02LogH2 = N3.frac (20166648219361082922884644819792903971241247009288052747085653730088032544) (99261839623291837466170269452984587167298269246821966944719175636168754595) := rfl
  have hInt19 : (917939971749537900109881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (99261839623291837466170269452984587167298269246821966944719175636168754595 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (18223282051922334208103799152783274601728243399257008201365179717466584937991639369565901884730639 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (19999556688277969543225 : Int) * (20166648219361082922884644819792903971241247009288052747085653730088032544 : Int) * (18223282051922334208103799152783274601728243399257008201365179717466584937991639369565901884730639 : Int) = (80664804855134390210243049275921864002580767448409818280784971184198272742283988423458922942880 : Int) * 917939971749537900109881 * 99261839623291837466170269452984587167298269246821966944719175636168754595 := rfl
  have hBridge23 : ((q11EdgeS003G016082F02LogY ^ 2) * q11EdgeS003G016082F02LogH2) = N3.frac (80664804855134390210243049275921864002580767448409818280784971184198272742283988423458922942880) (18223282051922334208103799152783274601728243399257008201365179717466584937991639369565901884730639) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (18223282051922334208103799152783274601728243399257008201365179717466584937991639369565901884730639 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (18223282051922334208103799152783274601728243399257008201365179717466584937991639369565901884730639 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 18223282051922334208103799152783274601728243399257008201365179717466584937991639369565901884730639 + (80664804855134390210243049275921864002580767448409818280784971184198272742283988423458922942880 : Int) * 3) * (18223282051922334208103799152783274601728243399257008201365179717466584937991639369565901884730639 : Int) = (6155092155495912459578176100203680064578661900534079218735844877006393252072830444945426217853093 : Int) * 3 * 18223282051922334208103799152783274601728243399257008201365179717466584937991639369565901884730639 := rfl
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS003G016082F02LogY ^ 2) * q11EdgeS003G016082F02LogH2)) = N3.frac (6155092155495912459578176100203680064578661900534079218735844877006393252072830444945426217853093) (18223282051922334208103799152783274601728243399257008201365179717466584937991639369565901884730639) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (18223282051922334208103799152783274601728243399257008201365179717466584937991639369565901884730639 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (18223282051922334208103799152783274601728243399257008201365179717466584937991639369565901884730639 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (6155092155495912459578176100203680064578661900534079218735844877006393252072830444945426217853093 : Int) * 18223282051922334208103799152783274601728243399257008201365179717466584937991639369565901884730639 = (6155092155495912459578176100203680064578661900534079218735844877006393252072830444945426217853093 : Int) * 18223282051922334208103799152783274601728243399257008201365179717466584937991639369565901884730639 := rfl
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS003G016082F02LogY ^ 2) * q11EdgeS003G016082F02LogH2)) = q11EdgeS003G016082F02LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G016082F02LogY ^ 2) 1 4 q11EdgeS003G016082F02LogH2 q11EdgeS003G016082F02LogH1 q11EdgeS003G016082F02LogH2_exact hBridge32
theorem q11EdgeS003G016082F02LogH0_exact : hsum (q11EdgeS003G016082F02LogY ^ 2) 0 6 = q11EdgeS003G016082F02LogH0 := by
  have hBridge1 : q11EdgeS003G016082F02LogY = N3.frac (-141419788885) (958091838891) := rfl
  have hInt2 : (958091838891 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (958091838891 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (917939971749537900109881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-141419788885 : Int) * (-141419788885 : Int) * (917939971749537900109881 : Int) = (19999556688277969543225 : Int) * 958091838891 * 958091838891 := rfl
  have hBridge6 : (q11EdgeS003G016082F02LogY * q11EdgeS003G016082F02LogY) = N3.frac (19999556688277969543225) (917939971749537900109881) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G016082F02LogY ^ 2) = (q11EdgeS003G016082F02LogY * q11EdgeS003G016082F02LogY) := pow_two q11EdgeS003G016082F02LogY
  have hBridge8 : (q11EdgeS003G016082F02LogY ^ 2) = N3.frac (19999556688277969543225) (917939971749537900109881) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G016082F02LogH0 = N3.frac (16850978126410864059689649380826680060999577328896554558549939280448100145421434117696593390525186167071250634315550788884) (16727879011925448519547059159883266261315068650604622454588375830748858428175786948270611668851697442325785086714187343959) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G016082F02LogH1 = N3.frac (6155092155495912459578176100203680064578661900534079218735844877006393252072830444945426217853093) (18223282051922334208103799152783274601728243399257008201365179717466584937991639369565901884730639) := rfl
  have hInt19 : (917939971749537900109881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (18223282051922334208103799152783274601728243399257008201365179717466584937991639369565901884730639 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (16727879011925448519547059159883266261315068650604622454588375830748858428175786948270611668851697442325785086714187343959 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (19999556688277969543225 : Int) * (6155092155495912459578176100203680064578661900534079218735844877006393252072830444945426217853093 : Int) * (16727879011925448519547059159883266261315068650604622454588375830748858428175786948270611668851697442325785086714187343959 : Int) = (123099114485415540142590220943413799684508678291932103961563449699241717245647169425981721673488724745465547601363444925 : Int) * 917939971749537900109881 * 18223282051922334208103799152783274601728243399257008201365179717466584937991639369565901884730639 := rfl
  have hBridge23 : ((q11EdgeS003G016082F02LogY ^ 2) * q11EdgeS003G016082F02LogH1) = N3.frac (123099114485415540142590220943413799684508678291932103961563449699241717245647169425981721673488724745465547601363444925) (16727879011925448519547059159883266261315068650604622454588375830748858428175786948270611668851697442325785086714187343959) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (16727879011925448519547059159883266261315068650604622454588375830748858428175786948270611668851697442325785086714187343959 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (16727879011925448519547059159883266261315068650604622454588375830748858428175786948270611668851697442325785086714187343959 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 16727879011925448519547059159883266261315068650604622454588375830748858428175786948270611668851697442325785086714187343959 + (123099114485415540142590220943413799684508678291932103961563449699241717245647169425981721673488724745465547601363444925 : Int) * 1) * (16727879011925448519547059159883266261315068650604622454588375830748858428175786948270611668851697442325785086714187343959 : Int) = (16850978126410864059689649380826680060999577328896554558549939280448100145421434117696593390525186167071250634315550788884 : Int) * 1 * 16727879011925448519547059159883266261315068650604622454588375830748858428175786948270611668851697442325785086714187343959 := rfl
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS003G016082F02LogY ^ 2) * q11EdgeS003G016082F02LogH1)) = N3.frac (16850978126410864059689649380826680060999577328896554558549939280448100145421434117696593390525186167071250634315550788884) (16727879011925448519547059159883266261315068650604622454588375830748858428175786948270611668851697442325785086714187343959) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (16727879011925448519547059159883266261315068650604622454588375830748858428175786948270611668851697442325785086714187343959 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (16727879011925448519547059159883266261315068650604622454588375830748858428175786948270611668851697442325785086714187343959 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (16850978126410864059689649380826680060999577328896554558549939280448100145421434117696593390525186167071250634315550788884 : Int) * 16727879011925448519547059159883266261315068650604622454588375830748858428175786948270611668851697442325785086714187343959 = (16850978126410864059689649380826680060999577328896554558549939280448100145421434117696593390525186167071250634315550788884 : Int) * 16727879011925448519547059159883266261315068650604622454588375830748858428175786948270611668851697442325785086714187343959 := rfl
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS003G016082F02LogY ^ 2) * q11EdgeS003G016082F02LogH1)) = q11EdgeS003G016082F02LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G016082F02LogY ^ 2) 0 5 q11EdgeS003G016082F02LogH1 q11EdgeS003G016082F02LogH0 q11EdgeS003G016082F02LogH1_exact hBridge32
theorem q11EdgeS003G016082F02LogP0_exact : (q11EdgeS003G016082F02LogY ^ 2) ^ (0 : Nat) = q11EdgeS003G016082F02LogP0 := by
  have hBridge1 : q11EdgeS003G016082F02LogP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS003G016082F02LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS003G016082F02LogP1_exact : (q11EdgeS003G016082F02LogY ^ 2) ^ (1 : Nat) = q11EdgeS003G016082F02LogP1 := by
  have hBridge1 : q11EdgeS003G016082F02LogP1 = N3.frac (19999556688277969543225) (917939971749537900109881) := rfl
  have hBridge2 : q11EdgeS003G016082F02LogP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS003G016082F02LogY = N3.frac (-141419788885) (958091838891) := rfl
  have hInt4 : (958091838891 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (958091838891 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (917939971749537900109881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-141419788885 : Int) * (-141419788885 : Int) * (917939971749537900109881 : Int) = (19999556688277969543225 : Int) * 958091838891 * 958091838891 := rfl
  have hBridge8 : (q11EdgeS003G016082F02LogY * q11EdgeS003G016082F02LogY) = N3.frac (19999556688277969543225) (917939971749537900109881) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G016082F02LogY ^ 2) = (q11EdgeS003G016082F02LogY * q11EdgeS003G016082F02LogY) := pow_two q11EdgeS003G016082F02LogY
  have hBridge10 : (q11EdgeS003G016082F02LogY ^ 2) = N3.frac (19999556688277969543225) (917939971749537900109881) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (917939971749537900109881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (917939971749537900109881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) * (19999556688277969543225 : Int) * (917939971749537900109881 : Int) = (19999556688277969543225 : Int) * 1 * 917939971749537900109881 := rfl
  have hBridge15 : (q11EdgeS003G016082F02LogP0 * (q11EdgeS003G016082F02LogY ^ 2)) = N3.frac (19999556688277969543225) (917939971749537900109881) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (917939971749537900109881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (917939971749537900109881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (19999556688277969543225 : Int) * 917939971749537900109881 = (19999556688277969543225 : Int) * 917939971749537900109881 := rfl
  have hBridge19 : (q11EdgeS003G016082F02LogP0 * (q11EdgeS003G016082F02LogY ^ 2)) = q11EdgeS003G016082F02LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G016082F02LogY ^ 2) 0 q11EdgeS003G016082F02LogP0 q11EdgeS003G016082F02LogP1 q11EdgeS003G016082F02LogP0_exact hBridge19
theorem q11EdgeS003G016082F02LogP2_exact : (q11EdgeS003G016082F02LogY ^ 2) ^ (2 : Nat) = q11EdgeS003G016082F02LogP2 := by
  have hBridge1 : q11EdgeS003G016082F02LogP2 = N3.frac (399982267727644064618608974744560715143400625) (842613791735542438142337187608031947991873834161) := rfl
  have hBridge2 : q11EdgeS003G016082F02LogP1 = N3.frac (19999556688277969543225) (917939971749537900109881) := rfl
  have hBridge3 : q11EdgeS003G016082F02LogY = N3.frac (-141419788885) (958091838891) := rfl
  have hInt4 : (958091838891 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (958091838891 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (917939971749537900109881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-141419788885 : Int) * (-141419788885 : Int) * (917939971749537900109881 : Int) = (19999556688277969543225 : Int) * 958091838891 * 958091838891 := rfl
  have hBridge8 : (q11EdgeS003G016082F02LogY * q11EdgeS003G016082F02LogY) = N3.frac (19999556688277969543225) (917939971749537900109881) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G016082F02LogY ^ 2) = (q11EdgeS003G016082F02LogY * q11EdgeS003G016082F02LogY) := pow_two q11EdgeS003G016082F02LogY
  have hBridge10 : (q11EdgeS003G016082F02LogY ^ 2) = N3.frac (19999556688277969543225) (917939971749537900109881) := hBridge9.trans hBridge8
  have hInt11 : (917939971749537900109881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (917939971749537900109881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (842613791735542438142337187608031947991873834161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (19999556688277969543225 : Int) * (19999556688277969543225 : Int) * (842613791735542438142337187608031947991873834161 : Int) = (399982267727644064618608974744560715143400625 : Int) * 917939971749537900109881 * 917939971749537900109881 := rfl
  have hBridge15 : (q11EdgeS003G016082F02LogP1 * (q11EdgeS003G016082F02LogY ^ 2)) = N3.frac (399982267727644064618608974744560715143400625) (842613791735542438142337187608031947991873834161) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (842613791735542438142337187608031947991873834161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (842613791735542438142337187608031947991873834161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (399982267727644064618608974744560715143400625 : Int) * 842613791735542438142337187608031947991873834161 = (399982267727644064618608974744560715143400625 : Int) * 842613791735542438142337187608031947991873834161 := rfl
  have hBridge19 : (q11EdgeS003G016082F02LogP1 * (q11EdgeS003G016082F02LogY ^ 2)) = q11EdgeS003G016082F02LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G016082F02LogY ^ 2) 1 q11EdgeS003G016082F02LogP1 q11EdgeS003G016082F02LogP2 q11EdgeS003G016082F02LogP1_exact hBridge19
theorem q11EdgeS003G016082F02LogP3_exact : (q11EdgeS003G016082F02LogY ^ 2) ^ (3 : Nat) = q11EdgeS003G016082F02LogP3 := by
  have hBridge1 : q11EdgeS003G016082F02LogP3 = N3.frac (7999468037724993303284958169456819462712891951823820412104429515625) (773468880181494837398729372360918861043882617507703638530279290671444841) := rfl
  have hBridge2 : q11EdgeS003G016082F02LogP2 = N3.frac (399982267727644064618608974744560715143400625) (842613791735542438142337187608031947991873834161) := rfl
  have hBridge3 : q11EdgeS003G016082F02LogY = N3.frac (-141419788885) (958091838891) := rfl
  have hInt4 : (958091838891 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (958091838891 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (917939971749537900109881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-141419788885 : Int) * (-141419788885 : Int) * (917939971749537900109881 : Int) = (19999556688277969543225 : Int) * 958091838891 * 958091838891 := rfl
  have hBridge8 : (q11EdgeS003G016082F02LogY * q11EdgeS003G016082F02LogY) = N3.frac (19999556688277969543225) (917939971749537900109881) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G016082F02LogY ^ 2) = (q11EdgeS003G016082F02LogY * q11EdgeS003G016082F02LogY) := pow_two q11EdgeS003G016082F02LogY
  have hBridge10 : (q11EdgeS003G016082F02LogY ^ 2) = N3.frac (19999556688277969543225) (917939971749537900109881) := hBridge9.trans hBridge8
  have hInt11 : (842613791735542438142337187608031947991873834161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (917939971749537900109881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (773468880181494837398729372360918861043882617507703638530279290671444841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (399982267727644064618608974744560715143400625 : Int) * (19999556688277969543225 : Int) * (773468880181494837398729372360918861043882617507703638530279290671444841 : Int) = (7999468037724993303284958169456819462712891951823820412104429515625 : Int) * 842613791735542438142337187608031947991873834161 * 917939971749537900109881 := rfl
  have hBridge15 : (q11EdgeS003G016082F02LogP2 * (q11EdgeS003G016082F02LogY ^ 2)) = N3.frac (7999468037724993303284958169456819462712891951823820412104429515625) (773468880181494837398729372360918861043882617507703638530279290671444841) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (773468880181494837398729372360918861043882617507703638530279290671444841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (773468880181494837398729372360918861043882617507703638530279290671444841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (7999468037724993303284958169456819462712891951823820412104429515625 : Int) * 773468880181494837398729372360918861043882617507703638530279290671444841 = (7999468037724993303284958169456819462712891951823820412104429515625 : Int) * 773468880181494837398729372360918861043882617507703638530279290671444841 := rfl
  have hBridge19 : (q11EdgeS003G016082F02LogP2 * (q11EdgeS003G016082F02LogY ^ 2)) = q11EdgeS003G016082F02LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G016082F02LogY ^ 2) 2 q11EdgeS003G016082F02LogP2 q11EdgeS003G016082F02LogP3 q11EdgeS003G016082F02LogP2_exact hBridge19
theorem q11EdgeS003G016082F02LogP4_exact : (q11EdgeS003G016082F02LogY ^ 2) ^ (4 : Nat) = q11EdgeS003G016082F02LogP4 := by
  have hBridge1 : q11EdgeS003G016082F02LogP4 = N3.frac (159985814496548734599957300984440674727085329111331053815781305539269668783457489250390625) (709998002022948086030018148809737971495905586984039280572669339641555257324349585827242930573921) := rfl
  have hBridge2 : q11EdgeS003G016082F02LogP3 = N3.frac (7999468037724993303284958169456819462712891951823820412104429515625) (773468880181494837398729372360918861043882617507703638530279290671444841) := rfl
  have hBridge3 : q11EdgeS003G016082F02LogY = N3.frac (-141419788885) (958091838891) := rfl
  have hInt4 : (958091838891 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (958091838891 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (917939971749537900109881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-141419788885 : Int) * (-141419788885 : Int) * (917939971749537900109881 : Int) = (19999556688277969543225 : Int) * 958091838891 * 958091838891 := rfl
  have hBridge8 : (q11EdgeS003G016082F02LogY * q11EdgeS003G016082F02LogY) = N3.frac (19999556688277969543225) (917939971749537900109881) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G016082F02LogY ^ 2) = (q11EdgeS003G016082F02LogY * q11EdgeS003G016082F02LogY) := pow_two q11EdgeS003G016082F02LogY
  have hBridge10 : (q11EdgeS003G016082F02LogY ^ 2) = N3.frac (19999556688277969543225) (917939971749537900109881) := hBridge9.trans hBridge8
  have hInt11 : (773468880181494837398729372360918861043882617507703638530279290671444841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (917939971749537900109881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (709998002022948086030018148809737971495905586984039280572669339641555257324349585827242930573921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7999468037724993303284958169456819462712891951823820412104429515625 : Int) * (19999556688277969543225 : Int) * (709998002022948086030018148809737971495905586984039280572669339641555257324349585827242930573921 : Int) = (159985814496548734599957300984440674727085329111331053815781305539269668783457489250390625 : Int) * 773468880181494837398729372360918861043882617507703638530279290671444841 * 917939971749537900109881 := rfl
  have hBridge15 : (q11EdgeS003G016082F02LogP3 * (q11EdgeS003G016082F02LogY ^ 2)) = N3.frac (159985814496548734599957300984440674727085329111331053815781305539269668783457489250390625) (709998002022948086030018148809737971495905586984039280572669339641555257324349585827242930573921) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (709998002022948086030018148809737971495905586984039280572669339641555257324349585827242930573921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (709998002022948086030018148809737971495905586984039280572669339641555257324349585827242930573921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (159985814496548734599957300984440674727085329111331053815781305539269668783457489250390625 : Int) * 709998002022948086030018148809737971495905586984039280572669339641555257324349585827242930573921 = (159985814496548734599957300984440674727085329111331053815781305539269668783457489250390625 : Int) * 709998002022948086030018148809737971495905586984039280572669339641555257324349585827242930573921 := rfl
  have hBridge19 : (q11EdgeS003G016082F02LogP3 * (q11EdgeS003G016082F02LogY ^ 2)) = q11EdgeS003G016082F02LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G016082F02LogY ^ 2) 3 q11EdgeS003G016082F02LogP3 q11EdgeS003G016082F02LogP4 q11EdgeS003G016082F02LogP3_exact hBridge19
theorem q11EdgeS003G016082F02LogP5_exact : (q11EdgeS003G016082F02LogY ^ 2) ^ (5 : Nat) = q11EdgeS003G016082F02LogP5 := by
  have hBridge1 : q11EdgeS003G016082F02LogP5 = N3.frac (3199645366344049781764598278513501364236460785761200784392172417344202773750987005033172650554386429684072265625) (651735545919173318943391915320127256934353324049530744983962694704500977721134556426127727357858341908796821560293013401) := rfl
  have hBridge2 : q11EdgeS003G016082F02LogP4 = N3.frac (159985814496548734599957300984440674727085329111331053815781305539269668783457489250390625) (709998002022948086030018148809737971495905586984039280572669339641555257324349585827242930573921) := rfl
  have hBridge3 : q11EdgeS003G016082F02LogY = N3.frac (-141419788885) (958091838891) := rfl
  have hInt4 : (958091838891 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (958091838891 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (917939971749537900109881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-141419788885 : Int) * (-141419788885 : Int) * (917939971749537900109881 : Int) = (19999556688277969543225 : Int) * 958091838891 * 958091838891 := rfl
  have hBridge8 : (q11EdgeS003G016082F02LogY * q11EdgeS003G016082F02LogY) = N3.frac (19999556688277969543225) (917939971749537900109881) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G016082F02LogY ^ 2) = (q11EdgeS003G016082F02LogY * q11EdgeS003G016082F02LogY) := pow_two q11EdgeS003G016082F02LogY
  have hBridge10 : (q11EdgeS003G016082F02LogY ^ 2) = N3.frac (19999556688277969543225) (917939971749537900109881) := hBridge9.trans hBridge8
  have hInt11 : (709998002022948086030018148809737971495905586984039280572669339641555257324349585827242930573921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (917939971749537900109881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (651735545919173318943391915320127256934353324049530744983962694704500977721134556426127727357858341908796821560293013401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (159985814496548734599957300984440674727085329111331053815781305539269668783457489250390625 : Int) * (19999556688277969543225 : Int) * (651735545919173318943391915320127256934353324049530744983962694704500977721134556426127727357858341908796821560293013401 : Int) = (3199645366344049781764598278513501364236460785761200784392172417344202773750987005033172650554386429684072265625 : Int) * 709998002022948086030018148809737971495905586984039280572669339641555257324349585827242930573921 * 917939971749537900109881 := rfl
  have hBridge15 : (q11EdgeS003G016082F02LogP4 * (q11EdgeS003G016082F02LogY ^ 2)) = N3.frac (3199645366344049781764598278513501364236460785761200784392172417344202773750987005033172650554386429684072265625) (651735545919173318943391915320127256934353324049530744983962694704500977721134556426127727357858341908796821560293013401) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (651735545919173318943391915320127256934353324049530744983962694704500977721134556426127727357858341908796821560293013401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (651735545919173318943391915320127256934353324049530744983962694704500977721134556426127727357858341908796821560293013401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (3199645366344049781764598278513501364236460785761200784392172417344202773750987005033172650554386429684072265625 : Int) * 651735545919173318943391915320127256934353324049530744983962694704500977721134556426127727357858341908796821560293013401 = (3199645366344049781764598278513501364236460785761200784392172417344202773750987005033172650554386429684072265625 : Int) * 651735545919173318943391915320127256934353324049530744983962694704500977721134556426127727357858341908796821560293013401 := rfl
  have hBridge19 : (q11EdgeS003G016082F02LogP4 * (q11EdgeS003G016082F02LogY ^ 2)) = q11EdgeS003G016082F02LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G016082F02LogY ^ 2) 4 q11EdgeS003G016082F02LogP4 q11EdgeS003G016082F02LogP5 q11EdgeS003G016082F02LogP4_exact hBridge19
theorem q11EdgeS003G016082F02LogP6_exact : (q11EdgeS003G016082F02LogY ^ 2) ^ (6 : Nat) = q11EdgeS003G016082F02LogP6 := by
  have hBridge1 : q11EdgeS003G016082F02LogP6 = N3.frac (63991488886583754882859755248711749225366452627532381673909983450110381657914315115733617622935647805171694545935201398733672119140625) (598254108609215617250095018128596948491474698124406386099495559622732900715545489058768802667215661084110069929557937099073803570123954505515281) := rfl
  have hBridge2 : q11EdgeS003G016082F02LogP5 = N3.frac (3199645366344049781764598278513501364236460785761200784392172417344202773750987005033172650554386429684072265625) (651735545919173318943391915320127256934353324049530744983962694704500977721134556426127727357858341908796821560293013401) := rfl
  have hBridge3 : q11EdgeS003G016082F02LogY = N3.frac (-141419788885) (958091838891) := rfl
  have hInt4 : (958091838891 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (958091838891 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (917939971749537900109881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-141419788885 : Int) * (-141419788885 : Int) * (917939971749537900109881 : Int) = (19999556688277969543225 : Int) * 958091838891 * 958091838891 := rfl
  have hBridge8 : (q11EdgeS003G016082F02LogY * q11EdgeS003G016082F02LogY) = N3.frac (19999556688277969543225) (917939971749537900109881) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G016082F02LogY ^ 2) = (q11EdgeS003G016082F02LogY * q11EdgeS003G016082F02LogY) := pow_two q11EdgeS003G016082F02LogY
  have hBridge10 : (q11EdgeS003G016082F02LogY ^ 2) = N3.frac (19999556688277969543225) (917939971749537900109881) := hBridge9.trans hBridge8
  have hInt11 : (651735545919173318943391915320127256934353324049530744983962694704500977721134556426127727357858341908796821560293013401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (917939971749537900109881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (598254108609215617250095018128596948491474698124406386099495559622732900715545489058768802667215661084110069929557937099073803570123954505515281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3199645366344049781764598278513501364236460785761200784392172417344202773750987005033172650554386429684072265625 : Int) * (19999556688277969543225 : Int) * (598254108609215617250095018128596948491474698124406386099495559622732900715545489058768802667215661084110069929557937099073803570123954505515281 : Int) = (63991488886583754882859755248711749225366452627532381673909983450110381657914315115733617622935647805171694545935201398733672119140625 : Int) * 651735545919173318943391915320127256934353324049530744983962694704500977721134556426127727357858341908796821560293013401 * 917939971749537900109881 := rfl
  have hBridge15 : (q11EdgeS003G016082F02LogP5 * (q11EdgeS003G016082F02LogY ^ 2)) = N3.frac (63991488886583754882859755248711749225366452627532381673909983450110381657914315115733617622935647805171694545935201398733672119140625) (598254108609215617250095018128596948491474698124406386099495559622732900715545489058768802667215661084110069929557937099073803570123954505515281) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (598254108609215617250095018128596948491474698124406386099495559622732900715545489058768802667215661084110069929557937099073803570123954505515281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (598254108609215617250095018128596948491474698124406386099495559622732900715545489058768802667215661084110069929557937099073803570123954505515281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (63991488886583754882859755248711749225366452627532381673909983450110381657914315115733617622935647805171694545935201398733672119140625 : Int) * 598254108609215617250095018128596948491474698124406386099495559622732900715545489058768802667215661084110069929557937099073803570123954505515281 = (63991488886583754882859755248711749225366452627532381673909983450110381657914315115733617622935647805171694545935201398733672119140625 : Int) * 598254108609215617250095018128596948491474698124406386099495559622732900715545489058768802667215661084110069929557937099073803570123954505515281 := rfl
  have hBridge19 : (q11EdgeS003G016082F02LogP5 * (q11EdgeS003G016082F02LogY ^ 2)) = q11EdgeS003G016082F02LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G016082F02LogY ^ 2) 5 q11EdgeS003G016082F02LogP5 q11EdgeS003G016082F02LogP6 q11EdgeS003G016082F02LogP5_exact hBridge19
def q11EdgeS003G016082F02LogPositive : QI := ⟨((3483640001239 : Rat) / 1099511627776), ((108863750041 : Rat) / 34359738368)⟩
theorem q11EdgeS003G016082F02LogPositive_exact : logPos q11EdgeS003G016082F02LogArgument q11EdgeS003G016082F02LogK = q11EdgeS003G016082F02LogPositive := by
  refine q11LogPos082_exact q11EdgeS003G016082F02LogArgument q11EdgeS003G016082F02LogK q11EdgeS003G016082F02LogDown q11EdgeS003G016082F02LogUp q11EdgeS003G016082F02LogY q11EdgeS003G016082F02LogH0 q11EdgeS003G016082F02LogP6 q11EdgeS003G016082F02LogPositive
    q11EdgeS003G016082F02LogDown_exact q11EdgeS003G016082F02LogUp_exact q11EdgeS003G016082F02LogY_exact q11EdgeS003G016082F02LogH0_exact q11EdgeS003G016082F02LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G016082F02LogDown = N3.frac (408336025003) (549755813888) := rfl
  have hBridge5 : q11EdgeS003G016082F02LogUp = N3.frac (816672050007) (1099511627776) := rfl
  have hBridge6 : q11EdgeS003G016082F02LogY = N3.frac (-141419788885) (958091838891) := rfl
  have hBridge7 : q11EdgeS003G016082F02LogH0 = N3.frac (16850978126410864059689649380826680060999577328896554558549939280448100145421434117696593390525186167071250634315550788884) (16727879011925448519547059159883266261315068650604622454588375830748858428175786948270611668851697442325785086714187343959) := rfl
  have hBridge8 : q11EdgeS003G016082F02LogP6 = N3.frac (63991488886583754882859755248711749225366452627532381673909983450110381657914315115733617622935647805171694545935201398733672119140625) (598254108609215617250095018128596948491474698124406386099495559622732900715545489058768802667215661084110069929557937099073803570123954505515281) := rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : 0 < (549755813888 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 549755813887 rfl
  have hInt11 : (0 : Int) * 549755813888 < (408336025003 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 408336025002 rfl
  have hBridge12 : (0 : Rat) < q11EdgeS003G016082F02LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (958091838891 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 958091838890 rfl
  have hInt14 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt15 : (-141419788885 : Int) * 1 < (0 : Int) * 958091838891 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 141419788884 rfl
  have hBridge16 : q11EdgeS003G016082F02LogY < (0 : Rat) := by simpa only [hBridge6, hBridge1] using N3.lt hInt13 hInt14 hInt15
  have hBridge17 : (-q11EdgeS003G016082F02LogY) = N3.frac (141419788885) (958091838891) := (congrArg (fun a : Rat => -a) hBridge6).trans (N3.neg (-141419788885) (958091838891))
  have hInt18 : (958091838891 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (16727879011925448519547059159883266261315068650604622454588375830748858428175786948270611668851697442325785086714187343959 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (16026844363281817090692795468903724149202732659385688706501367140155193553049963563869627426103485148884672849635259645312357430109469 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (-141419788885 : Int) * (16850978126410864059689649380826680060999577328896554558549939280448100145421434117696593390525186167071250634315550788884 : Int) * (16026844363281817090692795468903724149202732659385688706501367140155193553049963563869627426103485148884672849635259645312357430109469 : Int) = (-2383061769142777238091744254056180061001999147926782955674016784770539130764837012278588479771758187022538603457827529036470484754340 : Int) * 958091838891 * 16727879011925448519547059159883266261315068650604622454588375830748858428175786948270611668851697442325785086714187343959 := rfl
  have hBridge22 : (q11EdgeS003G016082F02LogY * q11EdgeS003G016082F02LogH0) = N3.frac (-2383061769142777238091744254056180061001999147926782955674016784770539130764837012278588479771758187022538603457827529036470484754340) (16026844363281817090692795468903724149202732659385688706501367140155193553049963563869627426103485148884672849635259645312357430109469) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (16026844363281817090692795468903724149202732659385688706501367140155193553049963563869627426103485148884672849635259645312357430109469 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (16026844363281817090692795468903724149202732659385688706501367140155193553049963563869627426103485148884672849635259645312357430109469 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (2 : Int) * (-2383061769142777238091744254056180061001999147926782955674016784770539130764837012278588479771758187022538603457827529036470484754340 : Int) * (16026844363281817090692795468903724149202732659385688706501367140155193553049963563869627426103485148884672849635259645312357430109469 : Int) = (-4766123538285554476183488508112360122003998295853565911348033569541078261529674024557176959543516374045077206915655058072940969508680 : Int) * 1 * 16026844363281817090692795468903724149202732659385688706501367140155193553049963563869627426103485148884672849635259645312357430109469 := rfl
  have hBridge27 : ((2 : Rat) * (q11EdgeS003G016082F02LogY * q11EdgeS003G016082F02LogH0)) = N3.frac (-4766123538285554476183488508112360122003998295853565911348033569541078261529674024557176959543516374045077206915655058072940969508680) (16026844363281817090692795468903724149202732659385688706501367140155193553049963563869627426103485148884672849635259645312357430109469) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge22).trans (N3.mul hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (958091838891 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (598254108609215617250095018128596948491474698124406386099495559622732900715545489058768802667215661084110069929557937099073803570123954505515281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (573182379041499425240259156563305431893968201962411623145849441606433295053483507322475722915854958246949243519060766789976130515425780440997960174790593371 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (141419788885 : Int) * (63991488886583754882859755248711749225366452627532381673909983450110381657914315115733617622935647805171694545935201398733672119140625 : Int) * (573182379041499425240259156563305431893968201962411623145849441606433295053483507322475722915854958246949243519060766789976130515425780440997960174790593371 : Int) = (9049662848777498324404614492335586243670386017346982954825592772008454104009018733086412546132874846548094653863862116698872617429677755126953125 : Int) * 958091838891 * 598254108609215617250095018128596948491474698124406386099495559622732900715545489058768802667215661084110069929557937099073803570123954505515281 := rfl
  have hBridge32 : ((-q11EdgeS003G016082F02LogY) * q11EdgeS003G016082F02LogP6) = N3.frac (9049662848777498324404614492335586243670386017346982954825592772008454104009018733086412546132874846548094653863862116698872617429677755126953125) (573182379041499425240259156563305431893968201962411623145849441606433295053483507322475722915854958246949243519060766789976130515425780440997960174790593371) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge8).trans (N3.mul hInt28 hInt29 hInt30 hInt31)
  have hInt33 : (958091838891 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (958091838891 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (917939971749537900109881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (-141419788885 : Int) * (-141419788885 : Int) * (917939971749537900109881 : Int) = (19999556688277969543225 : Int) * 958091838891 * 958091838891 := rfl
  have hBridge37 : (q11EdgeS003G016082F02LogY * q11EdgeS003G016082F02LogY) = N3.frac (19999556688277969543225) (917939971749537900109881) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt33 hInt34 hInt35 hInt36)
  have hBridge38 : (q11EdgeS003G016082F02LogY ^ 2) = (q11EdgeS003G016082F02LogY * q11EdgeS003G016082F02LogY) := pow_two q11EdgeS003G016082F02LogY
  have hBridge39 : (q11EdgeS003G016082F02LogY ^ 2) = N3.frac (19999556688277969543225) (917939971749537900109881) := hBridge38.trans hBridge37
  have hInt40 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (917939971749537900109881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : (917939971749537900109881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt43 : ((1 : Int) * 917939971749537900109881 - (19999556688277969543225 : Int) * 1) * (917939971749537900109881 : Int) = (897940415061259930566656 : Int) * 1 * 917939971749537900109881 := rfl
  have hBridge44 : ((1 : Rat) - (q11EdgeS003G016082F02LogY ^ 2)) = N3.frac (897940415061259930566656) (917939971749537900109881) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge39).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (573182379041499425240259156563305431893968201962411623145849441606433295053483507322475722915854958246949243519060766789976130515425780440997960174790593371 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (917939971749537900109881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (560694205702109959997455620998415401487802586129198050604803465671320991390095643219897883219988156338953007694163458256330418640548348954567799033504464896 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt48 : (897940415061259930566656 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (9049662848777498324404614492335586243670386017346982954825592772008454104009018733086412546132874846548094653863862116698872617429677755126953125 : Int) * 917939971749537900109881 * (560694205702109959997455620998415401487802586129198050604803465671320991390095643219897883219988156338953007694163458256330418640548348954567799033504464896 : Int) = (9049662848777498324404614492335586243670386017346982954825592772008454104009018733086412546132874846548094653863862116698872617429677755126953125 : Int) * 573182379041499425240259156563305431893968201962411623145849441606433295053483507322475722915854958246949243519060766789976130515425780440997960174790593371 * (897940415061259930566656 : Int) := rfl
  have hBridge50 : (((-q11EdgeS003G016082F02LogY) * q11EdgeS003G016082F02LogP6) / ((1 : Rat) - (q11EdgeS003G016082F02LogY ^ 2))) = N3.frac (9049662848777498324404614492335586243670386017346982954825592772008454104009018733086412546132874846548094653863862116698872617429677755126953125) (560694205702109959997455620998415401487802586129198050604803465671320991390095643219897883219988156338953007694163458256330418640548348954567799033504464896) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge32 hBridge44).trans (N3.div hInt45 hInt48 hInt46 hInt47 hInt49)
  have hInt51 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt52 : (560694205702109959997455620998415401487802586129198050604803465671320991390095643219897883219988156338953007694163458256330418640548348954567799033504464896 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt53 : (280347102851054979998727810499207700743901293064599025302401732835660495695047821609948941609994078169476503847081729128165209320274174477283899516752232448 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (2 : Int) * (9049662848777498324404614492335586243670386017346982954825592772008454104009018733086412546132874846548094653863862116698872617429677755126953125 : Int) * (280347102851054979998727810499207700743901293064599025302401732835660495695047821609948941609994078169476503847081729128165209320274174477283899516752232448 : Int) = (9049662848777498324404614492335586243670386017346982954825592772008454104009018733086412546132874846548094653863862116698872617429677755126953125 : Int) * 1 * 560694205702109959997455620998415401487802586129198050604803465671320991390095643219897883219988156338953007694163458256330418640548348954567799033504464896 := rfl
  have hBridge55 : ((2 : Rat) * (((-q11EdgeS003G016082F02LogY) * q11EdgeS003G016082F02LogP6) / ((1 : Rat) - (q11EdgeS003G016082F02LogY ^ 2)))) = N3.frac (9049662848777498324404614492335586243670386017346982954825592772008454104009018733086412546132874846548094653863862116698872617429677755126953125) (280347102851054979998727810499207700743901293064599025302401732835660495695047821609948941609994078169476503847081729128165209320274174477283899516752232448) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge50).trans (N3.mul hInt51 hInt52 hInt53 hInt54)
  have hInt56 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge57 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt56
  have hBridge58 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge60 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hBridge61 : (q11EdgeS003G016082F02LogK : Rat) = (5 : Rat) := by simp only [q11EdgeS003G016082F02LogK, Int.cast_ofNat]
  have hBridge62 : (q11EdgeS003G016082F02LogK : Rat) = N3.frac (5) (1) := hBridge61.trans hBridge60
  have hInt63 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt64 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt65 : (0 : Int) * 1 ≤ (5 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 5 rfl
  have hBridge66 : (0 : Rat) ≤ (q11EdgeS003G016082F02LogK : Rat) := by simpa only [hBridge1, hBridge62] using N3.le hInt63 hInt64 hInt65
  have hInt67 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt68 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : ((816672050007 : Int) * 549755813888 - (408336025003 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 549755813888 := rfl
  have hBridge71 : (q11EdgeS003G016082F02LogUp - q11EdgeS003G016082F02LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt67 hInt68 hInt69 hInt70)
  have hInt72 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt73 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (816672050006 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (408336025003 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : (1 : Int) * 549755813888 * (816672050006 : Int) = (1 : Int) * 1099511627776 * (408336025003 : Int) := rfl
  have hBridge77 : ((q11EdgeS003G016082F02LogUp - q11EdgeS003G016082F02LogDown) / q11EdgeS003G016082F02LogDown) = N3.frac (1) (816672050006) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge71 hBridge4).trans (N3.div hInt72 hInt75 hInt73 hInt74 hInt76)
  have hInt78 : (16026844363281817090692795468903724149202732659385688706501367140155193553049963563869627426103485148884672849635259645312357430109469 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt79 : (280347102851054979998727810499207700743901293064599025302401732835660495695047821609948941609994078169476503847081729128165209320274174477283899516752232448 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt80 : (21586726919531233459902041408438992957280399565974124948284933428345858168518682263966068503969544019049690796225293142868721117661111434750860262789921898496 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt81 : ((-4766123538285554476183488508112360122003998295853565911348033569541078261529674024557176959543516374045077206915655058072940969508680 : Int) * 280347102851054979998727810499207700743901293064599025302401732835660495695047821609948941609994078169476503847081729128165209320274174477283899516752232448 - (9049662848777498324404614492335586243670386017346982954825592772008454104009018733086412546132874846548094653863862116698872617429677755126953125 : Int) * 16026844363281817090692795468903724149202732659385688706501367140155193553049963563869627426103485148884672849635259645312357430109469) * (21586726919531233459902041408438992957280399565974124948284933428345858168518682263966068503969544019049690796225293142868721117661111434750860262789921898496 : Int) = (-6419542422998881397171048132061760083410919148812196252761886991295188884755653853858630098417893579654309615333948639098519676418040486405806650960241251745 : Int) * 16026844363281817090692795468903724149202732659385688706501367140155193553049963563869627426103485148884672849635259645312357430109469 * 280347102851054979998727810499207700743901293064599025302401732835660495695047821609948941609994078169476503847081729128165209320274174477283899516752232448 := rfl
  have hBridge82 : (((2 : Rat) * (q11EdgeS003G016082F02LogY * q11EdgeS003G016082F02LogH0)) - ((2 : Rat) * (((-q11EdgeS003G016082F02LogY) * q11EdgeS003G016082F02LogP6) / ((1 : Rat) - (q11EdgeS003G016082F02LogY ^ 2))))) = N3.frac (-6419542422998881397171048132061760083410919148812196252761886991295188884755653853858630098417893579654309615333948639098519676418040486405806650960241251745) (21586726919531233459902041408438992957280399565974124948284933428345858168518682263966068503969544019049690796225293142868721117661111434750860262789921898496) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge27 hBridge55).trans (N3.sub hInt78 hInt79 hInt80 hInt81)
  have hInt83 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt84 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt85 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt86 : (5 : Int) * (693147180559945309417 : Int) * (200000000000000000000 : Int) = (693147180559945309417 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge87 : ((q11EdgeS003G016082F02LogK : Rat) * L2.lo) = N3.frac (693147180559945309417) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge58).trans (N3.mul hInt83 hInt84 hInt85 hInt86)
  have hInt88 : (21586726919531233459902041408438992957280399565974124948284933428345858168518682263966068503969544019049690796225293142868721117661111434750860262789921898496 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt90 : (2058670703843234392156795636028193755844154316518223280743115752062402550556057192226988649746851350693673209784058870589134322897063392138563181189529600000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt91 : ((-6419542422998881397171048132061760083410919148812196252761886991295188884755653853858630098417893579654309615333948639098519676418040486405806650960241251745 : Int) * 200000000000000000000 + (693147180559945309417 : Int) * 21586726919531233459902041408438992957280399565974124948284933428345858168518682263966068503969544019049690796225293142868721117661111434750860262789921898496) * (2058670703843234392156795636028193755844154316518223280743115752062402550556057192226988649746851350693673209784058870589134322897063392138563181189529600000000000000000000 : Int) = (6522593697162042426812998405642927261664821617650035194453117343554426216722453483807544922052059090043803286886171204578226128651997529326431545836702490886965460969260591 : Int) * 21586726919531233459902041408438992957280399565974124948284933428345858168518682263966068503969544019049690796225293142868721117661111434750860262789921898496 * 200000000000000000000 := rfl
  have hBridge92 : ((((2 : Rat) * (q11EdgeS003G016082F02LogY * q11EdgeS003G016082F02LogH0)) - ((2 : Rat) * (((-q11EdgeS003G016082F02LogY) * q11EdgeS003G016082F02LogP6) / ((1 : Rat) - (q11EdgeS003G016082F02LogY ^ 2))))) + ((q11EdgeS003G016082F02LogK : Rat) * L2.lo)) = N3.frac (6522593697162042426812998405642927261664821617650035194453117343554426216722453483807544922052059090043803286886171204578226128651997529326431545836702490886965460969260591) (2058670703843234392156795636028193755844154316518223280743115752062402550556057192226988649746851350693673209784058870589134322897063392138563181189529600000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge82 hBridge87).trans (N3.add hInt88 hInt89 hInt90 hInt91)
  have hInt93 : (16026844363281817090692795468903724149202732659385688706501367140155193553049963563869627426103485148884672849635259645312357430109469 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (280347102851054979998727810499207700743901293064599025302401732835660495695047821609948941609994078169476503847081729128165209320274174477283899516752232448 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt95 : (21586726919531233459902041408438992957280399565974124948284933428345858168518682263966068503969544019049690796225293142868721117661111434750860262789921898496 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt96 : ((-4766123538285554476183488508112360122003998295853565911348033569541078261529674024557176959543516374045077206915655058072940969508680 : Int) * 280347102851054979998727810499207700743901293064599025302401732835660495695047821609948941609994078169476503847081729128165209320274174477283899516752232448 + (9049662848777498324404614492335586243670386017346982954825592772008454104009018733086412546132874846548094653863862116698872617429677755126953125 : Int) * 16026844363281817090692795468903724149202732659385688706501367140155193553049963563869627426103485148884672849635259645312357430109469) * (21586726919531233459902041408438992957280399565974124948284933428345858168518682263966068503969544019049690796225293142868721117661111434750860262789921898496 : Int) = (-6419542421605233318459313390103449451591238867286956806090451616252047597866351921841241213522586047549846888965542062403484910446414103321636276670690470495 : Int) * 16026844363281817090692795468903724149202732659385688706501367140155193553049963563869627426103485148884672849635259645312357430109469 * 280347102851054979998727810499207700743901293064599025302401732835660495695047821609948941609994078169476503847081729128165209320274174477283899516752232448 := rfl
  have hBridge97 : (((2 : Rat) * (q11EdgeS003G016082F02LogY * q11EdgeS003G016082F02LogH0)) + ((2 : Rat) * (((-q11EdgeS003G016082F02LogY) * q11EdgeS003G016082F02LogP6) / ((1 : Rat) - (q11EdgeS003G016082F02LogY ^ 2))))) = N3.frac (-6419542421605233318459313390103449451591238867286956806090451616252047597866351921841241213522586047549846888965542062403484910446414103321636276670690470495) (21586726919531233459902041408438992957280399565974124948284933428345858168518682263966068503969544019049690796225293142868721117661111434750860262789921898496) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge27 hBridge55).trans (N3.add hInt93 hInt94 hInt95 hInt96)
  have hInt98 : (21586726919531233459902041408438992957280399565974124948284933428345858168518682263966068503969544019049690796225293142868721117661111434750860262789921898496 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (816672050006 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt100 : (21586726919531233459902041408438992957280399565974124948284933428345858168518682263966068503969544019049690796225293142868721117661111434750860262789921898496 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt101 : ((-6419542421605233318459313390103449451591238867286956806090451616252047597866351921841241213522586047549846888965542062403484910446414103321636276670690470495 : Int) * 816672050006 + (1 : Int) * 21586726919531233459902041408438992957280399565974124948284933428345858168518682263966068503969544019049690796225293142868721117661111434750860262789921898496) * (21586726919531233459902041408438992957280399565974124948284933428345858168518682263966068503969544019049690796225293142868721117661111434750860262789921898496 : Int) = (-6419542421578800765858336488611233353342883610892679240172028842321221390718989769646079753851234371260764344801926819869785365215661411532714891049598954079 : Int) * 21586726919531233459902041408438992957280399565974124948284933428345858168518682263966068503969544019049690796225293142868721117661111434750860262789921898496 * 816672050006 := rfl
  have hBridge102 : ((((2 : Rat) * (q11EdgeS003G016082F02LogY * q11EdgeS003G016082F02LogH0)) + ((2 : Rat) * (((-q11EdgeS003G016082F02LogY) * q11EdgeS003G016082F02LogP6) / ((1 : Rat) - (q11EdgeS003G016082F02LogY ^ 2))))) + ((q11EdgeS003G016082F02LogUp - q11EdgeS003G016082F02LogDown) / q11EdgeS003G016082F02LogDown)) = N3.frac (-6419542421578800765858336488611233353342883610892679240172028842321221390718989769646079753851234371260764344801926819869785365215661411532714891049598954079) (21586726919531233459902041408438992957280399565974124948284933428345858168518682263966068503969544019049690796225293142868721117661111434750860262789921898496) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge97 hBridge77).trans (N3.add hInt98 hInt99 hInt100 hInt101)
  have hInt103 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt105 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt106 : (5 : Int) * (693147180559945309418 : Int) * (100000000000000000000 : Int) = (346573590279972654709 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge107 : ((q11EdgeS003G016082F02LogK : Rat) * L2.hi) = N3.frac (346573590279972654709) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge59).trans (N3.mul hInt103 hInt104 hInt105 hInt106)
  have hInt108 : (21586726919531233459902041408438992957280399565974124948284933428345858168518682263966068503969544019049690796225293142868721117661111434750860262789921898496 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt110 : (2058670703843234392156795636028193755844154316518223280743115752062402550556057192226988649746851350693673209784058870589134322897063392138563181189529600000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt111 : ((-6419542421578800765858336488611233353342883610892679240172028842321221390718989769646079753851234371260764344801926819869785365215661411532714891049598954079 : Int) * 100000000000000000000 + (346573590279972654709 : Int) * 21586726919531233459902041408438992957280399565974124948284933428345858168518682263966068503969544019049690796225293142868721117661111434750860262789921898496) * (2058670703843234392156795636028193755844154316518223280743115752062402550556057192226988649746851350693673209784058870589134322897063392138563181189529600000000000000000000 : Int) = (6522593697297471869354182380676514040054518286748098851963518129649457775596401461956413448072991537449940334944859324402061765285251155252204724461708962028757214863489489 : Int) * 21586726919531233459902041408438992957280399565974124948284933428345858168518682263966068503969544019049690796225293142868721117661111434750860262789921898496 * 100000000000000000000 := rfl
  have hBridge112 : (((((2 : Rat) * (q11EdgeS003G016082F02LogY * q11EdgeS003G016082F02LogH0)) + ((2 : Rat) * (((-q11EdgeS003G016082F02LogY) * q11EdgeS003G016082F02LogP6) / ((1 : Rat) - (q11EdgeS003G016082F02LogY ^ 2))))) + ((q11EdgeS003G016082F02LogUp - q11EdgeS003G016082F02LogDown) / q11EdgeS003G016082F02LogDown)) + ((q11EdgeS003G016082F02LogK : Rat) * L2.hi)) = N3.frac (6522593697297471869354182380676514040054518286748098851963518129649457775596401461956413448072991537449940334944859324402061765285251155252204724461708962028757214863489489) (2058670703843234392156795636028193755844154316518223280743115752062402550556057192226988649746851350693673209784058870589134322897063392138563181189529600000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge102 hBridge107).trans (N3.add hInt108 hInt109 hInt110 hInt111)
  have hInt113 : 0 < (2058670703843234392156795636028193755844154316518223280743115752062402550556057192226988649746851350693673209784058870589134322897063392138563181189529600000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt114 : (3483640001239 : Int) * 2058670703843234392156795636028193755844154316518223280743115752062402550556057192226988649746851350693673209784058870589134322897063392138563181189529600000000000000000000 ≤ (6522593697162042426812998405642927261664821617650035194453117343554426216722453483807544922052059090043803286886171204578226128651997529326431545836702490886965460969260591 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 977200391066263568221008646792493852613140662809333173675753173774344321094174582342351939742943064553264708443280963709254644589262445576034401534025611401907109537775616 rfl
  have hInt115 : (6522593697162042426812998405642927261664821617650035194453117343554426216722453483807544922052059090043803286886171204578226128651997529326431545836702490886965460969260591 : Int) * 1099511627776 < ((3483640001239 : Int)+1) * 2058670703843234392156795636028193755844154316518223280743115752062402550556057192226988649746851350693673209784058870589134322897063392138563181189529600000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1081470312776970823935786989235699903231013653708890107067362578288058229461882609884636710003908286140408501340777906879879678307800946562528779655503988598092890462224383 rfl
  have hBridge116 : (rdn ((((2 : Rat) * (q11EdgeS003G016082F02LogY * q11EdgeS003G016082F02LogH0)) - ((2 : Rat) * (((-q11EdgeS003G016082F02LogY) * q11EdgeS003G016082F02LogP6) / ((1 : Rat) - (q11EdgeS003G016082F02LogY ^ 2))))) + ((q11EdgeS003G016082F02LogK : Rat) * L2.lo))) = N3.frac (3483640001239) 1099511627776 := root129_rdn_cert (3483640001239 : Int) hInt113 hBridge92 hInt114 hInt115
  have hInt117 : 0 < (2058670703843234392156795636028193755844154316518223280743115752062402550556057192226988649746851350693673209784058870589134322897063392138563181189529600000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt118 : ((3483640001312 : Int)-1) * 2058670703843234392156795636028193755844154316518223280743115752062402550556057192226988649746851350693673209784058870589134322897063392138563181189529600000000000000000000 < (6522593697297471869354182380676514040054518286748098851963518129649457775596401461956413448072991537449940334944859324402061765285251155252204724461708962028757214863489489 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1659156531606841640396865831769708138731239712426192929669554948866679735064569039888416654826900497756509010609497479797533968701760792941959939532915036859509681856446463 rfl
  have hInt119 : (6522593697297471869354182380676514040054518286748098851963518129649457775596401461956413448072991537449940334944859324402061765285251155252204724461708962028757214863489489 : Int) * 1099511627776 ≤ (3483640001312 : Int) * 2058670703843234392156795636028193755844154316518223280743115752062402550556057192226988649746851350693673209784058870589134322897063392138563181189529600000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 399514172236392751759929804258485617112914604092030351073560803195722815491488152338571994919950852937164199174561390791600354195302599196603241656614563140490318143553536 rfl
  have hBridge120 : (rup (((((2 : Rat) * (q11EdgeS003G016082F02LogY * q11EdgeS003G016082F02LogH0)) + ((2 : Rat) * (((-q11EdgeS003G016082F02LogY) * q11EdgeS003G016082F02LogP6) / ((1 : Rat) - (q11EdgeS003G016082F02LogY ^ 2))))) + ((q11EdgeS003G016082F02LogUp - q11EdgeS003G016082F02LogDown) / q11EdgeS003G016082F02LogDown)) + ((q11EdgeS003G016082F02LogK : Rat) * L2.hi))) = N3.frac (3483640001312) 1099511627776 := root129_rup_cert (3483640001312 : Int) hInt117 hBridge112 hInt118 hInt119
  have hBridge121 : q11EdgeS003G016082F02LogPositive.lo = N3.frac (3483640001239) (1099511627776) := rfl
  have hBridge122 : q11EdgeS003G016082F02LogPositive.hi = N3.frac (108863750041) (34359738368) := rfl
  have hInt123 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt124 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt125 : (3483640001239 : Int) * 1099511627776 = (3483640001239 : Int) * 1099511627776 := rfl
  have hBridge126 : (rdn ((((2 : Rat) * (q11EdgeS003G016082F02LogY * q11EdgeS003G016082F02LogH0)) - ((2 : Rat) * (((-q11EdgeS003G016082F02LogY) * q11EdgeS003G016082F02LogP6) / ((1 : Rat) - (q11EdgeS003G016082F02LogY ^ 2))))) + ((q11EdgeS003G016082F02LogK : Rat) * L2.lo))) = q11EdgeS003G016082F02LogPositive.lo := by simpa only [hBridge116, hBridge121] using N3.eq hInt123 hInt124 hInt125
  have hInt127 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt128 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt129 : (3483640001312 : Int) * 34359738368 = (108863750041 : Int) * 1099511627776 := rfl
  have hBridge130 : (rup (((((2 : Rat) * (q11EdgeS003G016082F02LogY * q11EdgeS003G016082F02LogH0)) + ((2 : Rat) * (((-q11EdgeS003G016082F02LogY) * q11EdgeS003G016082F02LogP6) / ((1 : Rat) - (q11EdgeS003G016082F02LogY ^ 2))))) + ((q11EdgeS003G016082F02LogUp - q11EdgeS003G016082F02LogDown) / q11EdgeS003G016082F02LogDown)) + ((q11EdgeS003G016082F02LogK : Rat) * L2.hi))) = q11EdgeS003G016082F02LogPositive.hi := by simpa only [hBridge120, hBridge122] using N3.eq hInt127 hInt128 hInt129
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge66, abs_of_neg hBridge16]
  exact ⟨hBridge126, hBridge130⟩
def q11EdgeS003G016082F02LogValue : QI := ⟨((3483640001239 : Rat) / 1099511627776), ((108863750041 : Rat) / 34359738368)⟩
theorem q11EdgeS003G016082F02LogValue_exact : logI q11EdgeS003G016082F02LogArgument = q11EdgeS003G016082F02LogValue := by
  refine q11LogI082_exact q11EdgeS003G016082F02LogArgument q11EdgeS003G016082F02LogK q11EdgeS003G016082F02LogPositive q11EdgeS003G016082F02LogValue q11EdgeS003G016082F02LogK_exact q11EdgeS003G016082F02LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G016082F02LogArgument = N3.frac (149631286812020353668836914982192905817321) (6295417929987668396101649332458025000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (6295417929987668396101649332458025000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 6295417929987668396101649332458024999999 rfl
  have hInt7 : (0 : Int) * 6295417929987668396101649332458025000000 < (149631286812020353668836914982192905817321 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 149631286812020353668836914982192905817320 rfl
  have hBridge8 : (0 : Rat) < q11EdgeS003G016082F02LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS003G016082F02LogPositive.lo = N3.frac (3483640001239) (1099511627776) := rfl
  have hBridge10 : q11EdgeS003G016082F02LogPositive.hi = N3.frac (108863750041) (34359738368) := rfl
  have hBridge11 : q11EdgeS003G016082F02LogValue.lo = N3.frac (3483640001239) (1099511627776) := rfl
  have hBridge12 : q11EdgeS003G016082F02LogValue.hi = N3.frac (108863750041) (34359738368) := rfl
  have hInt13 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3483640001239 : Int) * 1099511627776 = (3483640001239 : Int) * 1099511627776 := rfl
  have hBridge16 : q11EdgeS003G016082F02LogPositive.lo = q11EdgeS003G016082F02LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (108863750041 : Int) * 34359738368 = (108863750041 : Int) * 34359738368 := rfl
  have hBridge20 : q11EdgeS003G016082F02LogPositive.hi = q11EdgeS003G016082F02LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS003G016082F02AtanMagnitude : Rat := ((386176130187295497389 : Rat) / 22344647806250000000)
def q11EdgeS003G016082F02AtanReduced : Rat := ((22344647806250000000 : Rat) / 386176130187295497389)
def q11EdgeS003G016082F02AtanRatio : Rat := ((22344647806250000000 : Rat) / 386176130187295497389)
def q11EdgeS003G016082F02AtanDown : Rat := ((63619157583 : Rat) / 1099511627776)
def q11EdgeS003G016082F02AtanUp : Rat := ((3976197349 : Rat) / 68719476736)
def q11EdgeS003G016082F02AtanIndex : Nat := 0
theorem q11EdgeS003G016082F02AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS003G016082F02AtanArgument = q11EdgeS003G016082F02AtanMagnitude := by
  have hBridge1 : q11EdgeS003G016082F02AtanArgument = N3.frac (386176130187295497389) (22344647806250000000) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (22344647806250000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 22344647806249999999 rfl
  have hInt5 : (0 : Int) * 22344647806250000000 ≤ (386176130187295497389 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 386176130187295497389 rfl
  have hBridge6 : (0 : Rat) ≤ q11EdgeS003G016082F02AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS003G016082F02AtanMagnitude = N3.frac (386176130187295497389) (22344647806250000000) := rfl
  have hInt8 : (22344647806250000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (22344647806250000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (386176130187295497389 : Int) * 22344647806250000000 = (386176130187295497389 : Int) * 22344647806250000000 := rfl
  have hBridge11 : q11EdgeS003G016082F02AtanArgument = q11EdgeS003G016082F02AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS003G016082F02AtanReduced_exact : q11AtanPArg082 q11EdgeS003G016082F02AtanMagnitude = q11EdgeS003G016082F02AtanReduced := by
  have hBridge1 : q11EdgeS003G016082F02AtanMagnitude = N3.frac (386176130187295497389) (22344647806250000000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (22344647806250000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 22344647806249999999 rfl
  have hInt5 : (1 : Int) * 22344647806250000000 < (386176130187295497389 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 363831482381045497388 rfl
  have hBridge6 : (1 : Rat) < q11EdgeS003G016082F02AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (22344647806250000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (386176130187295497389 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (386176130187295497389 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) * 22344647806250000000 * (386176130187295497389 : Int) = (22344647806250000000 : Int) * 1 * (386176130187295497389 : Int) := rfl
  have hBridge12 : ((1 : Rat) / q11EdgeS003G016082F02AtanMagnitude) = N3.frac (22344647806250000000) (386176130187295497389) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS003G016082F02AtanReduced = N3.frac (22344647806250000000) (386176130187295497389) := rfl
  have hInt14 : (386176130187295497389 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (386176130187295497389 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (22344647806250000000 : Int) * 386176130187295497389 = (22344647806250000000 : Int) * 386176130187295497389 := rfl
  have hBridge17 : ((1 : Rat) / q11EdgeS003G016082F02AtanMagnitude) = q11EdgeS003G016082F02AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS003G016082F02AtanIndex_exact : atIdx q11EdgeS003G016082F02AtanReduced = q11EdgeS003G016082F02AtanIndex := by
  have hBridge1 : q11EdgeS003G016082F02AtanReduced = N3.frac (22344647806250000000) (386176130187295497389) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (386176130187295497389 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 386176130187295497388 rfl
  have hInt11 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt12 : (22344647806250000000 : Int) * 8 < (1 : Int) * 386176130187295497389 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 207418947737295497388 rfl
  have hBridge13 : q11EdgeS003G016082F02AtanReduced < ((1 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge9] using N3.lt hInt10 hInt11 hInt12
  simp only [atIdx, if_pos hBridge13, q11EdgeS003G016082F02AtanIndex]
theorem q11EdgeS003G016082F02AtanRatio_exact : (q11EdgeS003G016082F02AtanReduced - (q11EdgeS003G016082F02AtanIndex : Rat) / 4) / (1 + q11EdgeS003G016082F02AtanReduced * ((q11EdgeS003G016082F02AtanIndex : Rat) / 4)) = q11EdgeS003G016082F02AtanRatio := by
  have hBridge1 : q11EdgeS003G016082F02AtanReduced = N3.frac (22344647806250000000) (386176130187295497389) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge3 : (q11EdgeS003G016082F02AtanIndex : Rat) = (0 : Rat) := by simp only [q11EdgeS003G016082F02AtanIndex, Nat.cast_zero]
  have hBridge4 : (q11EdgeS003G016082F02AtanIndex : Rat) = N3.frac (0) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (0 : Int) * 1 * (1 : Int) = (0 : Int) * 1 * (4 : Int) := rfl
  have hBridge11 : ((q11EdgeS003G016082F02AtanIndex : Rat) / (4 : Rat)) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (386176130187295497389 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (386176130187295497389 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : ((22344647806250000000 : Int) * 1 - (0 : Int) * 386176130187295497389) * (386176130187295497389 : Int) = (22344647806250000000 : Int) * 386176130187295497389 * 1 := rfl
  have hBridge16 : (q11EdgeS003G016082F02AtanReduced - ((q11EdgeS003G016082F02AtanIndex : Rat) / (4 : Rat))) = N3.frac (22344647806250000000) (386176130187295497389) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (386176130187295497389 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (22344647806250000000 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 386176130187295497389 * 1 := rfl
  have hBridge22 : (q11EdgeS003G016082F02AtanReduced * ((q11EdgeS003G016082F02AtanIndex : Rat) / (4 : Rat))) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : ((1 : Int) * 1 + (0 : Int) * 1) * (1 : Int) = (1 : Int) * 1 * 1 := rfl
  have hBridge27 : ((1 : Rat) + (q11EdgeS003G016082F02AtanReduced * ((q11EdgeS003G016082F02AtanIndex : Rat) / (4 : Rat)))) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (386176130187295497389 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (386176130187295497389 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (22344647806250000000 : Int) * 1 * (386176130187295497389 : Int) = (22344647806250000000 : Int) * 386176130187295497389 * (1 : Int) := rfl
  have hBridge33 : ((q11EdgeS003G016082F02AtanReduced - ((q11EdgeS003G016082F02AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS003G016082F02AtanReduced * ((q11EdgeS003G016082F02AtanIndex : Rat) / (4 : Rat))))) = N3.frac (22344647806250000000) (386176130187295497389) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS003G016082F02AtanRatio = N3.frac (22344647806250000000) (386176130187295497389) := rfl
  have hInt35 : (386176130187295497389 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (386176130187295497389 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (22344647806250000000 : Int) * 386176130187295497389 = (22344647806250000000 : Int) * 386176130187295497389 := rfl
  have hBridge38 : ((q11EdgeS003G016082F02AtanReduced - ((q11EdgeS003G016082F02AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS003G016082F02AtanReduced * ((q11EdgeS003G016082F02AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS003G016082F02AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS003G016082F02AtanDown_exact : rdn q11EdgeS003G016082F02AtanRatio = q11EdgeS003G016082F02AtanDown := by
  have hBridge1 : q11EdgeS003G016082F02AtanRatio = N3.frac (22344647806250000000) (386176130187295497389) := rfl
  have hInt2 : 0 < (386176130187295497389 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : (63619157583 : Int) * 386176130187295497389 ≤ (22344647806250000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 352689413422843949213 rfl
  have hInt4 : (22344647806250000000 : Int) * 1099511627776 < ((63619157583 : Int)+1) * 386176130187295497389 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 33486716764451548175 rfl
  have hBridge5 : (rdn q11EdgeS003G016082F02AtanRatio) = N3.frac (63619157583) 1099511627776 := root129_rdn_cert (63619157583 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS003G016082F02AtanDown = N3.frac (63619157583) (1099511627776) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (63619157583 : Int) * 1099511627776 = (63619157583 : Int) * 1099511627776 := rfl
  have hBridge10 : (rdn q11EdgeS003G016082F02AtanRatio) = q11EdgeS003G016082F02AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS003G016082F02AtanUp_exact : rup q11EdgeS003G016082F02AtanRatio = q11EdgeS003G016082F02AtanUp := by
  have hBridge1 : q11EdgeS003G016082F02AtanRatio = N3.frac (22344647806250000000) (386176130187295497389) := rfl
  have hInt2 : 0 < (386176130187295497389 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : ((63619157584 : Int)-1) * 386176130187295497389 < (22344647806250000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 352689413422843949212 rfl
  have hInt4 : (22344647806250000000 : Int) * 1099511627776 ≤ (63619157584 : Int) * 386176130187295497389 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 33486716764451548176 rfl
  have hBridge5 : (rup q11EdgeS003G016082F02AtanRatio) = N3.frac (63619157584) 1099511627776 := root129_rup_cert (63619157584 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS003G016082F02AtanUp = N3.frac (3976197349) (68719476736) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (63619157584 : Int) * 68719476736 = (3976197349 : Int) * 1099511627776 := rfl
  have hBridge10 : (rup q11EdgeS003G016082F02AtanRatio) = q11EdgeS003G016082F02AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS003G016082F02AtanH0 : Rat := ((993058960605162463528754766509518524697528757671014816044357585532162614445145489433528739752811134075368419101032800354877 : Rat) / (385 * 2 ^ 400))
def q11EdgeS003G016082F02AtanH1 : Rat := ((820707037450134318140856973841352671139350471170398824211954895337784165505164609945295886920164841 : Rat) / (1155 * 2 ^ 320))
def q11EdgeS003G016082F02AtanH2 : Rat := ((135722728564494807392063958808407930249080279063359023968825014189818181757 : Rat) / (385 * 2 ^ 240))
def q11EdgeS003G016082F02AtanH3 : Rat := ((16034770321683649365696949676349266592550747326791 : Rat) / (77 * 2 ^ 160))
def q11EdgeS003G016082F02AtanH4 : Rat := ((13261757440856785644150935 : Rat) / (99 * 2 ^ 80))
def q11EdgeS003G016082F02AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS003G016082F02AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS003G016082F02AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS003G016082F02AtanP1 : Rat := ((4047397211570586401889 : Rat) / (1 * 2 ^ 80))
def q11EdgeS003G016082F02AtanP2 : Rat := ((16381424188229358144605696305178635422768321 : Rat) / (1 * 2 ^ 160))
def q11EdgeS003G016082F02AtanP3 : Rat := ((66302130580994461068176452049899515076323647577825027627043758369 : Rat) / (1 * 2 ^ 240))
def q11EdgeS003G016082F02AtanP4 : Rat := ((268351058434705885459569715510968023447874885931241341549170128415775426776723241159041 : Rat) / (1 * 2 ^ 320))
def q11EdgeS003G016082F02AtanP5 : Rat := ((1086123325630644091289711535445503065168666014809506458660962901244347611485121742536376849985150234191828449 : Rat) / (1 * 2 ^ 400))
def q11EdgeS003G016082F02AtanP6 : Rat := ((4395972519579240911598911765403211298950197153530590961366981119070106295004520053173658635405815556811586098681676835520857540161 : Rat) / (1 * 2 ^ 480))
theorem q11EdgeS003G016082F02AtanH6_exact : hsum (-q11EdgeS003G016082F02AtanDown ^ 2) 6 0 = q11EdgeS003G016082F02AtanH6 := by
  have hBridge1 : q11EdgeS003G016082F02AtanDown = N3.frac (63619157583) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (63619157583 : Int) * (63619157583 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (4047397211570586401889 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS003G016082F02AtanDown * q11EdgeS003G016082F02AtanDown) = N3.frac (4047397211570586401889) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G016082F02AtanDown ^ 2) = (q11EdgeS003G016082F02AtanDown * q11EdgeS003G016082F02AtanDown) := pow_two q11EdgeS003G016082F02AtanDown
  have hBridge8 : (q11EdgeS003G016082F02AtanDown ^ 2) = N3.frac (4047397211570586401889) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G016082F02AtanDown ^ 2)) = N3.frac (-4047397211570586401889) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (4047397211570586401889) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G016082F02AtanH6 = N3.frac (0) (1) := rfl
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge15 : (0 : Rat) = q11EdgeS003G016082F02AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS003G016082F02AtanH5_exact : hsum (-q11EdgeS003G016082F02AtanDown ^ 2) 5 1 = q11EdgeS003G016082F02AtanH5 := by
  have hBridge1 : q11EdgeS003G016082F02AtanDown = N3.frac (63619157583) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (63619157583 : Int) * (63619157583 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (4047397211570586401889 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS003G016082F02AtanDown * q11EdgeS003G016082F02AtanDown) = N3.frac (4047397211570586401889) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G016082F02AtanDown ^ 2) = (q11EdgeS003G016082F02AtanDown * q11EdgeS003G016082F02AtanDown) := pow_two q11EdgeS003G016082F02AtanDown
  have hBridge8 : (q11EdgeS003G016082F02AtanDown ^ 2) = N3.frac (4047397211570586401889) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G016082F02AtanDown ^ 2)) = N3.frac (-4047397211570586401889) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (4047397211570586401889) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G016082F02AtanH5 = N3.frac (1) (11) := rfl
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G016082F02AtanH6 = N3.frac (0) (1) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (-4047397211570586401889 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS003G016082F02AtanDown ^ 2)) * q11EdgeS003G016082F02AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS003G016082F02AtanDown ^ 2)) * q11EdgeS003G016082F02AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS003G016082F02AtanDown ^ 2)) * q11EdgeS003G016082F02AtanH6)) = q11EdgeS003G016082F02AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G016082F02AtanDown ^ 2) 5 0 q11EdgeS003G016082F02AtanH6 q11EdgeS003G016082F02AtanH5 q11EdgeS003G016082F02AtanH6_exact hBridge33
private theorem root158SharedFracBridge_ce2f7d17eabdc530 : q11EdgeS003G016082F02AtanH4 = N3.frac (13261757440856785644150935) (((99 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS003G016082F02AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G016082F02AtanH4_exact : hsum (-q11EdgeS003G016082F02AtanDown ^ 2) 4 2 = q11EdgeS003G016082F02AtanH4 := by
  have hBridge1 : q11EdgeS003G016082F02AtanDown = N3.frac (63619157583) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (63619157583 : Int) * (63619157583 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (4047397211570586401889 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS003G016082F02AtanDown * q11EdgeS003G016082F02AtanDown) = N3.frac (4047397211570586401889) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G016082F02AtanDown ^ 2) = (q11EdgeS003G016082F02AtanDown * q11EdgeS003G016082F02AtanDown) := pow_two q11EdgeS003G016082F02AtanDown
  have hBridge8 : (q11EdgeS003G016082F02AtanDown ^ 2) = N3.frac (4047397211570586401889) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G016082F02AtanDown ^ 2)) = N3.frac (-4047397211570586401889) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (4047397211570586401889) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G016082F02AtanH4 = N3.frac (13261757440856785644150935) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_ce2f7d17eabdc530
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G016082F02AtanH5 = N3.frac (1) (11) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-4047397211570586401889 : Int) * (1 : Int) * (((11 * 2 ^ 80 : Nat) : Int) : Int) = (-4047397211570586401889 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS003G016082F02AtanDown ^ 2)) * q11EdgeS003G016082F02AtanH5) = N3.frac (-4047397211570586401889) (((11 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 80 : Nat) : Int) + (-4047397211570586401889 : Int) * 9) * (((99 * 2 ^ 80 : Nat) : Int) : Int) = (13261757440856785644150935 : Int) * 9 * ((11 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS003G016082F02AtanDown ^ 2)) * q11EdgeS003G016082F02AtanH5)) = N3.frac (13261757440856785644150935) (((99 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (13261757440856785644150935 : Int) * ((99 * 2 ^ 80 : Nat) : Int) = (13261757440856785644150935 : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS003G016082F02AtanDown ^ 2)) * q11EdgeS003G016082F02AtanH5)) = q11EdgeS003G016082F02AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G016082F02AtanDown ^ 2) 4 1 q11EdgeS003G016082F02AtanH5 q11EdgeS003G016082F02AtanH4 q11EdgeS003G016082F02AtanH5_exact hBridge33
private theorem root158SharedFracBridge_553b838a59343e68 : q11EdgeS003G016082F02AtanH3 = N3.frac (16034770321683649365696949676349266592550747326791) (((77 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS003G016082F02AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G016082F02AtanH3_exact : hsum (-q11EdgeS003G016082F02AtanDown ^ 2) 3 3 = q11EdgeS003G016082F02AtanH3 := by
  have hBridge1 : q11EdgeS003G016082F02AtanDown = N3.frac (63619157583) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (63619157583 : Int) * (63619157583 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (4047397211570586401889 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS003G016082F02AtanDown * q11EdgeS003G016082F02AtanDown) = N3.frac (4047397211570586401889) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G016082F02AtanDown ^ 2) = (q11EdgeS003G016082F02AtanDown * q11EdgeS003G016082F02AtanDown) := pow_two q11EdgeS003G016082F02AtanDown
  have hBridge8 : (q11EdgeS003G016082F02AtanDown ^ 2) = N3.frac (4047397211570586401889) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G016082F02AtanDown ^ 2)) = N3.frac (-4047397211570586401889) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (4047397211570586401889) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G016082F02AtanH3 = N3.frac (16034770321683649365696949676349266592550747326791) (((77 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_553b838a59343e68
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G016082F02AtanH4 = N3.frac (13261757440856785644150935) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_ce2f7d17eabdc530
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((11 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-4047397211570586401889 : Int) * (13261757440856785644150935 : Int) * (((11 * 2 ^ 160 : Nat) : Int) : Int) = (-5963955565183247791940497647120946237787235135 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS003G016082F02AtanDown ^ 2)) * q11EdgeS003G016082F02AtanH4) = N3.frac (-5963955565183247791940497647120946237787235135) (((11 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((77 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 160 : Nat) : Int) + (-5963955565183247791940497647120946237787235135 : Int) * 7) * (((77 * 2 ^ 160 : Nat) : Int) : Int) = (16034770321683649365696949676349266592550747326791 : Int) * 7 * ((11 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS003G016082F02AtanDown ^ 2)) * q11EdgeS003G016082F02AtanH4)) = N3.frac (16034770321683649365696949676349266592550747326791) (((77 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((77 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt31 : (((77 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt32 : (16034770321683649365696949676349266592550747326791 : Int) * ((77 * 2 ^ 160 : Nat) : Int) = (16034770321683649365696949676349266592550747326791 : Int) * ((77 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS003G016082F02AtanDown ^ 2)) * q11EdgeS003G016082F02AtanH4)) = q11EdgeS003G016082F02AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G016082F02AtanDown ^ 2) 3 2 q11EdgeS003G016082F02AtanH4 q11EdgeS003G016082F02AtanH3 q11EdgeS003G016082F02AtanH4_exact hBridge33
private theorem root158SharedFracBridge_44513d5d88fe0d99 : q11EdgeS003G016082F02AtanH2 = N3.frac (135722728564494807392063958808407930249080279063359023968825014189818181757) (((385 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS003G016082F02AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G016082F02AtanH2_exact : hsum (-q11EdgeS003G016082F02AtanDown ^ 2) 2 4 = q11EdgeS003G016082F02AtanH2 := by
  have hBridge1 : q11EdgeS003G016082F02AtanDown = N3.frac (63619157583) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (63619157583 : Int) * (63619157583 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (4047397211570586401889 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS003G016082F02AtanDown * q11EdgeS003G016082F02AtanDown) = N3.frac (4047397211570586401889) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G016082F02AtanDown ^ 2) = (q11EdgeS003G016082F02AtanDown * q11EdgeS003G016082F02AtanDown) := pow_two q11EdgeS003G016082F02AtanDown
  have hBridge8 : (q11EdgeS003G016082F02AtanDown ^ 2) = N3.frac (4047397211570586401889) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G016082F02AtanDown ^ 2)) = N3.frac (-4047397211570586401889) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (4047397211570586401889) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G016082F02AtanH2 = N3.frac (135722728564494807392063958808407930249080279063359023968825014189818181757) (((385 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_44513d5d88fe0d99
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G016082F02AtanH3 = N3.frac (16034770321683649365696949676349266592550747326791) (((77 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_553b838a59343e68
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((77 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt22 : (((77 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt23 : (-4047397211570586401889 : Int) * (16034770321683649365696949676349266592550747326791 : Int) * (((77 * 2 ^ 240 : Nat) : Int) : Int) = (-64899084688157197169989749759359093927196199212727161307732661942708199 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((77 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS003G016082F02AtanDown ^ 2)) * q11EdgeS003G016082F02AtanH3) = N3.frac (-64899084688157197169989749759359093927196199212727161307732661942708199) (((77 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((77 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt27 : (((385 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt28 : ((1 : Int) * ((77 * 2 ^ 240 : Nat) : Int) + (-64899084688157197169989749759359093927196199212727161307732661942708199 : Int) * 5) * (((385 * 2 ^ 240 : Nat) : Int) : Int) = (135722728564494807392063958808407930249080279063359023968825014189818181757 : Int) * 5 * ((77 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS003G016082F02AtanDown ^ 2)) * q11EdgeS003G016082F02AtanH3)) = N3.frac (135722728564494807392063958808407930249080279063359023968825014189818181757) (((385 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((385 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt31 : (((385 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt32 : (135722728564494807392063958808407930249080279063359023968825014189818181757 : Int) * ((385 * 2 ^ 240 : Nat) : Int) = (135722728564494807392063958808407930249080279063359023968825014189818181757 : Int) * ((385 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS003G016082F02AtanDown ^ 2)) * q11EdgeS003G016082F02AtanH3)) = q11EdgeS003G016082F02AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G016082F02AtanDown ^ 2) 2 3 q11EdgeS003G016082F02AtanH3 q11EdgeS003G016082F02AtanH2 q11EdgeS003G016082F02AtanH3_exact hBridge33
private theorem root158SharedFracBridge_98906de48f473b24 : q11EdgeS003G016082F02AtanH1 = N3.frac (820707037450134318140856973841352671139350471170398824211954895337784165505164609945295886920164841) (((1155 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS003G016082F02AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G016082F02AtanH1_exact : hsum (-q11EdgeS003G016082F02AtanDown ^ 2) 1 5 = q11EdgeS003G016082F02AtanH1 := by
  have hBridge1 : q11EdgeS003G016082F02AtanDown = N3.frac (63619157583) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (63619157583 : Int) * (63619157583 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (4047397211570586401889 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS003G016082F02AtanDown * q11EdgeS003G016082F02AtanDown) = N3.frac (4047397211570586401889) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G016082F02AtanDown ^ 2) = (q11EdgeS003G016082F02AtanDown * q11EdgeS003G016082F02AtanDown) := pow_two q11EdgeS003G016082F02AtanDown
  have hBridge8 : (q11EdgeS003G016082F02AtanDown ^ 2) = N3.frac (4047397211570586401889) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G016082F02AtanDown ^ 2)) = N3.frac (-4047397211570586401889) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (4047397211570586401889) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G016082F02AtanH1 = N3.frac (820707037450134318140856973841352671139350471170398824211954895337784165505164609945295886920164841) (((1155 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_98906de48f473b24
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G016082F02AtanH2 = N3.frac (135722728564494807392063958808407930249080279063359023968825014189818181757) (((385 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_44513d5d88fe0d99
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((385 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt22 : (((385 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt23 : (-4047397211570586401889 : Int) * (135722728564494807392063958808407930249080279063359023968825014189818181757 : Int) * (((385 * 2 ^ 320 : Nat) : Int) : Int) = (-549323793138687860408794344641630994230256645637497405885374557923476306794000604514838850138973 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((385 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS003G016082F02AtanDown ^ 2)) * q11EdgeS003G016082F02AtanH2) = N3.frac (-549323793138687860408794344641630994230256645637497405885374557923476306794000604514838850138973) (((385 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((385 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt27 : (((1155 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt28 : ((1 : Int) * ((385 * 2 ^ 320 : Nat) : Int) + (-549323793138687860408794344641630994230256645637497405885374557923476306794000604514838850138973 : Int) * 3) * (((1155 * 2 ^ 320 : Nat) : Int) : Int) = (820707037450134318140856973841352671139350471170398824211954895337784165505164609945295886920164841 : Int) * 3 * ((385 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS003G016082F02AtanDown ^ 2)) * q11EdgeS003G016082F02AtanH2)) = N3.frac (820707037450134318140856973841352671139350471170398824211954895337784165505164609945295886920164841) (((1155 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((1155 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt31 : (((1155 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt32 : (820707037450134318140856973841352671139350471170398824211954895337784165505164609945295886920164841 : Int) * ((1155 * 2 ^ 320 : Nat) : Int) = (820707037450134318140856973841352671139350471170398824211954895337784165505164609945295886920164841 : Int) * ((1155 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS003G016082F02AtanDown ^ 2)) * q11EdgeS003G016082F02AtanH2)) = q11EdgeS003G016082F02AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G016082F02AtanDown ^ 2) 1 4 q11EdgeS003G016082F02AtanH2 q11EdgeS003G016082F02AtanH1 q11EdgeS003G016082F02AtanH2_exact hBridge33
private theorem root158SharedFracBridge_77afb21061adae3b : q11EdgeS003G016082F02AtanH0 = N3.frac (993058960605162463528754766509518524697528757671014816044357585532162614445145489433528739752811134075368419101032800354877) (((385 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS003G016082F02AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G016082F02AtanH0_exact : hsum (-q11EdgeS003G016082F02AtanDown ^ 2) 0 6 = q11EdgeS003G016082F02AtanH0 := by
  have hBridge1 : q11EdgeS003G016082F02AtanDown = N3.frac (63619157583) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (63619157583 : Int) * (63619157583 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (4047397211570586401889 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS003G016082F02AtanDown * q11EdgeS003G016082F02AtanDown) = N3.frac (4047397211570586401889) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G016082F02AtanDown ^ 2) = (q11EdgeS003G016082F02AtanDown * q11EdgeS003G016082F02AtanDown) := pow_two q11EdgeS003G016082F02AtanDown
  have hBridge8 : (q11EdgeS003G016082F02AtanDown ^ 2) = N3.frac (4047397211570586401889) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G016082F02AtanDown ^ 2)) = N3.frac (-4047397211570586401889) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (4047397211570586401889) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G016082F02AtanH0 = N3.frac (993058960605162463528754766509518524697528757671014816044357585532162614445145489433528739752811134075368419101032800354877) (((385 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_77afb21061adae3b
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G016082F02AtanH1 = N3.frac (820707037450134318140856973841352671139350471170398824211954895337784165505164609945295886920164841) (((1155 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_98906de48f473b24
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((1155 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt22 : (((385 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt23 : (-4047397211570586401889 : Int) * (820707037450134318140856973841352671139350471170398824211954895337784165505164609945295886920164841 : Int) * (((385 * 2 ^ 400 : Nat) : Int) : Int) = (-1107242458297343488774114711641046919407972568236236395446266735986720031338370498884721260041931027454302108474984594883 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((1155 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS003G016082F02AtanDown ^ 2)) * q11EdgeS003G016082F02AtanH1) = N3.frac (-1107242458297343488774114711641046919407972568236236395446266735986720031338370498884721260041931027454302108474984594883) (((385 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((385 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt27 : (((385 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt28 : ((1 : Int) * ((385 * 2 ^ 400 : Nat) : Int) + (-1107242458297343488774114711641046919407972568236236395446266735986720031338370498884721260041931027454302108474984594883 : Int) * 1) * (((385 * 2 ^ 400 : Nat) : Int) : Int) = (993058960605162463528754766509518524697528757671014816044357585532162614445145489433528739752811134075368419101032800354877 : Int) * 1 * ((385 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS003G016082F02AtanDown ^ 2)) * q11EdgeS003G016082F02AtanH1)) = N3.frac (993058960605162463528754766509518524697528757671014816044357585532162614445145489433528739752811134075368419101032800354877) (((385 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((385 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt31 : (((385 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt32 : (993058960605162463528754766509518524697528757671014816044357585532162614445145489433528739752811134075368419101032800354877 : Int) * ((385 * 2 ^ 400 : Nat) : Int) = (993058960605162463528754766509518524697528757671014816044357585532162614445145489433528739752811134075368419101032800354877 : Int) * ((385 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS003G016082F02AtanDown ^ 2)) * q11EdgeS003G016082F02AtanH1)) = q11EdgeS003G016082F02AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G016082F02AtanDown ^ 2) 0 5 q11EdgeS003G016082F02AtanH1 q11EdgeS003G016082F02AtanH0 q11EdgeS003G016082F02AtanH1_exact hBridge33
theorem q11EdgeS003G016082F02AtanP0_exact : (q11EdgeS003G016082F02AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS003G016082F02AtanP0 := by
  have hBridge1 : q11EdgeS003G016082F02AtanP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS003G016082F02AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_1b4d289482d9c26d : q11EdgeS003G016082F02AtanP1 = N3.frac (4047397211570586401889) (((1 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS003G016082F02AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G016082F02AtanP1_exact : (q11EdgeS003G016082F02AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS003G016082F02AtanP1 := by
  have hBridge1 : q11EdgeS003G016082F02AtanP1 = N3.frac (4047397211570586401889) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_1b4d289482d9c26d
  have hBridge2 : q11EdgeS003G016082F02AtanP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS003G016082F02AtanDown = N3.frac (63619157583) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (63619157583 : Int) * (63619157583 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (4047397211570586401889 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS003G016082F02AtanDown * q11EdgeS003G016082F02AtanDown) = N3.frac (4047397211570586401889) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G016082F02AtanDown ^ 2) = (q11EdgeS003G016082F02AtanDown * q11EdgeS003G016082F02AtanDown) := pow_two q11EdgeS003G016082F02AtanDown
  have hBridge10 : (q11EdgeS003G016082F02AtanDown ^ 2) = N3.frac (4047397211570586401889) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (4047397211570586401889 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (4047397211570586401889 : Int) * 1 * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G016082F02AtanP0 * (q11EdgeS003G016082F02AtanDown ^ 2)) = N3.frac (4047397211570586401889) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (4047397211570586401889 : Int) * ((1 * 2 ^ 80 : Nat) : Int) = (4047397211570586401889 : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G016082F02AtanP0 * (q11EdgeS003G016082F02AtanDown ^ 2)) = q11EdgeS003G016082F02AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G016082F02AtanDown ^ 2) 0 q11EdgeS003G016082F02AtanP0 q11EdgeS003G016082F02AtanP1 q11EdgeS003G016082F02AtanP0_exact hBridge19
private theorem root158SharedFracBridge_a2fc2acd46fb7efd : q11EdgeS003G016082F02AtanP2 = N3.frac (16381424188229358144605696305178635422768321) (((1 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS003G016082F02AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G016082F02AtanP2_exact : (q11EdgeS003G016082F02AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS003G016082F02AtanP2 := by
  have hBridge1 : q11EdgeS003G016082F02AtanP2 = N3.frac (16381424188229358144605696305178635422768321) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_a2fc2acd46fb7efd
  have hBridge2 : q11EdgeS003G016082F02AtanP1 = N3.frac (4047397211570586401889) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_1b4d289482d9c26d
  have hBridge3 : q11EdgeS003G016082F02AtanDown = N3.frac (63619157583) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (63619157583 : Int) * (63619157583 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (4047397211570586401889 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS003G016082F02AtanDown * q11EdgeS003G016082F02AtanDown) = N3.frac (4047397211570586401889) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G016082F02AtanDown ^ 2) = (q11EdgeS003G016082F02AtanDown * q11EdgeS003G016082F02AtanDown) := pow_two q11EdgeS003G016082F02AtanDown
  have hBridge10 : (q11EdgeS003G016082F02AtanDown ^ 2) = N3.frac (4047397211570586401889) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (4047397211570586401889 : Int) * (4047397211570586401889 : Int) * (((1 * 2 ^ 160 : Nat) : Int) : Int) = (16381424188229358144605696305178635422768321 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G016082F02AtanP1 * (q11EdgeS003G016082F02AtanDown ^ 2)) = N3.frac (16381424188229358144605696305178635422768321) (((1 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (16381424188229358144605696305178635422768321 : Int) * ((1 * 2 ^ 160 : Nat) : Int) = (16381424188229358144605696305178635422768321 : Int) * ((1 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G016082F02AtanP1 * (q11EdgeS003G016082F02AtanDown ^ 2)) = q11EdgeS003G016082F02AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G016082F02AtanDown ^ 2) 1 q11EdgeS003G016082F02AtanP1 q11EdgeS003G016082F02AtanP2 q11EdgeS003G016082F02AtanP1_exact hBridge19
private theorem root158SharedFracBridge_9ae13b378f51bf78 : q11EdgeS003G016082F02AtanP3 = N3.frac (66302130580994461068176452049899515076323647577825027627043758369) (((1 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS003G016082F02AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G016082F02AtanP3_exact : (q11EdgeS003G016082F02AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS003G016082F02AtanP3 := by
  have hBridge1 : q11EdgeS003G016082F02AtanP3 = N3.frac (66302130580994461068176452049899515076323647577825027627043758369) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_9ae13b378f51bf78
  have hBridge2 : q11EdgeS003G016082F02AtanP2 = N3.frac (16381424188229358144605696305178635422768321) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_a2fc2acd46fb7efd
  have hBridge3 : q11EdgeS003G016082F02AtanDown = N3.frac (63619157583) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (63619157583 : Int) * (63619157583 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (4047397211570586401889 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS003G016082F02AtanDown * q11EdgeS003G016082F02AtanDown) = N3.frac (4047397211570586401889) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G016082F02AtanDown ^ 2) = (q11EdgeS003G016082F02AtanDown * q11EdgeS003G016082F02AtanDown) := pow_two q11EdgeS003G016082F02AtanDown
  have hBridge10 : (q11EdgeS003G016082F02AtanDown ^ 2) = N3.frac (4047397211570586401889) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (16381424188229358144605696305178635422768321 : Int) * (4047397211570586401889 : Int) * (((1 * 2 ^ 240 : Nat) : Int) : Int) = (66302130580994461068176452049899515076323647577825027627043758369 : Int) * ((1 * 2 ^ 160 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G016082F02AtanP2 * (q11EdgeS003G016082F02AtanDown ^ 2)) = N3.frac (66302130580994461068176452049899515076323647577825027627043758369) (((1 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (66302130580994461068176452049899515076323647577825027627043758369 : Int) * ((1 * 2 ^ 240 : Nat) : Int) = (66302130580994461068176452049899515076323647577825027627043758369 : Int) * ((1 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G016082F02AtanP2 * (q11EdgeS003G016082F02AtanDown ^ 2)) = q11EdgeS003G016082F02AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G016082F02AtanDown ^ 2) 2 q11EdgeS003G016082F02AtanP2 q11EdgeS003G016082F02AtanP3 q11EdgeS003G016082F02AtanP2_exact hBridge19
private theorem root158SharedFracBridge_6af4982a208176e7 : q11EdgeS003G016082F02AtanP4 = N3.frac (268351058434705885459569715510968023447874885931241341549170128415775426776723241159041) (((1 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS003G016082F02AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G016082F02AtanP4_exact : (q11EdgeS003G016082F02AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS003G016082F02AtanP4 := by
  have hBridge1 : q11EdgeS003G016082F02AtanP4 = N3.frac (268351058434705885459569715510968023447874885931241341549170128415775426776723241159041) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_6af4982a208176e7
  have hBridge2 : q11EdgeS003G016082F02AtanP3 = N3.frac (66302130580994461068176452049899515076323647577825027627043758369) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_9ae13b378f51bf78
  have hBridge3 : q11EdgeS003G016082F02AtanDown = N3.frac (63619157583) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (63619157583 : Int) * (63619157583 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (4047397211570586401889 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS003G016082F02AtanDown * q11EdgeS003G016082F02AtanDown) = N3.frac (4047397211570586401889) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G016082F02AtanDown ^ 2) = (q11EdgeS003G016082F02AtanDown * q11EdgeS003G016082F02AtanDown) := pow_two q11EdgeS003G016082F02AtanDown
  have hBridge10 : (q11EdgeS003G016082F02AtanDown ^ 2) = N3.frac (4047397211570586401889) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (66302130580994461068176452049899515076323647577825027627043758369 : Int) * (4047397211570586401889 : Int) * (((1 * 2 ^ 320 : Nat) : Int) : Int) = (268351058434705885459569715510968023447874885931241341549170128415775426776723241159041 : Int) * ((1 * 2 ^ 240 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G016082F02AtanP3 * (q11EdgeS003G016082F02AtanDown ^ 2)) = N3.frac (268351058434705885459569715510968023447874885931241341549170128415775426776723241159041) (((1 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (268351058434705885459569715510968023447874885931241341549170128415775426776723241159041 : Int) * ((1 * 2 ^ 320 : Nat) : Int) = (268351058434705885459569715510968023447874885931241341549170128415775426776723241159041 : Int) * ((1 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G016082F02AtanP3 * (q11EdgeS003G016082F02AtanDown ^ 2)) = q11EdgeS003G016082F02AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G016082F02AtanDown ^ 2) 3 q11EdgeS003G016082F02AtanP3 q11EdgeS003G016082F02AtanP4 q11EdgeS003G016082F02AtanP3_exact hBridge19
private theorem root158SharedFracBridge_1f527d09f37c5ecf : q11EdgeS003G016082F02AtanP5 = N3.frac (1086123325630644091289711535445503065168666014809506458660962901244347611485121742536376849985150234191828449) (((1 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS003G016082F02AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G016082F02AtanP5_exact : (q11EdgeS003G016082F02AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS003G016082F02AtanP5 := by
  have hBridge1 : q11EdgeS003G016082F02AtanP5 = N3.frac (1086123325630644091289711535445503065168666014809506458660962901244347611485121742536376849985150234191828449) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_1f527d09f37c5ecf
  have hBridge2 : q11EdgeS003G016082F02AtanP4 = N3.frac (268351058434705885459569715510968023447874885931241341549170128415775426776723241159041) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_6af4982a208176e7
  have hBridge3 : q11EdgeS003G016082F02AtanDown = N3.frac (63619157583) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (63619157583 : Int) * (63619157583 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (4047397211570586401889 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS003G016082F02AtanDown * q11EdgeS003G016082F02AtanDown) = N3.frac (4047397211570586401889) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G016082F02AtanDown ^ 2) = (q11EdgeS003G016082F02AtanDown * q11EdgeS003G016082F02AtanDown) := pow_two q11EdgeS003G016082F02AtanDown
  have hBridge10 : (q11EdgeS003G016082F02AtanDown ^ 2) = N3.frac (4047397211570586401889) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (268351058434705885459569715510968023447874885931241341549170128415775426776723241159041 : Int) * (4047397211570586401889 : Int) * (((1 * 2 ^ 400 : Nat) : Int) : Int) = (1086123325630644091289711535445503065168666014809506458660962901244347611485121742536376849985150234191828449 : Int) * ((1 * 2 ^ 320 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G016082F02AtanP4 * (q11EdgeS003G016082F02AtanDown ^ 2)) = N3.frac (1086123325630644091289711535445503065168666014809506458660962901244347611485121742536376849985150234191828449) (((1 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (1086123325630644091289711535445503065168666014809506458660962901244347611485121742536376849985150234191828449 : Int) * ((1 * 2 ^ 400 : Nat) : Int) = (1086123325630644091289711535445503065168666014809506458660962901244347611485121742536376849985150234191828449 : Int) * ((1 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G016082F02AtanP4 * (q11EdgeS003G016082F02AtanDown ^ 2)) = q11EdgeS003G016082F02AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G016082F02AtanDown ^ 2) 4 q11EdgeS003G016082F02AtanP4 q11EdgeS003G016082F02AtanP5 q11EdgeS003G016082F02AtanP4_exact hBridge19
private theorem root158SharedFracBridge_e784856be40e7ae9 : q11EdgeS003G016082F02AtanP6 = N3.frac (4395972519579240911598911765403211298950197153530590961366981119070106295004520053173658635405815556811586098681676835520857540161) (((1 * 2 ^ 480 : Nat) : Int)) := by simp only [q11EdgeS003G016082F02AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G016082F02AtanP6_exact : (q11EdgeS003G016082F02AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS003G016082F02AtanP6 := by
  have hBridge1 : q11EdgeS003G016082F02AtanP6 = N3.frac (4395972519579240911598911765403211298950197153530590961366981119070106295004520053173658635405815556811586098681676835520857540161) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_e784856be40e7ae9
  have hBridge2 : q11EdgeS003G016082F02AtanP5 = N3.frac (1086123325630644091289711535445503065168666014809506458660962901244347611485121742536376849985150234191828449) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_1f527d09f37c5ecf
  have hBridge3 : q11EdgeS003G016082F02AtanDown = N3.frac (63619157583) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (63619157583 : Int) * (63619157583 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (4047397211570586401889 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS003G016082F02AtanDown * q11EdgeS003G016082F02AtanDown) = N3.frac (4047397211570586401889) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G016082F02AtanDown ^ 2) = (q11EdgeS003G016082F02AtanDown * q11EdgeS003G016082F02AtanDown) := pow_two q11EdgeS003G016082F02AtanDown
  have hBridge10 : (q11EdgeS003G016082F02AtanDown ^ 2) = N3.frac (4047397211570586401889) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1086123325630644091289711535445503065168666014809506458660962901244347611485121742536376849985150234191828449 : Int) * (4047397211570586401889 : Int) * (((1 * 2 ^ 480 : Nat) : Int) : Int) = (4395972519579240911598911765403211298950197153530590961366981119070106295004520053173658635405815556811586098681676835520857540161 : Int) * ((1 * 2 ^ 400 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G016082F02AtanP5 * (q11EdgeS003G016082F02AtanDown ^ 2)) = N3.frac (4395972519579240911598911765403211298950197153530590961366981119070106295004520053173658635405815556811586098681676835520857540161) (((1 * 2 ^ 480 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (4395972519579240911598911765403211298950197153530590961366981119070106295004520053173658635405815556811586098681676835520857540161 : Int) * ((1 * 2 ^ 480 : Nat) : Int) = (4395972519579240911598911765403211298950197153530590961366981119070106295004520053173658635405815556811586098681676835520857540161 : Int) * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G016082F02AtanP5 * (q11EdgeS003G016082F02AtanDown ^ 2)) = q11EdgeS003G016082F02AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G016082F02AtanDown ^ 2) 5 q11EdgeS003G016082F02AtanP5 q11EdgeS003G016082F02AtanP6 q11EdgeS003G016082F02AtanP5_exact hBridge19
def q11EdgeS003G016082F02AtanSeries : QI := ⟨((992901013499876892181700117957245382260746622506607683270765765589154903063326181604687304373537297948385071345626784983952495161299661779483461594754197597553 : Rat) / (5005 * 2 ^ 520)), ((992901013515501459020444368385256192505301292631592331837014634322352594033757585629699912270931589300884401370400477614687625504267487233058252175948026892943 : Rat) / (5005 * 2 ^ 520))⟩
def q11EdgeS003G016082F02AtanShifted : QI := ⟨((992901013499876892181700117957245382260746622506607683270765765589154903063326181604687304373537297948385071345626784983952495161299661779483461594754197597553 : Rat) / (5005 * 2 ^ 520)), ((992901013515501459020444368385256192505301292631592331837014634322352594033757585629699912270931589300884401370400477614687625504267487233058252175948026892943 : Rat) / (5005 * 2 ^ 520))⟩
def q11EdgeS003G016082F02AtanPositive : QI := ⟨((495759093392652781078019367226194964072300927457450246253764387132495220405493755192629319703240259999205222198998438018609823584579113921352954818892901091396546749391656173 : Rat) / (95462799072265625 * 2 ^ 520)), ((495759093392950796041639362937529098446981746089070473708852672157638668279667484670665660740602501032848617766483296393203339942749694397918588200851677256425973944539982611 : Rat) / (95462799072265625 * 2 ^ 520))⟩
def q11EdgeS003G016082F02AtanValue : QI := ⟨((831780261891 : Rat) / 549755813888), ((207945065473 : Rat) / 137438953472)⟩
private theorem root158SharedFracBridge_ef2994f45c884538 : q11EdgeS003G016082F02AtanSeries.lo = N3.frac (992901013499876892181700117957245382260746622506607683270765765589154903063326181604687304373537297948385071345626784983952495161299661779483461594754197597553) (((5005 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS003G016082F02AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_4caa3734a0f83644 : q11EdgeS003G016082F02AtanSeries.hi = N3.frac (992901013515501459020444368385256192505301292631592331837014634322352594033757585629699912270931589300884401370400477614687625504267487233058252175948026892943) (((5005 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS003G016082F02AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G016082F02AtanSeries_exact : atser q11EdgeS003G016082F02AtanRatio = q11EdgeS003G016082F02AtanSeries := by
  refine q11Atser082_exact q11EdgeS003G016082F02AtanRatio q11EdgeS003G016082F02AtanDown q11EdgeS003G016082F02AtanUp q11EdgeS003G016082F02AtanH0 q11EdgeS003G016082F02AtanP6 q11EdgeS003G016082F02AtanSeries
    q11EdgeS003G016082F02AtanDown_exact q11EdgeS003G016082F02AtanUp_exact q11EdgeS003G016082F02AtanH0_exact q11EdgeS003G016082F02AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G016082F02AtanDown = N3.frac (63619157583) (1099511627776) := rfl
  have hBridge5 : q11EdgeS003G016082F02AtanUp = N3.frac (3976197349) (68719476736) := rfl
  have hBridge6 : q11EdgeS003G016082F02AtanH0 = N3.frac (993058960605162463528754766509518524697528757671014816044357585532162614445145489433528739752811134075368419101032800354877) (((385 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_77afb21061adae3b
  have hBridge7 : q11EdgeS003G016082F02AtanP6 = N3.frac (4395972519579240911598911765403211298950197153530590961366981119070106295004520053173658635405815556811586098681676835520857540161) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_e784856be40e7ae9
  have hInt8 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt9 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt10 : (0 : Int) * 1099511627776 ≤ (63619157583 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 63619157583 rfl
  have hBridge11 : (0 : Rat) ≤ q11EdgeS003G016082F02AtanDown := by simpa only [hBridge1, hBridge4] using N3.le hInt8 hInt9 hInt10
  have hInt12 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((385 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt14 : (((385 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt15 : (63619157583 : Int) * (993058960605162463528754766509518524697528757671014816044357585532162614445145489433528739752811134075368419101032800354877 : Int) * (((385 * 2 ^ 440 : Nat) : Int) : Int) = (63177574503950019810552339742331429892189759444946511653453741951972054283166983001633326298093488005977804453570192923828698185582291 : Int) * 1099511627776 * ((385 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS003G016082F02AtanDown * q11EdgeS003G016082F02AtanH0) = N3.frac (63177574503950019810552339742331429892189759444946511653453741951972054283166983001633326298093488005977804453570192923828698185582291) (((385 * 2 ^ 440 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hInt17 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt19 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (63619157583 : Int) * (4395972519579240911598911765403211298950197153530590961366981119070106295004520053173658635405815556811586098681676835520857540161 : Int) * (((1 * 2 ^ 520 : Nat) : Int) : Int) = (279668068453649280410531740094499627162158715179380711182321436907106778806452846960138527990531323063429185052201787153682207730796410190863 : Int) * 1099511627776 * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge21 : (q11EdgeS003G016082F02AtanDown * q11EdgeS003G016082F02AtanP6) = N3.frac (279668068453649280410531740094499627162158715179380711182321436907106778806452846960138527990531323063429185052201787153682207730796410190863) (((1 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt23 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt26 : (13 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (279668068453649280410531740094499627162158715179380711182321436907106778806452846960138527990531323063429185052201787153682207730796410190863 : Int) * 1 * (((13 * 2 ^ 520 : Nat) : Int) : Int) = (279668068453649280410531740094499627162158715179380711182321436907106778806452846960138527990531323063429185052201787153682207730796410190863 : Int) * ((1 * 2 ^ 520 : Nat) : Int) * (13 : Int) := rfl
  have hBridge28 : ((q11EdgeS003G016082F02AtanDown * q11EdgeS003G016082F02AtanP6) / (13 : Rat)) = N3.frac (279668068453649280410531740094499627162158715179380711182321436907106778806452846960138527990531323063429185052201787153682207730796410190863) (((13 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge21 hBridge22).trans (N3.div hInt23 hInt26 hInt24 hInt25 hInt27)
  have hInt29 : (((385 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt30 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt31 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt32 : ((63177574503950019810552339742331429892189759444946511653453741951972054283166983001633326298093488005977804453570192923828698185582291 : Int) * ((13 * 2 ^ 520 : Nat) : Int) - (279668068453649280410531740094499627162158715179380711182321436907106778806452846960138527990531323063429185052201787153682207730796410190863 : Int) * ((385 * 2 ^ 440 : Nat) : Int)) * (((5005 * 2 ^ 520 : Nat) : Int) : Int) = (992901013499876892181700117957245382260746622506607683270765765589154903063326181604687304373537297948385071345626784983952495161299661779483461594754197597553 : Int) * ((385 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge33 : ((q11EdgeS003G016082F02AtanDown * q11EdgeS003G016082F02AtanH0) - ((q11EdgeS003G016082F02AtanDown * q11EdgeS003G016082F02AtanP6) / (13 : Rat))) = N3.frac (992901013499876892181700117957245382260746622506607683270765765589154903063326181604687304373537297948385071345626784983952495161299661779483461594754197597553) (((5005 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge28).trans (N3.sub hInt29 hInt30 hInt31 hInt32)
  have hInt34 : (((385 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt35 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt36 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt37 : ((63177574503950019810552339742331429892189759444946511653453741951972054283166983001633326298093488005977804453570192923828698185582291 : Int) * ((13 * 2 ^ 520 : Nat) : Int) + (279668068453649280410531740094499627162158715179380711182321436907106778806452846960138527990531323063429185052201787153682207730796410190863 : Int) * ((385 * 2 ^ 440 : Nat) : Int)) * (((5005 * 2 ^ 520 : Nat) : Int) : Int) = (992901013499877107526112827267191298370186495271320598132976453712302513450832600076906985342229457255051624054745543824424985356675770114783414307990044562063 : Int) * ((385 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge38 : ((q11EdgeS003G016082F02AtanDown * q11EdgeS003G016082F02AtanH0) + ((q11EdgeS003G016082F02AtanDown * q11EdgeS003G016082F02AtanP6) / (13 : Rat))) = N3.frac (992901013499877107526112827267191298370186495271320598132976453712302513450832600076906985342229457255051624054745543824424985356675770114783414307990044562063) (((5005 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge28).trans (N3.add hInt34 hInt35 hInt36 hInt37)
  have hInt39 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((3976197349 : Int) * 1099511627776 - (63619157583 : Int) * 68719476736) * (1099511627776 : Int) = (1 : Int) * 68719476736 * 1099511627776 := rfl
  have hBridge43 : (q11EdgeS003G016082F02AtanUp - q11EdgeS003G016082F02AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt45 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt47 : ((992901013499877107526112827267191298370186495271320598132976453712302513450832600076906985342229457255051624054745543824424985356675770114783414307990044562063 : Int) * 1099511627776 + (1 : Int) * ((5005 * 2 ^ 520 : Nat) : Int)) * (((5005 * 2 ^ 520 : Nat) : Int) : Int) = (992901013515501459020444368385256192505301292631592331837014634322352594033757585629699912270931589300884401370400477614687625504267487233058252175948026892943 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) * 1099511627776 := rfl
  have hBridge48 : (((q11EdgeS003G016082F02AtanDown * q11EdgeS003G016082F02AtanH0) + ((q11EdgeS003G016082F02AtanDown * q11EdgeS003G016082F02AtanP6) / (13 : Rat))) + (q11EdgeS003G016082F02AtanUp - q11EdgeS003G016082F02AtanDown)) = N3.frac (992901013515501459020444368385256192505301292631592331837014634322352594033757585629699912270931589300884401370400477614687625504267487233058252175948026892943) (((5005 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge38 hBridge43).trans (N3.add hInt44 hInt45 hInt46 hInt47)
  have hInt49 : (2 : Nat) * 6 + 1 = 13 := rfl
  have hBridge50 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt49
  have hBridge51 : q11EdgeS003G016082F02AtanSeries.lo = N3.frac (992901013499876892181700117957245382260746622506607683270765765589154903063326181604687304373537297948385071345626784983952495161299661779483461594754197597553) (((5005 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_ef2994f45c884538
  have hBridge52 : q11EdgeS003G016082F02AtanSeries.hi = N3.frac (992901013515501459020444368385256192505301292631592331837014634322352594033757585629699912270931589300884401370400477614687625504267487233058252175948026892943) (((5005 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_4caa3734a0f83644
  have hInt53 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt54 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt55 : (992901013499876892181700117957245382260746622506607683270765765589154903063326181604687304373537297948385071345626784983952495161299661779483461594754197597553 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) = (992901013499876892181700117957245382260746622506607683270765765589154903063326181604687304373537297948385071345626784983952495161299661779483461594754197597553 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge56 : ((q11EdgeS003G016082F02AtanDown * q11EdgeS003G016082F02AtanH0) - ((q11EdgeS003G016082F02AtanDown * q11EdgeS003G016082F02AtanP6) / (13 : Rat))) = q11EdgeS003G016082F02AtanSeries.lo := by simpa only [hBridge33, hBridge51] using N3.eq hInt53 hInt54 hInt55
  have hInt57 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt58 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt59 : (992901013515501459020444368385256192505301292631592331837014634322352594033757585629699912270931589300884401370400477614687625504267487233058252175948026892943 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) = (992901013515501459020444368385256192505301292631592331837014634322352594033757585629699912270931589300884401370400477614687625504267487233058252175948026892943 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge60 : (((q11EdgeS003G016082F02AtanDown * q11EdgeS003G016082F02AtanH0) + ((q11EdgeS003G016082F02AtanDown * q11EdgeS003G016082F02AtanP6) / (13 : Rat))) + (q11EdgeS003G016082F02AtanUp - q11EdgeS003G016082F02AtanDown)) = q11EdgeS003G016082F02AtanSeries.hi := by simpa only [hBridge48, hBridge52] using N3.eq hInt57 hInt58 hInt59
  simp only [q11QIFields082, q11AtserFinish082, abs_of_nonneg hBridge11, nAtan, hBridge50]
  exact ⟨hBridge56, hBridge60⟩
private theorem root158SharedFracBridge_f9cbf678a887d9ad : q11EdgeS003G016082F02AtanShifted.lo = N3.frac (992901013499876892181700117957245382260746622506607683270765765589154903063326181604687304373537297948385071345626784983952495161299661779483461594754197597553) (((5005 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS003G016082F02AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_2f90664d550e05bf : q11EdgeS003G016082F02AtanShifted.hi = N3.frac (992901013515501459020444368385256192505301292631592331837014634322352594033757585629699912270931589300884401370400477614687625504267487233058252175948026892943) (((5005 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS003G016082F02AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G016082F02AtanShifted_exact : atanS q11EdgeS003G016082F02AtanReduced = q11EdgeS003G016082F02AtanShifted := by
  refine q11AtanS082_exact q11EdgeS003G016082F02AtanReduced q11EdgeS003G016082F02AtanRatio q11EdgeS003G016082F02AtanIndex q11EdgeS003G016082F02AtanSeries q11EdgeS003G016082F02AtanShifted
    q11EdgeS003G016082F02AtanIndex_exact q11EdgeS003G016082F02AtanRatio_exact q11EdgeS003G016082F02AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G016082F02AtanSeries.lo = N3.frac (992901013499876892181700117957245382260746622506607683270765765589154903063326181604687304373537297948385071345626784983952495161299661779483461594754197597553) (((5005 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_ef2994f45c884538
  have hBridge5 : q11EdgeS003G016082F02AtanSeries.hi = N3.frac (992901013515501459020444368385256192505301292631592331837014634322352594033757585629699912270931589300884401370400477614687625504267487233058252175948026892943) (((5005 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_4caa3734a0f83644
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt8 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt9 : ((0 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) + (992901013499876892181700117957245382260746622506607683270765765589154903063326181604687304373537297948385071345626784983952495161299661779483461594754197597553 : Int) * 1) * (((5005 * 2 ^ 520 : Nat) : Int) : Int) = (992901013499876892181700117957245382260746622506607683270765765589154903063326181604687304373537297948385071345626784983952495161299661779483461594754197597553 : Int) * 1 * ((5005 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge10 : ((0 : Rat) + q11EdgeS003G016082F02AtanSeries.lo) = N3.frac (992901013499876892181700117957245382260746622506607683270765765589154903063326181604687304373537297948385071345626784983952495161299661779483461594754197597553) (((5005 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge4).trans (N3.add hInt6 hInt7 hInt8 hInt9)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt13 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt14 : ((0 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) + (992901013515501459020444368385256192505301292631592331837014634322352594033757585629699912270931589300884401370400477614687625504267487233058252175948026892943 : Int) * 1) * (((5005 * 2 ^ 520 : Nat) : Int) : Int) = (992901013515501459020444368385256192505301292631592331837014634322352594033757585629699912270931589300884401370400477614687625504267487233058252175948026892943 : Int) * 1 * ((5005 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge15 : ((0 : Rat) + q11EdgeS003G016082F02AtanSeries.hi) = N3.frac (992901013515501459020444368385256192505301292631592331837014634322352594033757585629699912270931589300884401370400477614687625504267487233058252175948026892943) (((5005 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge5).trans (N3.add hInt11 hInt12 hInt13 hInt14)
  have hBridge16 : q11EdgeS003G016082F02AtanShifted.lo = N3.frac (992901013499876892181700117957245382260746622506607683270765765589154903063326181604687304373537297948385071345626784983952495161299661779483461594754197597553) (((5005 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_f9cbf678a887d9ad
  have hBridge17 : q11EdgeS003G016082F02AtanShifted.hi = N3.frac (992901013515501459020444368385256192505301292631592331837014634322352594033757585629699912270931589300884401370400477614687625504267487233058252175948026892943) (((5005 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_2f90664d550e05bf
  have hInt18 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt19 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt20 : (992901013499876892181700117957245382260746622506607683270765765589154903063326181604687304373537297948385071345626784983952495161299661779483461594754197597553 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) = (992901013499876892181700117957245382260746622506607683270765765589154903063326181604687304373537297948385071345626784983952495161299661779483461594754197597553 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge21 : ((0 : Rat) + q11EdgeS003G016082F02AtanSeries.lo) = q11EdgeS003G016082F02AtanShifted.lo := by simpa only [hBridge10, hBridge16] using N3.eq hInt18 hInt19 hInt20
  have hInt22 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt23 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt24 : (992901013515501459020444368385256192505301292631592331837014634322352594033757585629699912270931589300884401370400477614687625504267487233058252175948026892943 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) = (992901013515501459020444368385256192505301292631592331837014634322352594033757585629699912270931589300884401370400477614687625504267487233058252175948026892943 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge25 : ((0 : Rat) + q11EdgeS003G016082F02AtanSeries.hi) = q11EdgeS003G016082F02AtanShifted.hi := by simpa only [hBridge15, hBridge17] using N3.eq hInt22 hInt23 hInt24
  simp only [q11QIFields082, q11EdgeS003G016082F02AtanIndex, atTab, add, pt]
  exact ⟨hBridge21, hBridge25⟩
private theorem root158SharedFracBridge_9f57a1b982e643ff : q11EdgeS003G016082F02AtanPositive.lo = N3.frac (495759093392652781078019367226194964072300927457450246253764387132495220405493755192629319703240259999205222198998438018609823584579113921352954818892901091396546749391656173) (((95462799072265625 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS003G016082F02AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_94ad66dbc284c3cd : q11EdgeS003G016082F02AtanPositive.hi = N3.frac (495759093392950796041639362937529098446981746089070473708852672157638668279667484670665660740602501032848617766483296393203339942749694397918588200851677256425973944539982611) (((95462799072265625 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS003G016082F02AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G016082F02AtanPositive_exact : atanP q11EdgeS003G016082F02AtanMagnitude = q11EdgeS003G016082F02AtanPositive := by
  refine q11AtanP082_exact q11EdgeS003G016082F02AtanMagnitude q11EdgeS003G016082F02AtanReduced q11EdgeS003G016082F02AtanShifted q11EdgeS003G016082F02AtanPositive
    q11EdgeS003G016082F02AtanReduced_exact q11EdgeS003G016082F02AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G016082F02AtanMagnitude = N3.frac (386176130187295497389) (22344647806250000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (22344647806250000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 22344647806249999999 rfl
  have hInt7 : (1 : Int) * 22344647806250000000 < (386176130187295497389 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 363831482381045497388 rfl
  have hBridge8 : (1 : Rat) < q11EdgeS003G016082F02AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS003G016082F02AtanShifted.lo = N3.frac (992901013499876892181700117957245382260746622506607683270765765589154903063326181604687304373537297948385071345626784983952495161299661779483461594754197597553) (((5005 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_f9cbf678a887d9ad
  have hBridge24 : q11EdgeS003G016082F02AtanShifted.hi = N3.frac (992901013515501459020444368385256192505301292631592331837014634322352594033757585629699912270931589300884401370400477614687625504267487233058252175948026892943) (((5005 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_2f90664d550e05bf
  have hInt25 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt32 : (((95462799072265625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt33 : ((157079632679489661923 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) - (992901013515501459020444368385256192505301292631592331837014634322352594033757585629699912270931589300884401370400477614687625504267487233058252175948026892943 : Int) * 100000000000000000000) * (((95462799072265625 * 2 ^ 520 : Nat) : Int) : Int) = (495759093392652781078019367226194964072300927457450246253764387132495220405493755192629319703240259999205222198998438018609823584579113921352954818892901091396546749391656173 : Int) * 100000000000000000000 * ((5005 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS003G016082F02AtanShifted.hi) = N3.frac (495759093392652781078019367226194964072300927457450246253764387132495220405493755192629319703240259999205222198998438018609823584579113921352954818892901091396546749391656173) (((95462799072265625 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt42 : (((95462799072265625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt43 : ((314159265358979323847 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) - (992901013499876892181700117957245382260746622506607683270765765589154903063326181604687304373537297948385071345626784983952495161299661779483461594754197597553 : Int) * 200000000000000000000) * (((95462799072265625 * 2 ^ 520 : Nat) : Int) : Int) = (495759093392950796041639362937529098446981746089070473708852672157638668279667484670665660740602501032848617766483296393203339942749694397918588200851677256425973944539982611 : Int) * 200000000000000000000 * ((5005 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS003G016082F02AtanShifted.lo) = N3.frac (495759093392950796041639362937529098446981746089070473708852672157638668279667484670665660740602501032848617766483296393203339942749694397918588200851677256425973944539982611) (((95462799072265625 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS003G016082F02AtanPositive.lo = N3.frac (495759093392652781078019367226194964072300927457450246253764387132495220405493755192629319703240259999205222198998438018609823584579113921352954818892901091396546749391656173) (((95462799072265625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_9f57a1b982e643ff
  have hBridge46 : q11EdgeS003G016082F02AtanPositive.hi = N3.frac (495759093392950796041639362937529098446981746089070473708852672157638668279667484670665660740602501032848617766483296393203339942749694397918588200851677256425973944539982611) (((95462799072265625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_94ad66dbc284c3cd
  have hInt47 : (((95462799072265625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt48 : (((95462799072265625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt49 : (495759093392652781078019367226194964072300927457450246253764387132495220405493755192629319703240259999205222198998438018609823584579113921352954818892901091396546749391656173 : Int) * ((95462799072265625 * 2 ^ 520 : Nat) : Int) = (495759093392652781078019367226194964072300927457450246253764387132495220405493755192629319703240259999205222198998438018609823584579113921352954818892901091396546749391656173 : Int) * ((95462799072265625 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS003G016082F02AtanShifted.hi) = q11EdgeS003G016082F02AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((95462799072265625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt52 : (((95462799072265625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt53 : (495759093392950796041639362937529098446981746089070473708852672157638668279667484670665660740602501032848617766483296393203339942749694397918588200851677256425973944539982611 : Int) * ((95462799072265625 * 2 ^ 520 : Nat) : Int) = (495759093392950796041639362937529098446981746089070473708852672157638668279667484670665660740602501032848617766483296393203339942749694397918588200851677256425973944539982611 : Int) * ((95462799072265625 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS003G016082F02AtanShifted.lo) = q11EdgeS003G016082F02AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS003G016082F02AtanValue_exact : atanI q11EdgeS003G016082F02AtanArgument = q11EdgeS003G016082F02AtanValue := by
  refine q11AtanI082_exact q11EdgeS003G016082F02AtanArgument q11EdgeS003G016082F02AtanMagnitude q11EdgeS003G016082F02AtanPositive q11EdgeS003G016082F02AtanValue
    q11EdgeS003G016082F02AtanMagnitude_exact q11EdgeS003G016082F02AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G016082F02AtanArgument = N3.frac (386176130187295497389) (22344647806250000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (22344647806250000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 22344647806249999999 rfl
  have hInt7 : (0 : Int) * 22344647806250000000 ≤ (386176130187295497389 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 386176130187295497389 rfl
  have hBridge8 : (0 : Rat) ≤ q11EdgeS003G016082F02AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS003G016082F02AtanPositive.lo = N3.frac (495759093392652781078019367226194964072300927457450246253764387132495220405493755192629319703240259999205222198998438018609823584579113921352954818892901091396546749391656173) (((95462799072265625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_9f57a1b982e643ff
  have hBridge10 : q11EdgeS003G016082F02AtanPositive.hi = N3.frac (495759093392950796041639362937529098446981746089070473708852672157638668279667484670665660740602501032848617766483296393203339942749694397918588200851677256425973944539982611) (((95462799072265625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_94ad66dbc284c3cd
  have hInt11 : 0 < ((95462799072265625 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 95462799072265625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt12 : (1663560523782 : Int) * ((95462799072265625 * 2 ^ 520 : Nat) : Int) ≤ (495759093392652781078019367226194964072300927457450246253764387132495220405493755192629319703240259999205222198998438018609823584579113921352954818892901091396546749391656173 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 9671692820553101492163329422306038349850562697813343551746154725463194269179628361680039845898991697943738003897787909228883786241020676288801720526862328901416527748661248 rfl
  have hInt13 : (495759093392652781078019367226194964072300927457450246253764387132495220405493755192629319703240259999205222198998438018609823584579113921352954818892901091396546749391656173 : Int) * 1099511627776 < ((1663560523782 : Int)+1) * ((95462799072265625 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 317994707029850699696156959230136636787035306111097441875531311220959798750928294582135296395924014432860019077270975198793763594002107168349383891169675271098583472251338751 rfl
  have hBridge14 : (rdn q11EdgeS003G016082F02AtanPositive.lo) = N3.frac (1663560523782) 1099511627776 := root129_rdn_cert (1663560523782 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((95462799072265625 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 95462799072265625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt16 : ((1663560523784 : Int)-1) * ((95462799072265625 * 2 ^ 520 : Nat) : Int) < (495759093392950796041639362937529098446981746089070473708852672157638668279667484670665660740602501032848617766483296393203339942749694397918588200851677256425973944539982611 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 9676210721576206374976139707086137309949887280388759908186148812804330661483879491090775864586625884279870604871758109024613669483274729588548649166627007319828135344603135 rfl
  have hInt17 : (495759093392950796041639362937529098446981746089070473708852672157638668279667484670665660740602501032848617766483296393203339942749694397918588200851677256425973944539982611 : Int) * 1099511627776 ≤ (1663560523784 : Int) * ((95462799072265625 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 317990189128827594813344148945356537826935981528522025519091317133618662358624043452724560377236380246523886476297004998998033710759853115049636962529910592680171864655396864 rfl
  have hBridge18 : (rup q11EdgeS003G016082F02AtanPositive.hi) = N3.frac (1663560523784) 1099511627776 := root129_rup_cert (1663560523784 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS003G016082F02AtanValue.lo = N3.frac (831780261891) (549755813888) := rfl
  have hBridge20 : q11EdgeS003G016082F02AtanValue.hi = N3.frac (207945065473) (137438953472) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1663560523782 : Int) * 549755813888 = (831780261891 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn q11EdgeS003G016082F02AtanPositive.lo) = q11EdgeS003G016082F02AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1663560523784 : Int) * 137438953472 = (207945065473 : Int) * 1099511627776 := rfl
  have hBridge28 : (rup q11EdgeS003G016082F02AtanPositive.hi) = q11EdgeS003G016082F02AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS003G016082F02 : EV := ⟨⟨((449336154833 : Rat) / 137438953472), ((898672309711 : Rat) / 274877906944)⟩, ⟨((3483640001239 : Rat) / 2199023255552), ((108863750041 : Rat) / 68719476736)⟩, ⟨((831780261891 : Rat) / 549755813888), ((207945065473 : Rat) / 137438953472)⟩⟩
theorem q11EdgeS003G016082F02AtU_exact : edge q11EdgeS003G016082F02U q11EdgeS003G016082Y = q11EdgeS003G016082F02 := by
  refine q11Edge082_exact q11EdgeS003G016082F02U q11EdgeS003G016082Y q11EdgeS003G016082F02LogArgument q11EdgeS003G016082F02AtanArgument q11EdgeS003G016082F02LogValue q11EdgeS003G016082F02AtanValue q11EdgeS003G016082F02
    q11EdgeS003G016082F02LogArgument_exact q11EdgeS003G016082F02AtanArgument_exact q11EdgeS003G016082F02LogValue_exact q11EdgeS003G016082F02AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G016082F02U = N3.frac (386176130187295497389) (79343669753721805000) := rfl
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
  have hInt18 : (0 : Int) * 79343669753721805000 ≤ (386176130187295497389 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 386176130187295497389 rfl
  have hBridge19 : (0 : Rat) ≤ q11EdgeS003G016082F02U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt21 : 0 < (15868733950744361 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 15868733950744360 rfl
  have hInt22 : (0 : Int) * 15868733950744361 ≤ (4468929561250000 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 4468929561250000 rfl
  have hBridge23 : (0 : Rat) ≤ q11EdgeS003G016082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS003G016082F02LogValue.lo = N3.frac (3483640001239) (1099511627776) := rfl
  have hBridge25 : q11EdgeS003G016082F02LogValue.hi = N3.frac (108863750041) (34359738368) := rfl
  have hInt26 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) * (3483640001239 : Int) * (2199023255552 : Int) = (3483640001239 : Int) * 2 * 1099511627776 := rfl
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS003G016082F02LogValue.lo) = N3.frac (3483640001239) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1 : Int) * (108863750041 : Int) * (68719476736 : Int) = (108863750041 : Int) * 2 * 34359738368 := rfl
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS003G016082F02LogValue.hi) = N3.frac (108863750041) (68719476736) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS003G016082F02AtanValue.lo = N3.frac (831780261891) (549755813888) := rfl
  have hBridge37 : q11EdgeS003G016082F02AtanValue.hi = N3.frac (207945065473) (137438953472) := rfl
  have hInt38 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : ((3483640001239 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (1284616745687 : Int) * 2199023255552 * 1 := rfl
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G016082F02LogValue.lo) - (1 : Rat)) = N3.frac (1284616745687) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (79343669753721805000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt44 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (174478574969272077699629711360000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (386176130187295497389 : Int) * (1284616745687 : Int) * (174478574969272077699629711360000 : Int) = (496088323623202783647685185511243 : Int) * 79343669753721805000 * 2199023255552 := rfl
  have hBridge47 : (q11EdgeS003G016082F02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G016082F02LogValue.lo) - (1 : Rat))) = N3.frac (496088323623202783647685185511243) (174478574969272077699629711360000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (15868733950744361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt50 : (545245546778975242811342848 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (4468929561250000 : Int) * (831780261891 : Int) * (545245546778975242811342848 : Int) = (232322962551809795332734375 : Int) * 15868733950744361 * 549755813888 := rfl
  have hBridge52 : (q11EdgeS003G016082Y * q11EdgeS003G016082F02AtanValue.lo) = N3.frac (232322962551809795332734375) (545245546778975242811342848) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (174478574969272077699629711360000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (545245546778975242811342848 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt55 : (174478574969272077699629711360000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt56 : ((496088323623202783647685185511243 : Int) * 545245546778975242811342848 + (232322962551809795332734375 : Int) * 174478574969272077699629711360000) * (174478574969272077699629711360000 : Int) = (570431671639781918154160185511243 : Int) * 174478574969272077699629711360000 * 545245546778975242811342848 := rfl
  have hBridge57 : ((q11EdgeS003G016082F02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G016082F02LogValue.lo) - (1 : Rat))) + (q11EdgeS003G016082Y * q11EdgeS003G016082F02AtanValue.lo)) = N3.frac (570431671639781918154160185511243) (174478574969272077699629711360000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt59 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt60 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt61 : ((108863750041 : Int) * 1 - (1 : Int) * 68719476736) * (68719476736 : Int) = (40144273305 : Int) * 68719476736 * 1 := rfl
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G016082F02LogValue.hi) - (1 : Rat)) = N3.frac (40144273305) (68719476736) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (79343669753721805000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt64 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt65 : (1090491093557950485622685696000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt66 : (386176130187295497389 : Int) * (40144273305 : Int) * (1090491093557950485622685696000 : Int) = (3100552022821210257195985980129 : Int) * 79343669753721805000 * 68719476736 := rfl
  have hBridge67 : (q11EdgeS003G016082F02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G016082F02LogValue.hi) - (1 : Rat))) = N3.frac (3100552022821210257195985980129) (1090491093557950485622685696000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (15868733950744361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : (136311386694743810702835712 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt71 : (4468929561250000 : Int) * (207945065473 : Int) * (136311386694743810702835712 : Int) = (58080740638022275857578125 : Int) * 15868733950744361 * 137438953472 := rfl
  have hBridge72 : (q11EdgeS003G016082Y * q11EdgeS003G016082F02AtanValue.hi) = N3.frac (58080740638022275857578125) (136311386694743810702835712) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (1090491093557950485622685696000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (136311386694743810702835712 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (1090491093557950485622685696000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : ((3100552022821210257195985980129 : Int) * 136311386694743810702835712 + (58080740638022275857578125 : Int) * 1090491093557950485622685696000) * (1090491093557950485622685696000 : Int) = (3565197947925388464056610980129 : Int) * 1090491093557950485622685696000 * 136311386694743810702835712 := rfl
  have hBridge77 : ((q11EdgeS003G016082F02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G016082F02LogValue.hi) - (1 : Rat))) + (q11EdgeS003G016082Y * q11EdgeS003G016082F02AtanValue.hi)) = N3.frac (3565197947925388464056610980129) (1090491093557950485622685696000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (174478574969272077699629711360000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt79 : (3594689238664 : Int) * 174478574969272077699629711360000 ≤ (570431671639781918154160185511243 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 169059766976891274324449656045568 rfl
  have hInt80 : (570431671639781918154160185511243 : Int) * 1099511627776 < ((3594689238664 : Int)+1) * 174478574969272077699629711360000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 5418807992380803375180055314431 rfl
  have hBridge81 : (rdn ((q11EdgeS003G016082F02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G016082F02LogValue.lo) - (1 : Rat))) + (q11EdgeS003G016082Y * q11EdgeS003G016082F02AtanValue.lo))) = N3.frac (3594689238664) 1099511627776 := root129_rdn_cert (3594689238664 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (1090491093557950485622685696000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt83 : ((3594689238844 : Int)-1) * 1090491093557950485622685696000 < (3565197947925388464056610980129 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 199020437922547527967890735103 rfl
  have hInt84 : (3565197947925388464056610980129 : Int) * 1099511627776 ≤ (3594689238844 : Int) * 1090491093557950485622685696000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 891470655635402957654794960896 rfl
  have hBridge85 : (rup ((q11EdgeS003G016082F02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G016082F02LogValue.hi) - (1 : Rat))) + (q11EdgeS003G016082Y * q11EdgeS003G016082F02AtanValue.hi))) = N3.frac (3594689238844) 1099511627776 := root129_rup_cert (3594689238844 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS003G016082F02.g.lo = N3.frac (449336154833) (137438953472) := rfl
  have hInt87 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (3594689238664 : Int) * 137438953472 = (449336154833 : Int) * 1099511627776 := rfl
  have hBridge90 : (rdn ((q11EdgeS003G016082F02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G016082F02LogValue.lo) - (1 : Rat))) + (q11EdgeS003G016082Y * q11EdgeS003G016082F02AtanValue.lo))) = q11EdgeS003G016082F02.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS003G016082F02.g.hi = N3.frac (898672309711) (274877906944) := rfl
  have hInt92 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (3594689238844 : Int) * 274877906944 = (898672309711 : Int) * 1099511627776 := rfl
  have hBridge95 : (rup ((q11EdgeS003G016082F02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G016082F02LogValue.hi) - (1 : Rat))) + (q11EdgeS003G016082Y * q11EdgeS003G016082F02AtanValue.hi))) = q11EdgeS003G016082F02.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS003G016082F02.l.lo = N3.frac (3483640001239) (2199023255552) := rfl
  have hInt97 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (3483640001239 : Int) * 2199023255552 = (3483640001239 : Int) * 2199023255552 := rfl
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS003G016082F02LogValue.lo) = q11EdgeS003G016082F02.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS003G016082F02.l.hi = N3.frac (108863750041) (68719476736) := rfl
  have hInt102 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (108863750041 : Int) * 68719476736 = (108863750041 : Int) * 68719476736 := rfl
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS003G016082F02LogValue.hi) = q11EdgeS003G016082F02.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS003G016082F02.a.lo = N3.frac (831780261891) (549755813888) := rfl
  have hInt107 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (831780261891 : Int) * 549755813888 = (831780261891 : Int) * 549755813888 := rfl
  have hBridge110 : q11EdgeS003G016082F02AtanValue.lo = q11EdgeS003G016082F02.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS003G016082F02.a.hi = N3.frac (207945065473) (137438953472) := rfl
  have hInt112 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt113 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt114 : (207945065473 : Int) * 137438953472 = (207945065473 : Int) * 137438953472 := rfl
  have hBridge115 : q11EdgeS003G016082F02AtanValue.hi = q11EdgeS003G016082F02.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS003G016082F02_exact : edge (q11EdgeS003G016082X + frequencyEdge 2) q11EdgeS003G016082Y = q11EdgeS003G016082F02 := by
  rw [q11EdgeS003G016082F02U_exact]
  exact q11EdgeS003G016082F02AtU_exact

end Li2Lean.P0.Q11Data
end
