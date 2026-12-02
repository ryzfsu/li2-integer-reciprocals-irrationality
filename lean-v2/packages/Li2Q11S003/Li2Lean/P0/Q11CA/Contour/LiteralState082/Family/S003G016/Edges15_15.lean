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
def q11EdgeS003G016082E2U : Rat := ((29129616295547374889 : Rat) / 79343669753721805000)
def q11EdgeS003G016082E2LogArgument : Rat := ((1347817831111172105536538551779107762321 : Rat) / 6295417929987668396101649332458025000000)
def q11EdgeS003G016082E2AtanArgument : Rat := ((29129616295547374889 : Rat) / 22344647806250000000)
theorem q11EdgeS003G016082E2U_exact : q11EdgeS003G016082X - 2 = q11EdgeS003G016082E2U := by
  have hBridge1 : q11EdgeS003G016082X = N3.frac (187816955802990984889) (79343669753721805000) := rfl
  have hBridge2 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt3 : (79343669753721805000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (79343669753721805000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((187816955802990984889 : Int) * 1 - (2 : Int) * 79343669753721805000) * (79343669753721805000 : Int) = (29129616295547374889 : Int) * 79343669753721805000 * 1 := rfl
  have hBridge7 : (q11EdgeS003G016082X - (2 : Rat)) = N3.frac (29129616295547374889) (79343669753721805000) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS003G016082E2U = N3.frac (29129616295547374889) (79343669753721805000) := rfl
  have hInt9 : (79343669753721805000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (79343669753721805000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (29129616295547374889 : Int) * 79343669753721805000 = (29129616295547374889 : Int) * 79343669753721805000 := rfl
  have hBridge12 : (q11EdgeS003G016082X - (2 : Rat)) = q11EdgeS003G016082E2U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS003G016082E2LogArgument_exact : q11EdgeS003G016082E2U ^ 2 + q11EdgeS003G016082Y ^ 2 = q11EdgeS003G016082E2LogArgument := by
  have hBridge1 : q11EdgeS003G016082E2U = N3.frac (29129616295547374889) (79343669753721805000) := rfl
  have hInt2 : (79343669753721805000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (79343669753721805000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (6295417929987668396101649332458025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (29129616295547374889 : Int) * (29129616295547374889 : Int) * (6295417929987668396101649332458025000000 : Int) = (848534545525819167997476051779107762321 : Int) * 79343669753721805000 * 79343669753721805000 := rfl
  have hBridge6 : (q11EdgeS003G016082E2U * q11EdgeS003G016082E2U) = N3.frac (848534545525819167997476051779107762321) (6295417929987668396101649332458025000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G016082E2U ^ 2) = (q11EdgeS003G016082E2U * q11EdgeS003G016082E2U) := pow_two q11EdgeS003G016082E2U
  have hBridge8 : (q11EdgeS003G016082E2U ^ 2) = N3.frac (848534545525819167997476051779107762321) (6295417929987668396101649332458025000000) := hBridge7.trans hBridge6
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
  have hInt20 : ((848534545525819167997476051779107762321 : Int) * 251816717199506735844065973298321 + (19971331423414117501562500000000 : Int) * 6295417929987668396101649332458025000000) * (6295417929987668396101649332458025000000 : Int) = (1347817831111172105536538551779107762321 : Int) * 6295417929987668396101649332458025000000 * 251816717199506735844065973298321 := rfl
  have hBridge21 : ((q11EdgeS003G016082E2U ^ 2) + (q11EdgeS003G016082Y ^ 2)) = N3.frac (1347817831111172105536538551779107762321) (6295417929987668396101649332458025000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS003G016082E2LogArgument = N3.frac (1347817831111172105536538551779107762321) (6295417929987668396101649332458025000000) := rfl
  have hInt23 : (6295417929987668396101649332458025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (6295417929987668396101649332458025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1347817831111172105536538551779107762321 : Int) * 6295417929987668396101649332458025000000 = (1347817831111172105536538551779107762321 : Int) * 6295417929987668396101649332458025000000 := rfl
  have hBridge26 : ((q11EdgeS003G016082E2U ^ 2) + (q11EdgeS003G016082Y ^ 2)) = q11EdgeS003G016082E2LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS003G016082E2AtanArgument_exact : q11EdgeS003G016082E2U / q11EdgeS003G016082Y = q11EdgeS003G016082E2AtanArgument := by
  have hBridge1 : q11EdgeS003G016082E2U = N3.frac (29129616295547374889) (79343669753721805000) := rfl
  have hBridge2 : q11EdgeS003G016082Y = N3.frac (4468929561250000) (15868733950744361) := rfl
  have hInt3 : (79343669753721805000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (15868733950744361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (22344647806250000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4468929561250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (29129616295547374889 : Int) * 15868733950744361 * (22344647806250000000 : Int) = (29129616295547374889 : Int) * 79343669753721805000 * (4468929561250000 : Int) := rfl
  have hBridge8 : (q11EdgeS003G016082E2U / q11EdgeS003G016082Y) = N3.frac (29129616295547374889) (22344647806250000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS003G016082E2AtanArgument = N3.frac (29129616295547374889) (22344647806250000000) := rfl
  have hInt10 : (22344647806250000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (22344647806250000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (29129616295547374889 : Int) * 22344647806250000000 = (29129616295547374889 : Int) * 22344647806250000000 := rfl
  have hBridge13 : (q11EdgeS003G016082E2U / q11EdgeS003G016082Y) = q11EdgeS003G016082E2AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS003G016082E2LogK : Int := -2
def q11EdgeS003G016082E2LogDown : Rat := ((470799998955 : Rat) / 549755813888)
def q11EdgeS003G016082E2LogUp : Rat := ((941599997911 : Rat) / 1099511627776)
def q11EdgeS003G016082E2LogY : Rat := ((-78955814933 : Rat) / 1020555812843)
theorem q11EdgeS003G016082E2LogK_exact : logRed q11EdgeS003G016082E2LogArgument = q11EdgeS003G016082E2LogK := by
  have hBridge1 : q11EdgeS003G016082E2LogArgument = N3.frac (1347817831111172105536538551779107762321) (6295417929987668396101649332458025000000) := rfl
  have hInt2 : (6295417929987668396101649332458025000000 : Nat) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.natNe0 _ rfl
  have hInt3 : (1325862423017112078210473307981995412081 : Int) * 1347817831111172105536538551779107762321 + (-283860584827960397325135835309952256488 : Int) * 6295417929987668396101649332458025000000 = 1 := rfl
  have hBridge4 : q11EdgeS003G016082E2LogArgument.num = (1347817831111172105536538551779107762321 : Int) ∧ q11EdgeS003G016082E2LogArgument.den = (6295417929987668396101649332458025000000 : Nat) := N3.canonical hInt2 (1325862423017112078210473307981995412081) (-283860584827960397325135835309952256488) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 129 ≤ 1347817831111172105536538551779107762321 := Nat.le_of_ble_eq_true rfl
  have hInt6 : (1347817831111172105536538551779107762321 : Nat) < 2 ^ (129 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge7 : Nat.log2 1347817831111172105536538551779107762321 = 129 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 132 ≤ 6295417929987668396101649332458025000000 := Nat.le_of_ble_eq_true rfl
  have hInt9 : (6295417929987668396101649332458025000000 : Nat) < 2 ^ (132 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge10 : Nat.log2 6295417929987668396101649332458025000000 = 132 := N3.log2 hInt8 hInt9
  have hInt11 : (-3 : Int) < 0 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt12 : ((2 : Int) ^ 3) = 8 := rfl
  have hBridge13 : ((2 : Rat) ^ 3) = 8 := by exact_mod_cast hInt12
  have hBridge14 : ((1 : Rat) / 8) = N3.frac (1) (8) := by simp only [N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge15 : pow2z (-3 : Int) = ((1 : Rat) / 8) := by rw [root129_pow2z_neg _ hInt11]; change 1 / (2 : Rat) ^ 3 = ((1 : Rat) / 8); rw [hBridge13]
  have hBridge16 : pow2z (-3 : Int) = ((1 : Rat) / 8) := hBridge15
  have hBridge17 : pow2z (-3 : Int) = N3.frac (1) (8) := hBridge16.trans hBridge14
  have hInt18 : (6295417929987668396101649332458025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (786927241248458549512706166557253125000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1347817831111172105536538551779107762321 : Int) * 8 * (786927241248458549512706166557253125000 : Int) = (1347817831111172105536538551779107762321 : Int) * 6295417929987668396101649332458025000000 * (1 : Int) := rfl
  have hBridge23 : (q11EdgeS003G016082E2LogArgument / pow2z (-3 : Int)) = N3.frac (1347817831111172105536538551779107762321) (786927241248458549512706166557253125000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge17).trans (N3.div hInt18 hInt21 hInt19 hInt20 hInt22)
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
  have hInt40 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt41 : 0 < (786927241248458549512706166557253125000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 786927241248458549512706166557253124999 rfl
  have hInt42 : (4 : Int) * 786927241248458549512706166557253125000 < (1347817831111172105536538551779107762321 : Int) * 3 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 895744528339682118558790989108310786962 rfl
  have hBridge43 : ((4 : Rat) / (3 : Rat)) < (q11EdgeS003G016082E2LogArgument / pow2z (-3 : Int)) := by simpa only [hBridge31, hBridge23] using N3.lt hInt40 hInt41 hInt42
  have hInt44 : (129 : Int) - 132 = -3 := rfl
  have he : (Nat.log2 q11EdgeS003G016082E2LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS003G016082E2LogArgument.den : Int) = -3 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 1347817831111172105536538551779107762321 : Int) - (Nat.log2 6295417929987668396101649332458025000000 : Int)) = -3
    rw [hBridge7, hBridge10]
    exact hInt44
  exact root129_logRed_upper q11EdgeS003G016082E2LogArgument (-3) he hBridge43
theorem q11EdgeS003G016082E2LogDown_exact : rdn (q11EdgeS003G016082E2LogArgument / pow2z q11EdgeS003G016082E2LogK) = q11EdgeS003G016082E2LogDown := by
  have hInt1 : (-2 : Int) < 0 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1 rfl
  have hInt2 : ((2 : Int) ^ 2) = 4 := rfl
  have hBridge3 : ((2 : Rat) ^ 2) = 4 := by exact_mod_cast hInt2
  have hBridge4 : ((1 : Rat) / 4) = N3.frac (1) (4) := by simp only [N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge5 : pow2z (-2 : Int) = ((1 : Rat) / 4) := by rw [root129_pow2z_neg _ hInt1]; change 1 / (2 : Rat) ^ 2 = ((1 : Rat) / 4); rw [hBridge3]
  have hBridge6 : pow2z (-2 : Int) = ((1 : Rat) / 4) := hBridge5
  have hBridge7 : pow2z (-2 : Int) = N3.frac (1) (4) := hBridge6.trans hBridge4
  have hBridge8 : pow2z q11EdgeS003G016082E2LogK = pow2z (-2 : Int) := by simp only [q11EdgeS003G016082E2LogK]
  have hBridge9 : pow2z q11EdgeS003G016082E2LogK = N3.frac (1) (4) := hBridge8.trans hBridge7
  have hBridge10 : q11EdgeS003G016082E2LogArgument = N3.frac (1347817831111172105536538551779107762321) (6295417929987668396101649332458025000000) := rfl
  have hInt11 : (6295417929987668396101649332458025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1573854482496917099025412333114506250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1347817831111172105536538551779107762321 : Int) * 4 * (1573854482496917099025412333114506250000 : Int) = (1347817831111172105536538551779107762321 : Int) * 6295417929987668396101649332458025000000 * (1 : Int) := rfl
  have hBridge16 : (q11EdgeS003G016082E2LogArgument / pow2z q11EdgeS003G016082E2LogK) = N3.frac (1347817831111172105536538551779107762321) (1573854482496917099025412333114506250000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge9).trans (N3.div hInt11 hInt14 hInt12 hInt13 hInt15)
  have hInt17 : 0 < (1573854482496917099025412333114506250000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt18 : (941599997910 : Int) * 1573854482496917099025412333114506250000 ≤ (1347817831111172105536538551779107762321 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 821424553993249013717127747797692328096 rfl
  have hInt19 : (1347817831111172105536538551779107762321 : Int) * 1099511627776 < ((941599997910 : Int)+1) * 1573854482496917099025412333114506250000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 752429928503668085308284585316813921903 rfl
  have hBridge20 : (rdn (q11EdgeS003G016082E2LogArgument / pow2z q11EdgeS003G016082E2LogK)) = N3.frac (941599997910) 1099511627776 := root129_rdn_cert (941599997910 : Int) hInt17 hBridge16 hInt18 hInt19
  have hBridge21 : q11EdgeS003G016082E2LogDown = N3.frac (470799998955) (549755813888) := rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (941599997910 : Int) * 549755813888 = (470799998955 : Int) * 1099511627776 := rfl
  have hBridge25 : (rdn (q11EdgeS003G016082E2LogArgument / pow2z q11EdgeS003G016082E2LogK)) = q11EdgeS003G016082E2LogDown := by simpa only [hBridge20, hBridge21] using N3.eq hInt22 hInt23 hInt24
  exact hBridge25
theorem q11EdgeS003G016082E2LogUp_exact : rup (q11EdgeS003G016082E2LogArgument / pow2z q11EdgeS003G016082E2LogK) = q11EdgeS003G016082E2LogUp := by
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
  have hBridge15 : pow2z q11EdgeS003G016082E2LogK = pow2z (-2 : Int) := by simp only [q11EdgeS003G016082E2LogK]
  have hBridge16 : pow2z q11EdgeS003G016082E2LogK = N3.frac (1) (4) := hBridge15.trans hBridge14
  have hBridge17 : q11EdgeS003G016082E2LogArgument = N3.frac (1347817831111172105536538551779107762321) (6295417929987668396101649332458025000000) := rfl
  have hInt18 : (6295417929987668396101649332458025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1573854482496917099025412333114506250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1347817831111172105536538551779107762321 : Int) * 4 * (1573854482496917099025412333114506250000 : Int) = (1347817831111172105536538551779107762321 : Int) * 6295417929987668396101649332458025000000 * (1 : Int) := rfl
  have hBridge23 : (q11EdgeS003G016082E2LogArgument / pow2z q11EdgeS003G016082E2LogK) = N3.frac (1347817831111172105536538551779107762321) (1573854482496917099025412333114506250000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge17 hBridge16).trans (N3.div hInt18 hInt21 hInt19 hInt20 hInt22)
  have hInt24 : 0 < (1573854482496917099025412333114506250000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt25 : ((941599997911 : Int)-1) * 1573854482496917099025412333114506250000 < (1347817831111172105536538551779107762321 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 821424553993249013717127747797692328095 rfl
  have hInt26 : (1347817831111172105536538551779107762321 : Int) * 1099511627776 ≤ (941599997911 : Int) * 1573854482496917099025412333114506250000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 752429928503668085308284585316813921904 rfl
  have hBridge27 : (rup (q11EdgeS003G016082E2LogArgument / pow2z q11EdgeS003G016082E2LogK)) = N3.frac (941599997911) 1099511627776 := root129_rup_cert (941599997911 : Int) hInt24 hBridge23 hInt25 hInt26
  have hBridge28 : q11EdgeS003G016082E2LogUp = N3.frac (941599997911) (1099511627776) := rfl
  have hInt29 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (941599997911 : Int) * 1099511627776 = (941599997911 : Int) * 1099511627776 := rfl
  have hBridge32 : (rup (q11EdgeS003G016082E2LogArgument / pow2z q11EdgeS003G016082E2LogK)) = q11EdgeS003G016082E2LogUp := by simpa only [hBridge27, hBridge28] using N3.eq hInt29 hInt30 hInt31
  exact hBridge32
theorem q11EdgeS003G016082E2LogY_exact : logCoordinate q11EdgeS003G016082E2LogDown = q11EdgeS003G016082E2LogY := by
  have hBridge1 : q11EdgeS003G016082E2LogDown = N3.frac (470799998955) (549755813888) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((470799998955 : Int) * 1 - (1 : Int) * 549755813888) * (549755813888 : Int) = (-78955814933 : Int) * 549755813888 * 1 := rfl
  have hBridge7 : (q11EdgeS003G016082E2LogDown - (1 : Rat)) = N3.frac (-78955814933) (549755813888) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : ((470799998955 : Int) * 1 + (1 : Int) * 549755813888) * (549755813888 : Int) = (1020555812843 : Int) * 549755813888 * 1 := rfl
  have hBridge13 : (q11EdgeS003G016082E2LogDown + (1 : Rat)) = N3.frac (1020555812843) (549755813888) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1020555812843 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1020555812843 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (-78955814933 : Int) * 549755813888 * (1020555812843 : Int) = (-78955814933 : Int) * 549755813888 * (1020555812843 : Int) := rfl
  have hBridge19 : ((q11EdgeS003G016082E2LogDown - (1 : Rat)) / (q11EdgeS003G016082E2LogDown + (1 : Rat))) = N3.frac (-78955814933) (1020555812843) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS003G016082E2LogDown = ((q11EdgeS003G016082E2LogDown - (1 : Rat)) / (q11EdgeS003G016082E2LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS003G016082E2LogDown = N3.frac (-78955814933) (1020555812843) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS003G016082E2LogY = N3.frac (-78955814933) (1020555812843) := rfl
  have hInt23 : (1020555812843 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1020555812843 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (-78955814933 : Int) * 1020555812843 = (-78955814933 : Int) * 1020555812843 := rfl
  have hBridge26 : logCoordinate q11EdgeS003G016082E2LogDown = q11EdgeS003G016082E2LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS003G016082E2LogH0 : Rat := ((607913152916079000965221164644553657628663976465865883201759407411656612796494024036548137850120284405619892128540103833876 : Rat) / 606698338846522840267557010247335966398156926205606635214746857471926832851351184630379777213732954529081736166090214183255)
def q11EdgeS003G016082E2LogH1 : Rat := ((194868468638473670116542441586006864728750077026805663789169555862496563232966711764692798336509989 : Rat) / 582504499607235676478386874955127546382260090825716446926369918182452866185157209928640673122628495)
def q11EdgeS003G016082E2LogH2 : Rat := ((112335543160818022691946828759905275344316822119309612493715730957127098016 : Rat) / 559275459213861532198580915282691494922555997909642538757085651941373797255)
def q11EdgeS003G016082E2LogH3 : Rat := ((15413850555272439306481146195039267446679492612617 : Rat) / 107394548708131673000856588255855603903587612182899)
def q11EdgeS003G016082E2LogH4 : Rat := ((11512982024809608193319540 : Rat) / 103111882545636007930522251)
def q11EdgeS003G016082E2LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS003G016082E2LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS003G016082E2LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS003G016082E2LogP1 : Rat := ((6234020711734145794489 : Rat) / 1041534167127636443742649)
def q11EdgeS003G016082E2LogP2 : Rat := ((38863014234330305697014921370923885022771121 : Rat) / 1084793421294259323240975638948036403066541537201)
def q11EdgeS003G016082E2LogP3 : Rat := ((242272835657234051391452048997161274802082655560675823482950152169 : Rat) / 1129849412553255620603193768247861605904153531130590987388051822103785449)
def q11EdgeS003G016082E2LogP4 : Rat := ((1510333875377759956765433462950691987777713620494371428148130690178812334768693951596641 : Rat) / 1176776766883304396926034090818439487640929476415588781669434178146369426636681232179072066914401)
def q11EdgeS003G016082E2LogP5 : Rat := ((9415452660738653782145032675387754463858427889988101785447852043579911371851831579657087371171555917008711449 : Rat) / 1225653209790955232863751535853203972521529143849710374171205772670559258285557948748241974169157483897134820537555988249)
def q11EdgeS003G016082E2LogP6 : Rat := ((58696126897397139210242163662624171019573548675096857853771818924175454832881236776714497756057196219015334693899469654060255404561 : Rat) / 1276559695046936819554518910482846496204423885961695065584618575714277640015195036696033954735822190248800524421488571080364275173847575424131601)
theorem q11EdgeS003G016082E2LogH6_exact : hsum (q11EdgeS003G016082E2LogY ^ 2) 6 0 = q11EdgeS003G016082E2LogH6 := by
  have hBridge1 : q11EdgeS003G016082E2LogY = N3.frac (-78955814933) (1020555812843) := rfl
  have hInt2 : (1020555812843 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1020555812843 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1041534167127636443742649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-78955814933 : Int) * (-78955814933 : Int) * (1041534167127636443742649 : Int) = (6234020711734145794489 : Int) * 1020555812843 * 1020555812843 := rfl
  have hBridge6 : (q11EdgeS003G016082E2LogY * q11EdgeS003G016082E2LogY) = N3.frac (6234020711734145794489) (1041534167127636443742649) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G016082E2LogY ^ 2) = (q11EdgeS003G016082E2LogY * q11EdgeS003G016082E2LogY) := pow_two q11EdgeS003G016082E2LogY
  have hBridge8 : (q11EdgeS003G016082E2LogY ^ 2) = N3.frac (6234020711734145794489) (1041534167127636443742649) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G016082E2LogH6 = N3.frac (0) (1) := rfl
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge14 : (0 : Rat) = q11EdgeS003G016082E2LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS003G016082E2LogH5_exact : hsum (q11EdgeS003G016082E2LogY ^ 2) 5 1 = q11EdgeS003G016082E2LogH5 := by
  have hBridge1 : q11EdgeS003G016082E2LogY = N3.frac (-78955814933) (1020555812843) := rfl
  have hInt2 : (1020555812843 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1020555812843 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1041534167127636443742649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-78955814933 : Int) * (-78955814933 : Int) * (1041534167127636443742649 : Int) = (6234020711734145794489 : Int) * 1020555812843 * 1020555812843 := rfl
  have hBridge6 : (q11EdgeS003G016082E2LogY * q11EdgeS003G016082E2LogY) = N3.frac (6234020711734145794489) (1041534167127636443742649) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G016082E2LogY ^ 2) = (q11EdgeS003G016082E2LogY * q11EdgeS003G016082E2LogY) := pow_two q11EdgeS003G016082E2LogY
  have hBridge8 : (q11EdgeS003G016082E2LogY ^ 2) = N3.frac (6234020711734145794489) (1041534167127636443742649) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G016082E2LogH5 = N3.frac (1) (11) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G016082E2LogH6 = N3.frac (0) (1) := rfl
  have hInt19 : (1041534167127636443742649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (6234020711734145794489 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 1041534167127636443742649 * 1 := rfl
  have hBridge23 : ((q11EdgeS003G016082E2LogY ^ 2) * q11EdgeS003G016082E2LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS003G016082E2LogY ^ 2) * q11EdgeS003G016082E2LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS003G016082E2LogY ^ 2) * q11EdgeS003G016082E2LogH6)) = q11EdgeS003G016082E2LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G016082E2LogY ^ 2) 5 0 q11EdgeS003G016082E2LogH6 q11EdgeS003G016082E2LogH5 q11EdgeS003G016082E2LogH6_exact hBridge32
theorem q11EdgeS003G016082E2LogH4_exact : hsum (q11EdgeS003G016082E2LogY ^ 2) 4 2 = q11EdgeS003G016082E2LogH4 := by
  have hBridge1 : q11EdgeS003G016082E2LogY = N3.frac (-78955814933) (1020555812843) := rfl
  have hInt2 : (1020555812843 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1020555812843 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1041534167127636443742649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-78955814933 : Int) * (-78955814933 : Int) * (1041534167127636443742649 : Int) = (6234020711734145794489 : Int) * 1020555812843 * 1020555812843 := rfl
  have hBridge6 : (q11EdgeS003G016082E2LogY * q11EdgeS003G016082E2LogY) = N3.frac (6234020711734145794489) (1041534167127636443742649) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G016082E2LogY ^ 2) = (q11EdgeS003G016082E2LogY * q11EdgeS003G016082E2LogY) := pow_two q11EdgeS003G016082E2LogY
  have hBridge8 : (q11EdgeS003G016082E2LogY ^ 2) = N3.frac (6234020711734145794489) (1041534167127636443742649) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G016082E2LogH4 = N3.frac (11512982024809608193319540) (103111882545636007930522251) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G016082E2LogH5 = N3.frac (1) (11) := rfl
  have hInt19 : (1041534167127636443742649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (11456875838404000881169139 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (6234020711734145794489 : Int) * (1 : Int) * (11456875838404000881169139 : Int) = (6234020711734145794489 : Int) * 1041534167127636443742649 * 11 := rfl
  have hBridge23 : ((q11EdgeS003G016082E2LogY ^ 2) * q11EdgeS003G016082E2LogH5) = N3.frac (6234020711734145794489) (11456875838404000881169139) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (11456875838404000881169139 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (103111882545636007930522251 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 11456875838404000881169139 + (6234020711734145794489 : Int) * 9) * (103111882545636007930522251 : Int) = (11512982024809608193319540 : Int) * 9 * 11456875838404000881169139 := rfl
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS003G016082E2LogY ^ 2) * q11EdgeS003G016082E2LogH5)) = N3.frac (11512982024809608193319540) (103111882545636007930522251) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (103111882545636007930522251 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (103111882545636007930522251 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11512982024809608193319540 : Int) * 103111882545636007930522251 = (11512982024809608193319540 : Int) * 103111882545636007930522251 := rfl
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS003G016082E2LogY ^ 2) * q11EdgeS003G016082E2LogH5)) = q11EdgeS003G016082E2LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G016082E2LogY ^ 2) 4 1 q11EdgeS003G016082E2LogH5 q11EdgeS003G016082E2LogH4 q11EdgeS003G016082E2LogH5_exact hBridge32
theorem q11EdgeS003G016082E2LogH3_exact : hsum (q11EdgeS003G016082E2LogY ^ 2) 3 3 = q11EdgeS003G016082E2LogH3 := by
  have hBridge1 : q11EdgeS003G016082E2LogY = N3.frac (-78955814933) (1020555812843) := rfl
  have hInt2 : (1020555812843 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1020555812843 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1041534167127636443742649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-78955814933 : Int) * (-78955814933 : Int) * (1041534167127636443742649 : Int) = (6234020711734145794489 : Int) * 1020555812843 * 1020555812843 := rfl
  have hBridge6 : (q11EdgeS003G016082E2LogY * q11EdgeS003G016082E2LogY) = N3.frac (6234020711734145794489) (1041534167127636443742649) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G016082E2LogY ^ 2) = (q11EdgeS003G016082E2LogY * q11EdgeS003G016082E2LogY) := pow_two q11EdgeS003G016082E2LogY
  have hBridge8 : (q11EdgeS003G016082E2LogY ^ 2) = N3.frac (6234020711734145794489) (1041534167127636443742649) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G016082E2LogH3 = N3.frac (15413850555272439306481146195039267446679492612617) (107394548708131673000856588255855603903587612182899) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G016082E2LogH4 = N3.frac (11512982024809608193319540) (103111882545636007930522251) := rfl
  have hInt19 : (1041534167127636443742649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (103111882545636007930522251 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (107394548708131673000856588255855603903587612182899 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (6234020711734145794489 : Int) * (11512982024809608193319540 : Int) * (107394548708131673000856588255855603903587612182899 : Int) = (71772168396486020644490729917038317595548015060 : Int) * 1041534167127636443742649 * 103111882545636007930522251 := rfl
  have hBridge23 : ((q11EdgeS003G016082E2LogY ^ 2) * q11EdgeS003G016082E2LogH4) = N3.frac (71772168396486020644490729917038317595548015060) (107394548708131673000856588255855603903587612182899) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (107394548708131673000856588255855603903587612182899 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (107394548708131673000856588255855603903587612182899 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 107394548708131673000856588255855603903587612182899 + (71772168396486020644490729917038317595548015060 : Int) * 7) * (107394548708131673000856588255855603903587612182899 : Int) = (15413850555272439306481146195039267446679492612617 : Int) * 7 * 107394548708131673000856588255855603903587612182899 := rfl
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS003G016082E2LogY ^ 2) * q11EdgeS003G016082E2LogH4)) = N3.frac (15413850555272439306481146195039267446679492612617) (107394548708131673000856588255855603903587612182899) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (107394548708131673000856588255855603903587612182899 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (107394548708131673000856588255855603903587612182899 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (15413850555272439306481146195039267446679492612617 : Int) * 107394548708131673000856588255855603903587612182899 = (15413850555272439306481146195039267446679492612617 : Int) * 107394548708131673000856588255855603903587612182899 := rfl
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS003G016082E2LogY ^ 2) * q11EdgeS003G016082E2LogH4)) = q11EdgeS003G016082E2LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G016082E2LogY ^ 2) 3 2 q11EdgeS003G016082E2LogH4 q11EdgeS003G016082E2LogH3 q11EdgeS003G016082E2LogH4_exact hBridge32
theorem q11EdgeS003G016082E2LogH2_exact : hsum (q11EdgeS003G016082E2LogY ^ 2) 2 4 = q11EdgeS003G016082E2LogH2 := by
  have hBridge1 : q11EdgeS003G016082E2LogY = N3.frac (-78955814933) (1020555812843) := rfl
  have hInt2 : (1020555812843 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1020555812843 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1041534167127636443742649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-78955814933 : Int) * (-78955814933 : Int) * (1041534167127636443742649 : Int) = (6234020711734145794489 : Int) * 1020555812843 * 1020555812843 := rfl
  have hBridge6 : (q11EdgeS003G016082E2LogY * q11EdgeS003G016082E2LogY) = N3.frac (6234020711734145794489) (1041534167127636443742649) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G016082E2LogY ^ 2) = (q11EdgeS003G016082E2LogY * q11EdgeS003G016082E2LogY) := pow_two q11EdgeS003G016082E2LogY
  have hBridge8 : (q11EdgeS003G016082E2LogY ^ 2) = N3.frac (6234020711734145794489) (1041534167127636443742649) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G016082E2LogH2 = N3.frac (112335543160818022691946828759905275344316822119309612493715730957127098016) (559275459213861532198580915282691494922555997909642538757085651941373797255) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G016082E2LogH3 = N3.frac (15413850555272439306481146195039267446679492612617) (107394548708131673000856588255855603903587612182899) := rfl
  have hInt19 : (1041534167127636443742649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (107394548708131673000856588255855603903587612182899 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (111855091842772306439716183056538298984511199581928507751417130388274759451 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (6234020711734145794489 : Int) * (15413850555272439306481146195039267446679492612617 : Int) * (111855091842772306439716183056538298984511199581928507751417130388274759451 : Int) = (96090263609143250446129140673395271961124507476220948459720113770467713 : Int) * 1041534167127636443742649 * 107394548708131673000856588255855603903587612182899 := rfl
  have hBridge23 : ((q11EdgeS003G016082E2LogY ^ 2) * q11EdgeS003G016082E2LogH3) = N3.frac (96090263609143250446129140673395271961124507476220948459720113770467713) (111855091842772306439716183056538298984511199581928507751417130388274759451) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (111855091842772306439716183056538298984511199581928507751417130388274759451 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (559275459213861532198580915282691494922555997909642538757085651941373797255 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 111855091842772306439716183056538298984511199581928507751417130388274759451 + (96090263609143250446129140673395271961124507476220948459720113770467713 : Int) * 5) * (559275459213861532198580915282691494922555997909642538757085651941373797255 : Int) = (112335543160818022691946828759905275344316822119309612493715730957127098016 : Int) * 5 * 111855091842772306439716183056538298984511199581928507751417130388274759451 := rfl
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS003G016082E2LogY ^ 2) * q11EdgeS003G016082E2LogH3)) = N3.frac (112335543160818022691946828759905275344316822119309612493715730957127098016) (559275459213861532198580915282691494922555997909642538757085651941373797255) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (559275459213861532198580915282691494922555997909642538757085651941373797255 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (559275459213861532198580915282691494922555997909642538757085651941373797255 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (112335543160818022691946828759905275344316822119309612493715730957127098016 : Int) * 559275459213861532198580915282691494922555997909642538757085651941373797255 = (112335543160818022691946828759905275344316822119309612493715730957127098016 : Int) * 559275459213861532198580915282691494922555997909642538757085651941373797255 := rfl
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS003G016082E2LogY ^ 2) * q11EdgeS003G016082E2LogH3)) = q11EdgeS003G016082E2LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G016082E2LogY ^ 2) 2 3 q11EdgeS003G016082E2LogH3 q11EdgeS003G016082E2LogH2 q11EdgeS003G016082E2LogH3_exact hBridge32
theorem q11EdgeS003G016082E2LogH1_exact : hsum (q11EdgeS003G016082E2LogY ^ 2) 1 5 = q11EdgeS003G016082E2LogH1 := by
  have hBridge1 : q11EdgeS003G016082E2LogY = N3.frac (-78955814933) (1020555812843) := rfl
  have hInt2 : (1020555812843 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1020555812843 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1041534167127636443742649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-78955814933 : Int) * (-78955814933 : Int) * (1041534167127636443742649 : Int) = (6234020711734145794489 : Int) * 1020555812843 * 1020555812843 := rfl
  have hBridge6 : (q11EdgeS003G016082E2LogY * q11EdgeS003G016082E2LogY) = N3.frac (6234020711734145794489) (1041534167127636443742649) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G016082E2LogY ^ 2) = (q11EdgeS003G016082E2LogY * q11EdgeS003G016082E2LogY) := pow_two q11EdgeS003G016082E2LogY
  have hBridge8 : (q11EdgeS003G016082E2LogY ^ 2) = N3.frac (6234020711734145794489) (1041534167127636443742649) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G016082E2LogH1 = N3.frac (194868468638473670116542441586006864728750077026805663789169555862496563232966711764692798336509989) (582504499607235676478386874955127546382260090825716446926369918182452866185157209928640673122628495) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G016082E2LogH2 = N3.frac (112335543160818022691946828759905275344316822119309612493715730957127098016) (559275459213861532198580915282691494922555997909642538757085651941373797255) := rfl
  have hInt19 : (1041534167127636443742649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (559275459213861532198580915282691494922555997909642538757085651941373797255 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (582504499607235676478386874955127546382260090825716446926369918182452866185157209928640673122628495 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (6234020711734145794489 : Int) * (112335543160818022691946828759905275344316822119309612493715730957127098016 : Int) * (582504499607235676478386874955127546382260090825716446926369918182452866185157209928640673122628495 : Int) = (700302102728444623746816600964349267996713418233514813712916468345607837914308455145907295633824 : Int) * 1041534167127636443742649 * 559275459213861532198580915282691494922555997909642538757085651941373797255 := rfl
  have hBridge23 : ((q11EdgeS003G016082E2LogY ^ 2) * q11EdgeS003G016082E2LogH2) = N3.frac (700302102728444623746816600964349267996713418233514813712916468345607837914308455145907295633824) (582504499607235676478386874955127546382260090825716446926369918182452866185157209928640673122628495) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (582504499607235676478386874955127546382260090825716446926369918182452866185157209928640673122628495 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (582504499607235676478386874955127546382260090825716446926369918182452866185157209928640673122628495 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 582504499607235676478386874955127546382260090825716446926369918182452866185157209928640673122628495 + (700302102728444623746816600964349267996713418233514813712916468345607837914308455145907295633824 : Int) * 3) * (582504499607235676478386874955127546382260090825716446926369918182452866185157209928640673122628495 : Int) = (194868468638473670116542441586006864728750077026805663789169555862496563232966711764692798336509989 : Int) * 3 * 582504499607235676478386874955127546382260090825716446926369918182452866185157209928640673122628495 := rfl
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS003G016082E2LogY ^ 2) * q11EdgeS003G016082E2LogH2)) = N3.frac (194868468638473670116542441586006864728750077026805663789169555862496563232966711764692798336509989) (582504499607235676478386874955127546382260090825716446926369918182452866185157209928640673122628495) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (582504499607235676478386874955127546382260090825716446926369918182452866185157209928640673122628495 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (582504499607235676478386874955127546382260090825716446926369918182452866185157209928640673122628495 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (194868468638473670116542441586006864728750077026805663789169555862496563232966711764692798336509989 : Int) * 582504499607235676478386874955127546382260090825716446926369918182452866185157209928640673122628495 = (194868468638473670116542441586006864728750077026805663789169555862496563232966711764692798336509989 : Int) * 582504499607235676478386874955127546382260090825716446926369918182452866185157209928640673122628495 := rfl
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS003G016082E2LogY ^ 2) * q11EdgeS003G016082E2LogH2)) = q11EdgeS003G016082E2LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G016082E2LogY ^ 2) 1 4 q11EdgeS003G016082E2LogH2 q11EdgeS003G016082E2LogH1 q11EdgeS003G016082E2LogH2_exact hBridge32
theorem q11EdgeS003G016082E2LogH0_exact : hsum (q11EdgeS003G016082E2LogY ^ 2) 0 6 = q11EdgeS003G016082E2LogH0 := by
  have hBridge1 : q11EdgeS003G016082E2LogY = N3.frac (-78955814933) (1020555812843) := rfl
  have hInt2 : (1020555812843 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1020555812843 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1041534167127636443742649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-78955814933 : Int) * (-78955814933 : Int) * (1041534167127636443742649 : Int) = (6234020711734145794489 : Int) * 1020555812843 * 1020555812843 := rfl
  have hBridge6 : (q11EdgeS003G016082E2LogY * q11EdgeS003G016082E2LogY) = N3.frac (6234020711734145794489) (1041534167127636443742649) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G016082E2LogY ^ 2) = (q11EdgeS003G016082E2LogY * q11EdgeS003G016082E2LogY) := pow_two q11EdgeS003G016082E2LogY
  have hBridge8 : (q11EdgeS003G016082E2LogY ^ 2) = N3.frac (6234020711734145794489) (1041534167127636443742649) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G016082E2LogH0 = N3.frac (607913152916079000965221164644553657628663976465865883201759407411656612796494024036548137850120284405619892128540103833876) (606698338846522840267557010247335966398156926205606635214746857471926832851351184630379777213732954529081736166090214183255) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G016082E2LogH1 = N3.frac (194868468638473670116542441586006864728750077026805663789169555862496563232966711764692798336509989) (582504499607235676478386874955127546382260090825716446926369918182452866185157209928640673122628495) := rfl
  have hInt19 : (1041534167127636443742649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (582504499607235676478386874955127546382260090825716446926369918182452866185157209928640673122628495 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (606698338846522840267557010247335966398156926205606635214746857471926832851351184630379777213732954529081736166090214183255 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (6234020711734145794489 : Int) * (194868468638473670116542441586006864728750077026805663789169555862496563232966711764692798336509989 : Int) * (606698338846522840267557010247335966398156926205606635214746857471926832851351184630379777213732954529081736166090214183255 : Int) = (1214814069556160697664154397217691230507050260259247987012549939729779945142839406168360636387329876538155962449889650621 : Int) * 1041534167127636443742649 * 582504499607235676478386874955127546382260090825716446926369918182452866185157209928640673122628495 := rfl
  have hBridge23 : ((q11EdgeS003G016082E2LogY ^ 2) * q11EdgeS003G016082E2LogH1) = N3.frac (1214814069556160697664154397217691230507050260259247987012549939729779945142839406168360636387329876538155962449889650621) (606698338846522840267557010247335966398156926205606635214746857471926832851351184630379777213732954529081736166090214183255) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (606698338846522840267557010247335966398156926205606635214746857471926832851351184630379777213732954529081736166090214183255 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (606698338846522840267557010247335966398156926205606635214746857471926832851351184630379777213732954529081736166090214183255 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 606698338846522840267557010247335966398156926205606635214746857471926832851351184630379777213732954529081736166090214183255 + (1214814069556160697664154397217691230507050260259247987012549939729779945142839406168360636387329876538155962449889650621 : Int) * 1) * (606698338846522840267557010247335966398156926205606635214746857471926832851351184630379777213732954529081736166090214183255 : Int) = (607913152916079000965221164644553657628663976465865883201759407411656612796494024036548137850120284405619892128540103833876 : Int) * 1 * 606698338846522840267557010247335966398156926205606635214746857471926832851351184630379777213732954529081736166090214183255 := rfl
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS003G016082E2LogY ^ 2) * q11EdgeS003G016082E2LogH1)) = N3.frac (607913152916079000965221164644553657628663976465865883201759407411656612796494024036548137850120284405619892128540103833876) (606698338846522840267557010247335966398156926205606635214746857471926832851351184630379777213732954529081736166090214183255) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (606698338846522840267557010247335966398156926205606635214746857471926832851351184630379777213732954529081736166090214183255 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (606698338846522840267557010247335966398156926205606635214746857471926832851351184630379777213732954529081736166090214183255 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (607913152916079000965221164644553657628663976465865883201759407411656612796494024036548137850120284405619892128540103833876 : Int) * 606698338846522840267557010247335966398156926205606635214746857471926832851351184630379777213732954529081736166090214183255 = (607913152916079000965221164644553657628663976465865883201759407411656612796494024036548137850120284405619892128540103833876 : Int) * 606698338846522840267557010247335966398156926205606635214746857471926832851351184630379777213732954529081736166090214183255 := rfl
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS003G016082E2LogY ^ 2) * q11EdgeS003G016082E2LogH1)) = q11EdgeS003G016082E2LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G016082E2LogY ^ 2) 0 5 q11EdgeS003G016082E2LogH1 q11EdgeS003G016082E2LogH0 q11EdgeS003G016082E2LogH1_exact hBridge32
theorem q11EdgeS003G016082E2LogP0_exact : (q11EdgeS003G016082E2LogY ^ 2) ^ (0 : Nat) = q11EdgeS003G016082E2LogP0 := by
  have hBridge1 : q11EdgeS003G016082E2LogP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS003G016082E2LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS003G016082E2LogP1_exact : (q11EdgeS003G016082E2LogY ^ 2) ^ (1 : Nat) = q11EdgeS003G016082E2LogP1 := by
  have hBridge1 : q11EdgeS003G016082E2LogP1 = N3.frac (6234020711734145794489) (1041534167127636443742649) := rfl
  have hBridge2 : q11EdgeS003G016082E2LogP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS003G016082E2LogY = N3.frac (-78955814933) (1020555812843) := rfl
  have hInt4 : (1020555812843 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1020555812843 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (1041534167127636443742649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-78955814933 : Int) * (-78955814933 : Int) * (1041534167127636443742649 : Int) = (6234020711734145794489 : Int) * 1020555812843 * 1020555812843 := rfl
  have hBridge8 : (q11EdgeS003G016082E2LogY * q11EdgeS003G016082E2LogY) = N3.frac (6234020711734145794489) (1041534167127636443742649) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G016082E2LogY ^ 2) = (q11EdgeS003G016082E2LogY * q11EdgeS003G016082E2LogY) := pow_two q11EdgeS003G016082E2LogY
  have hBridge10 : (q11EdgeS003G016082E2LogY ^ 2) = N3.frac (6234020711734145794489) (1041534167127636443742649) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1041534167127636443742649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1041534167127636443742649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) * (6234020711734145794489 : Int) * (1041534167127636443742649 : Int) = (6234020711734145794489 : Int) * 1 * 1041534167127636443742649 := rfl
  have hBridge15 : (q11EdgeS003G016082E2LogP0 * (q11EdgeS003G016082E2LogY ^ 2)) = N3.frac (6234020711734145794489) (1041534167127636443742649) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1041534167127636443742649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1041534167127636443742649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (6234020711734145794489 : Int) * 1041534167127636443742649 = (6234020711734145794489 : Int) * 1041534167127636443742649 := rfl
  have hBridge19 : (q11EdgeS003G016082E2LogP0 * (q11EdgeS003G016082E2LogY ^ 2)) = q11EdgeS003G016082E2LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G016082E2LogY ^ 2) 0 q11EdgeS003G016082E2LogP0 q11EdgeS003G016082E2LogP1 q11EdgeS003G016082E2LogP0_exact hBridge19
theorem q11EdgeS003G016082E2LogP2_exact : (q11EdgeS003G016082E2LogY ^ 2) ^ (2 : Nat) = q11EdgeS003G016082E2LogP2 := by
  have hBridge1 : q11EdgeS003G016082E2LogP2 = N3.frac (38863014234330305697014921370923885022771121) (1084793421294259323240975638948036403066541537201) := rfl
  have hBridge2 : q11EdgeS003G016082E2LogP1 = N3.frac (6234020711734145794489) (1041534167127636443742649) := rfl
  have hBridge3 : q11EdgeS003G016082E2LogY = N3.frac (-78955814933) (1020555812843) := rfl
  have hInt4 : (1020555812843 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1020555812843 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (1041534167127636443742649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-78955814933 : Int) * (-78955814933 : Int) * (1041534167127636443742649 : Int) = (6234020711734145794489 : Int) * 1020555812843 * 1020555812843 := rfl
  have hBridge8 : (q11EdgeS003G016082E2LogY * q11EdgeS003G016082E2LogY) = N3.frac (6234020711734145794489) (1041534167127636443742649) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G016082E2LogY ^ 2) = (q11EdgeS003G016082E2LogY * q11EdgeS003G016082E2LogY) := pow_two q11EdgeS003G016082E2LogY
  have hBridge10 : (q11EdgeS003G016082E2LogY ^ 2) = N3.frac (6234020711734145794489) (1041534167127636443742649) := hBridge9.trans hBridge8
  have hInt11 : (1041534167127636443742649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1041534167127636443742649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1084793421294259323240975638948036403066541537201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (6234020711734145794489 : Int) * (6234020711734145794489 : Int) * (1084793421294259323240975638948036403066541537201 : Int) = (38863014234330305697014921370923885022771121 : Int) * 1041534167127636443742649 * 1041534167127636443742649 := rfl
  have hBridge15 : (q11EdgeS003G016082E2LogP1 * (q11EdgeS003G016082E2LogY ^ 2)) = N3.frac (38863014234330305697014921370923885022771121) (1084793421294259323240975638948036403066541537201) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1084793421294259323240975638948036403066541537201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1084793421294259323240975638948036403066541537201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (38863014234330305697014921370923885022771121 : Int) * 1084793421294259323240975638948036403066541537201 = (38863014234330305697014921370923885022771121 : Int) * 1084793421294259323240975638948036403066541537201 := rfl
  have hBridge19 : (q11EdgeS003G016082E2LogP1 * (q11EdgeS003G016082E2LogY ^ 2)) = q11EdgeS003G016082E2LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G016082E2LogY ^ 2) 1 q11EdgeS003G016082E2LogP1 q11EdgeS003G016082E2LogP2 q11EdgeS003G016082E2LogP1_exact hBridge19
theorem q11EdgeS003G016082E2LogP3_exact : (q11EdgeS003G016082E2LogY ^ 2) ^ (3 : Nat) = q11EdgeS003G016082E2LogP3 := by
  have hBridge1 : q11EdgeS003G016082E2LogP3 = N3.frac (242272835657234051391452048997161274802082655560675823482950152169) (1129849412553255620603193768247861605904153531130590987388051822103785449) := rfl
  have hBridge2 : q11EdgeS003G016082E2LogP2 = N3.frac (38863014234330305697014921370923885022771121) (1084793421294259323240975638948036403066541537201) := rfl
  have hBridge3 : q11EdgeS003G016082E2LogY = N3.frac (-78955814933) (1020555812843) := rfl
  have hInt4 : (1020555812843 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1020555812843 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (1041534167127636443742649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-78955814933 : Int) * (-78955814933 : Int) * (1041534167127636443742649 : Int) = (6234020711734145794489 : Int) * 1020555812843 * 1020555812843 := rfl
  have hBridge8 : (q11EdgeS003G016082E2LogY * q11EdgeS003G016082E2LogY) = N3.frac (6234020711734145794489) (1041534167127636443742649) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G016082E2LogY ^ 2) = (q11EdgeS003G016082E2LogY * q11EdgeS003G016082E2LogY) := pow_two q11EdgeS003G016082E2LogY
  have hBridge10 : (q11EdgeS003G016082E2LogY ^ 2) = N3.frac (6234020711734145794489) (1041534167127636443742649) := hBridge9.trans hBridge8
  have hInt11 : (1084793421294259323240975638948036403066541537201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1041534167127636443742649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1129849412553255620603193768247861605904153531130590987388051822103785449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (38863014234330305697014921370923885022771121 : Int) * (6234020711734145794489 : Int) * (1129849412553255620603193768247861605904153531130590987388051822103785449 : Int) = (242272835657234051391452048997161274802082655560675823482950152169 : Int) * 1084793421294259323240975638948036403066541537201 * 1041534167127636443742649 := rfl
  have hBridge15 : (q11EdgeS003G016082E2LogP2 * (q11EdgeS003G016082E2LogY ^ 2)) = N3.frac (242272835657234051391452048997161274802082655560675823482950152169) (1129849412553255620603193768247861605904153531130590987388051822103785449) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1129849412553255620603193768247861605904153531130590987388051822103785449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1129849412553255620603193768247861605904153531130590987388051822103785449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (242272835657234051391452048997161274802082655560675823482950152169 : Int) * 1129849412553255620603193768247861605904153531130590987388051822103785449 = (242272835657234051391452048997161274802082655560675823482950152169 : Int) * 1129849412553255620603193768247861605904153531130590987388051822103785449 := rfl
  have hBridge19 : (q11EdgeS003G016082E2LogP2 * (q11EdgeS003G016082E2LogY ^ 2)) = q11EdgeS003G016082E2LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G016082E2LogY ^ 2) 2 q11EdgeS003G016082E2LogP2 q11EdgeS003G016082E2LogP3 q11EdgeS003G016082E2LogP2_exact hBridge19
theorem q11EdgeS003G016082E2LogP4_exact : (q11EdgeS003G016082E2LogY ^ 2) ^ (4 : Nat) = q11EdgeS003G016082E2LogP4 := by
  have hBridge1 : q11EdgeS003G016082E2LogP4 = N3.frac (1510333875377759956765433462950691987777713620494371428148130690178812334768693951596641) (1176776766883304396926034090818439487640929476415588781669434178146369426636681232179072066914401) := rfl
  have hBridge2 : q11EdgeS003G016082E2LogP3 = N3.frac (242272835657234051391452048997161274802082655560675823482950152169) (1129849412553255620603193768247861605904153531130590987388051822103785449) := rfl
  have hBridge3 : q11EdgeS003G016082E2LogY = N3.frac (-78955814933) (1020555812843) := rfl
  have hInt4 : (1020555812843 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1020555812843 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (1041534167127636443742649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-78955814933 : Int) * (-78955814933 : Int) * (1041534167127636443742649 : Int) = (6234020711734145794489 : Int) * 1020555812843 * 1020555812843 := rfl
  have hBridge8 : (q11EdgeS003G016082E2LogY * q11EdgeS003G016082E2LogY) = N3.frac (6234020711734145794489) (1041534167127636443742649) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G016082E2LogY ^ 2) = (q11EdgeS003G016082E2LogY * q11EdgeS003G016082E2LogY) := pow_two q11EdgeS003G016082E2LogY
  have hBridge10 : (q11EdgeS003G016082E2LogY ^ 2) = N3.frac (6234020711734145794489) (1041534167127636443742649) := hBridge9.trans hBridge8
  have hInt11 : (1129849412553255620603193768247861605904153531130590987388051822103785449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1041534167127636443742649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1176776766883304396926034090818439487640929476415588781669434178146369426636681232179072066914401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (242272835657234051391452048997161274802082655560675823482950152169 : Int) * (6234020711734145794489 : Int) * (1176776766883304396926034090818439487640929476415588781669434178146369426636681232179072066914401 : Int) = (1510333875377759956765433462950691987777713620494371428148130690178812334768693951596641 : Int) * 1129849412553255620603193768247861605904153531130590987388051822103785449 * 1041534167127636443742649 := rfl
  have hBridge15 : (q11EdgeS003G016082E2LogP3 * (q11EdgeS003G016082E2LogY ^ 2)) = N3.frac (1510333875377759956765433462950691987777713620494371428148130690178812334768693951596641) (1176776766883304396926034090818439487640929476415588781669434178146369426636681232179072066914401) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1176776766883304396926034090818439487640929476415588781669434178146369426636681232179072066914401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1176776766883304396926034090818439487640929476415588781669434178146369426636681232179072066914401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1510333875377759956765433462950691987777713620494371428148130690178812334768693951596641 : Int) * 1176776766883304396926034090818439487640929476415588781669434178146369426636681232179072066914401 = (1510333875377759956765433462950691987777713620494371428148130690178812334768693951596641 : Int) * 1176776766883304396926034090818439487640929476415588781669434178146369426636681232179072066914401 := rfl
  have hBridge19 : (q11EdgeS003G016082E2LogP3 * (q11EdgeS003G016082E2LogY ^ 2)) = q11EdgeS003G016082E2LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G016082E2LogY ^ 2) 3 q11EdgeS003G016082E2LogP3 q11EdgeS003G016082E2LogP4 q11EdgeS003G016082E2LogP3_exact hBridge19
theorem q11EdgeS003G016082E2LogP5_exact : (q11EdgeS003G016082E2LogY ^ 2) ^ (5 : Nat) = q11EdgeS003G016082E2LogP5 := by
  have hBridge1 : q11EdgeS003G016082E2LogP5 = N3.frac (9415452660738653782145032675387754463858427889988101785447852043579911371851831579657087371171555917008711449) (1225653209790955232863751535853203972521529143849710374171205772670559258285557948748241974169157483897134820537555988249) := rfl
  have hBridge2 : q11EdgeS003G016082E2LogP4 = N3.frac (1510333875377759956765433462950691987777713620494371428148130690178812334768693951596641) (1176776766883304396926034090818439487640929476415588781669434178146369426636681232179072066914401) := rfl
  have hBridge3 : q11EdgeS003G016082E2LogY = N3.frac (-78955814933) (1020555812843) := rfl
  have hInt4 : (1020555812843 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1020555812843 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (1041534167127636443742649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-78955814933 : Int) * (-78955814933 : Int) * (1041534167127636443742649 : Int) = (6234020711734145794489 : Int) * 1020555812843 * 1020555812843 := rfl
  have hBridge8 : (q11EdgeS003G016082E2LogY * q11EdgeS003G016082E2LogY) = N3.frac (6234020711734145794489) (1041534167127636443742649) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G016082E2LogY ^ 2) = (q11EdgeS003G016082E2LogY * q11EdgeS003G016082E2LogY) := pow_two q11EdgeS003G016082E2LogY
  have hBridge10 : (q11EdgeS003G016082E2LogY ^ 2) = N3.frac (6234020711734145794489) (1041534167127636443742649) := hBridge9.trans hBridge8
  have hInt11 : (1176776766883304396926034090818439487640929476415588781669434178146369426636681232179072066914401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1041534167127636443742649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1225653209790955232863751535853203972521529143849710374171205772670559258285557948748241974169157483897134820537555988249 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1510333875377759956765433462950691987777713620494371428148130690178812334768693951596641 : Int) * (6234020711734145794489 : Int) * (1225653209790955232863751535853203972521529143849710374171205772670559258285557948748241974169157483897134820537555988249 : Int) = (9415452660738653782145032675387754463858427889988101785447852043579911371851831579657087371171555917008711449 : Int) * 1176776766883304396926034090818439487640929476415588781669434178146369426636681232179072066914401 * 1041534167127636443742649 := rfl
  have hBridge15 : (q11EdgeS003G016082E2LogP4 * (q11EdgeS003G016082E2LogY ^ 2)) = N3.frac (9415452660738653782145032675387754463858427889988101785447852043579911371851831579657087371171555917008711449) (1225653209790955232863751535853203972521529143849710374171205772670559258285557948748241974169157483897134820537555988249) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1225653209790955232863751535853203972521529143849710374171205772670559258285557948748241974169157483897134820537555988249 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1225653209790955232863751535853203972521529143849710374171205772670559258285557948748241974169157483897134820537555988249 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (9415452660738653782145032675387754463858427889988101785447852043579911371851831579657087371171555917008711449 : Int) * 1225653209790955232863751535853203972521529143849710374171205772670559258285557948748241974169157483897134820537555988249 = (9415452660738653782145032675387754463858427889988101785447852043579911371851831579657087371171555917008711449 : Int) * 1225653209790955232863751535853203972521529143849710374171205772670559258285557948748241974169157483897134820537555988249 := rfl
  have hBridge19 : (q11EdgeS003G016082E2LogP4 * (q11EdgeS003G016082E2LogY ^ 2)) = q11EdgeS003G016082E2LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G016082E2LogY ^ 2) 4 q11EdgeS003G016082E2LogP4 q11EdgeS003G016082E2LogP5 q11EdgeS003G016082E2LogP4_exact hBridge19
theorem q11EdgeS003G016082E2LogP6_exact : (q11EdgeS003G016082E2LogY ^ 2) ^ (6 : Nat) = q11EdgeS003G016082E2LogP6 := by
  have hBridge1 : q11EdgeS003G016082E2LogP6 = N3.frac (58696126897397139210242163662624171019573548675096857853771818924175454832881236776714497756057196219015334693899469654060255404561) (1276559695046936819554518910482846496204423885961695065584618575714277640015195036696033954735822190248800524421488571080364275173847575424131601) := rfl
  have hBridge2 : q11EdgeS003G016082E2LogP5 = N3.frac (9415452660738653782145032675387754463858427889988101785447852043579911371851831579657087371171555917008711449) (1225653209790955232863751535853203972521529143849710374171205772670559258285557948748241974169157483897134820537555988249) := rfl
  have hBridge3 : q11EdgeS003G016082E2LogY = N3.frac (-78955814933) (1020555812843) := rfl
  have hInt4 : (1020555812843 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1020555812843 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (1041534167127636443742649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-78955814933 : Int) * (-78955814933 : Int) * (1041534167127636443742649 : Int) = (6234020711734145794489 : Int) * 1020555812843 * 1020555812843 := rfl
  have hBridge8 : (q11EdgeS003G016082E2LogY * q11EdgeS003G016082E2LogY) = N3.frac (6234020711734145794489) (1041534167127636443742649) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G016082E2LogY ^ 2) = (q11EdgeS003G016082E2LogY * q11EdgeS003G016082E2LogY) := pow_two q11EdgeS003G016082E2LogY
  have hBridge10 : (q11EdgeS003G016082E2LogY ^ 2) = N3.frac (6234020711734145794489) (1041534167127636443742649) := hBridge9.trans hBridge8
  have hInt11 : (1225653209790955232863751535853203972521529143849710374171205772670559258285557948748241974169157483897134820537555988249 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1041534167127636443742649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1276559695046936819554518910482846496204423885961695065584618575714277640015195036696033954735822190248800524421488571080364275173847575424131601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9415452660738653782145032675387754463858427889988101785447852043579911371851831579657087371171555917008711449 : Int) * (6234020711734145794489 : Int) * (1276559695046936819554518910482846496204423885961695065584618575714277640015195036696033954735822190248800524421488571080364275173847575424131601 : Int) = (58696126897397139210242163662624171019573548675096857853771818924175454832881236776714497756057196219015334693899469654060255404561 : Int) * 1225653209790955232863751535853203972521529143849710374171205772670559258285557948748241974169157483897134820537555988249 * 1041534167127636443742649 := rfl
  have hBridge15 : (q11EdgeS003G016082E2LogP5 * (q11EdgeS003G016082E2LogY ^ 2)) = N3.frac (58696126897397139210242163662624171019573548675096857853771818924175454832881236776714497756057196219015334693899469654060255404561) (1276559695046936819554518910482846496204423885961695065584618575714277640015195036696033954735822190248800524421488571080364275173847575424131601) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1276559695046936819554518910482846496204423885961695065584618575714277640015195036696033954735822190248800524421488571080364275173847575424131601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1276559695046936819554518910482846496204423885961695065584618575714277640015195036696033954735822190248800524421488571080364275173847575424131601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (58696126897397139210242163662624171019573548675096857853771818924175454832881236776714497756057196219015334693899469654060255404561 : Int) * 1276559695046936819554518910482846496204423885961695065584618575714277640015195036696033954735822190248800524421488571080364275173847575424131601 = (58696126897397139210242163662624171019573548675096857853771818924175454832881236776714497756057196219015334693899469654060255404561 : Int) * 1276559695046936819554518910482846496204423885961695065584618575714277640015195036696033954735822190248800524421488571080364275173847575424131601 := rfl
  have hBridge19 : (q11EdgeS003G016082E2LogP5 * (q11EdgeS003G016082E2LogY ^ 2)) = q11EdgeS003G016082E2LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G016082E2LogY ^ 2) 5 q11EdgeS003G016082E2LogP5 q11EdgeS003G016082E2LogP6 q11EdgeS003G016082E2LogP5_exact hBridge19
def q11EdgeS003G016082E2LogPositive : QI := ⟨((-847357983417 : Rat) / 549755813888), ((-105919747927 : Rat) / 68719476736)⟩
theorem q11EdgeS003G016082E2LogPositive_exact : logPos q11EdgeS003G016082E2LogArgument q11EdgeS003G016082E2LogK = q11EdgeS003G016082E2LogPositive := by
  refine q11LogPos082_exact q11EdgeS003G016082E2LogArgument q11EdgeS003G016082E2LogK q11EdgeS003G016082E2LogDown q11EdgeS003G016082E2LogUp q11EdgeS003G016082E2LogY q11EdgeS003G016082E2LogH0 q11EdgeS003G016082E2LogP6 q11EdgeS003G016082E2LogPositive
    q11EdgeS003G016082E2LogDown_exact q11EdgeS003G016082E2LogUp_exact q11EdgeS003G016082E2LogY_exact q11EdgeS003G016082E2LogH0_exact q11EdgeS003G016082E2LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G016082E2LogDown = N3.frac (470799998955) (549755813888) := rfl
  have hBridge5 : q11EdgeS003G016082E2LogUp = N3.frac (941599997911) (1099511627776) := rfl
  have hBridge6 : q11EdgeS003G016082E2LogY = N3.frac (-78955814933) (1020555812843) := rfl
  have hBridge7 : q11EdgeS003G016082E2LogH0 = N3.frac (607913152916079000965221164644553657628663976465865883201759407411656612796494024036548137850120284405619892128540103833876) (606698338846522840267557010247335966398156926205606635214746857471926832851351184630379777213732954529081736166090214183255) := rfl
  have hBridge8 : q11EdgeS003G016082E2LogP6 = N3.frac (58696126897397139210242163662624171019573548675096857853771818924175454832881236776714497756057196219015334693899469654060255404561) (1276559695046936819554518910482846496204423885961695065584618575714277640015195036696033954735822190248800524421488571080364275173847575424131601) := rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : 0 < (549755813888 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 549755813887 rfl
  have hInt11 : (0 : Int) * 549755813888 < (470799998955 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 470799998954 rfl
  have hBridge12 : (0 : Rat) < q11EdgeS003G016082E2LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (1020555812843 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1020555812842 rfl
  have hInt14 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt15 : (-78955814933 : Int) * 1 < (0 : Int) * 1020555812843 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 78955814932 rfl
  have hBridge16 : q11EdgeS003G016082E2LogY < (0 : Rat) := by simpa only [hBridge6, hBridge1] using N3.lt hInt13 hInt14 hInt15
  have hBridge17 : (-q11EdgeS003G016082E2LogY) = N3.frac (78955814933) (1020555812843) := (congrArg (fun a : Rat => -a) hBridge6).trans (N3.neg (-78955814933) (1020555812843))
  have hInt18 : (1020555812843 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (606698338846522840267557010247335966398156926205606635214746857471926832851351184630379777213732954529081736166090214183255 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (619169516352010960273421696194812837662779976800833247345500166987742156954033303621308202046150485151762969535369868989059773884543965 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (-78955814933 : Int) * (607913152916079000965221164644553657628663976465865883201759407411656612796494024036548137850120284405619892128540103833876 : Int) * (619169516352010960273421696194812837662779976800833247345500166987742156954033303621308202046150485151762969535369868989059773884543965 : Int) = (-47998278396978462880217530645090101318117036561882774065676709271586508066905621753070148400239869667319450108044435885776117232070308 : Int) * 1020555812843 * 606698338846522840267557010247335966398156926205606635214746857471926832851351184630379777213732954529081736166090214183255 := rfl
  have hBridge22 : (q11EdgeS003G016082E2LogY * q11EdgeS003G016082E2LogH0) = N3.frac (-47998278396978462880217530645090101318117036561882774065676709271586508066905621753070148400239869667319450108044435885776117232070308) (619169516352010960273421696194812837662779976800833247345500166987742156954033303621308202046150485151762969535369868989059773884543965) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (619169516352010960273421696194812837662779976800833247345500166987742156954033303621308202046150485151762969535369868989059773884543965 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (619169516352010960273421696194812837662779976800833247345500166987742156954033303621308202046150485151762969535369868989059773884543965 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (2 : Int) * (-47998278396978462880217530645090101318117036561882774065676709271586508066905621753070148400239869667319450108044435885776117232070308 : Int) * (619169516352010960273421696194812837662779976800833247345500166987742156954033303621308202046150485151762969535369868989059773884543965 : Int) = (-95996556793956925760435061290180202636234073123765548131353418543173016133811243506140296800479739334638900216088871771552234464140616 : Int) * 1 * 619169516352010960273421696194812837662779976800833247345500166987742156954033303621308202046150485151762969535369868989059773884543965 := rfl
  have hBridge27 : ((2 : Rat) * (q11EdgeS003G016082E2LogY * q11EdgeS003G016082E2LogH0)) = N3.frac (-95996556793956925760435061290180202636234073123765548131353418543173016133811243506140296800479739334638900216088871771552234464140616) (619169516352010960273421696194812837662779976800833247345500166987742156954033303621308202046150485151762969535369868989059773884543965) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge22).trans (N3.mul hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (1020555812843 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1276559695046936819554518910482846496204423885961695065584618575714277640015195036696033954735822190248800524421488571080364275173847575424131601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (1302800417221238806917727263841636159542300333230162444419812605536201556226287113546500145789744884699281207606736940994955745526584537472759376535957951643 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (78955814933 : Int) * (58696126897397139210242163662624171019573548675096857853771818924175454832881236776714497756057196219015334693899469654060255404561 : Int) * (1302800417221238806917727263841636159542300333230162444419812605536201556226287113546500145789744884699281207606736940994955745526584537472759376535957951643 : Int) = (4634400532594772002887518052259651496153991029773014854552215310987984371406071374110423328605295764431442101580580730112831057753231360109413 : Int) * 1020555812843 * 1276559695046936819554518910482846496204423885961695065584618575714277640015195036696033954735822190248800524421488571080364275173847575424131601 := rfl
  have hBridge32 : ((-q11EdgeS003G016082E2LogY) * q11EdgeS003G016082E2LogP6) = N3.frac (4634400532594772002887518052259651496153991029773014854552215310987984371406071374110423328605295764431442101580580730112831057753231360109413) (1302800417221238806917727263841636159542300333230162444419812605536201556226287113546500145789744884699281207606736940994955745526584537472759376535957951643) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge8).trans (N3.mul hInt28 hInt29 hInt30 hInt31)
  have hInt33 : (1020555812843 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1020555812843 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (1041534167127636443742649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (-78955814933 : Int) * (-78955814933 : Int) * (1041534167127636443742649 : Int) = (6234020711734145794489 : Int) * 1020555812843 * 1020555812843 := rfl
  have hBridge37 : (q11EdgeS003G016082E2LogY * q11EdgeS003G016082E2LogY) = N3.frac (6234020711734145794489) (1041534167127636443742649) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt33 hInt34 hInt35 hInt36)
  have hBridge38 : (q11EdgeS003G016082E2LogY ^ 2) = (q11EdgeS003G016082E2LogY * q11EdgeS003G016082E2LogY) := pow_two q11EdgeS003G016082E2LogY
  have hBridge39 : (q11EdgeS003G016082E2LogY ^ 2) = N3.frac (6234020711734145794489) (1041534167127636443742649) := hBridge38.trans hBridge37
  have hInt40 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1041534167127636443742649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : (1041534167127636443742649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt43 : ((1 : Int) * 1041534167127636443742649 - (6234020711734145794489 : Int) * 1) * (1041534167127636443742649 : Int) = (1035300146415902297948160 : Int) * 1 * 1041534167127636443742649 := rfl
  have hBridge44 : ((1 : Rat) - (q11EdgeS003G016082E2LogY ^ 2)) = N3.frac (1035300146415902297948160) (1041534167127636443742649) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge39).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (1302800417221238806917727263841636159542300333230162444419812605536201556226287113546500145789744884699281207606736940994955745526584537472759376535957951643 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (1041534167127636443742649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (1295002607950505776232173473861155391646175238143214783462353852957322341761738518747509673166694570814352941720651786180144211630688236196905561711831941120 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt48 : (1035300146415902297948160 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (4634400532594772002887518052259651496153991029773014854552215310987984371406071374110423328605295764431442101580580730112831057753231360109413 : Int) * 1041534167127636443742649 * (1295002607950505776232173473861155391646175238143214783462353852957322341761738518747509673166694570814352941720651786180144211630688236196905561711831941120 : Int) = (4634400532594772002887518052259651496153991029773014854552215310987984371406071374110423328605295764431442101580580730112831057753231360109413 : Int) * 1302800417221238806917727263841636159542300333230162444419812605536201556226287113546500145789744884699281207606736940994955745526584537472759376535957951643 * (1035300146415902297948160 : Int) := rfl
  have hBridge50 : (((-q11EdgeS003G016082E2LogY) * q11EdgeS003G016082E2LogP6) / ((1 : Rat) - (q11EdgeS003G016082E2LogY ^ 2))) = N3.frac (4634400532594772002887518052259651496153991029773014854552215310987984371406071374110423328605295764431442101580580730112831057753231360109413) (1295002607950505776232173473861155391646175238143214783462353852957322341761738518747509673166694570814352941720651786180144211630688236196905561711831941120) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge32 hBridge44).trans (N3.div hInt45 hInt48 hInt46 hInt47 hInt49)
  have hInt51 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt52 : (1295002607950505776232173473861155391646175238143214783462353852957322341761738518747509673166694570814352941720651786180144211630688236196905561711831941120 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt53 : (647501303975252888116086736930577695823087619071607391731176926478661170880869259373754836583347285407176470860325893090072105815344118098452780855915970560 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (2 : Int) * (4634400532594772002887518052259651496153991029773014854552215310987984371406071374110423328605295764431442101580580730112831057753231360109413 : Int) * (647501303975252888116086736930577695823087619071607391731176926478661170880869259373754836583347285407176470860325893090072105815344118098452780855915970560 : Int) = (4634400532594772002887518052259651496153991029773014854552215310987984371406071374110423328605295764431442101580580730112831057753231360109413 : Int) * 1 * 1295002607950505776232173473861155391646175238143214783462353852957322341761738518747509673166694570814352941720651786180144211630688236196905561711831941120 := rfl
  have hBridge55 : ((2 : Rat) * (((-q11EdgeS003G016082E2LogY) * q11EdgeS003G016082E2LogP6) / ((1 : Rat) - (q11EdgeS003G016082E2LogY ^ 2)))) = N3.frac (4634400532594772002887518052259651496153991029773014854552215310987984371406071374110423328605295764431442101580580730112831057753231360109413) (647501303975252888116086736930577695823087619071607391731176926478661170880869259373754836583347285407176470860325893090072105815344118098452780855915970560) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge50).trans (N3.mul hInt51 hInt52 hInt53 hInt54)
  have hInt56 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge57 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt56
  have hBridge58 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge60 : (-2 : Rat) = N3.frac (-2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (-2 : Int)
  have hBridge61 : (q11EdgeS003G016082E2LogK : Rat) = (-2 : Rat) := by simp only [q11EdgeS003G016082E2LogK, Int.cast_ofNat, Int.cast_neg]
  have hBridge62 : (q11EdgeS003G016082E2LogK : Rat) = N3.frac (-2) (1) := hBridge61.trans hBridge60
  have hInt63 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt64 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt65 : (-2 : Int) * 1 < (0 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1 rfl
  have hBridge66 : (q11EdgeS003G016082E2LogK : Rat) < (0 : Rat) := by simpa only [hBridge62, hBridge1] using N3.lt hInt63 hInt64 hInt65
  have hInt67 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt68 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : ((941599997911 : Int) * 549755813888 - (470799998955 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 549755813888 := rfl
  have hBridge71 : (q11EdgeS003G016082E2LogUp - q11EdgeS003G016082E2LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt67 hInt68 hInt69 hInt70)
  have hInt72 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt73 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (941599997910 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (470799998955 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : (1 : Int) * 549755813888 * (941599997910 : Int) = (1 : Int) * 1099511627776 * (470799998955 : Int) := rfl
  have hBridge77 : ((q11EdgeS003G016082E2LogUp - q11EdgeS003G016082E2LogDown) / q11EdgeS003G016082E2LogDown) = N3.frac (1) (941599997910) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge71 hBridge4).trans (N3.div hInt72 hInt75 hInt73 hInt74 hInt76)
  have hInt78 : (619169516352010960273421696194812837662779976800833247345500166987742156954033303621308202046150485151762969535369868989059773884543965 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt79 : (647501303975252888116086736930577695823087619071607391731176926478661170880869259373754836583347285407176470860325893090072105815344118098452780855915970560 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt80 : (215833767991750962705362245643525898607695873023869130577058975492887056960289753124584945527782428469058823620108631030024035271781372699484260285305323520 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt81 : ((-95996556793956925760435061290180202636234073123765548131353418543173016133811243506140296800479739334638900216088871771552234464140616 : Int) * 647501303975252888116086736930577695823087619071607391731176926478661170880869259373754836583347285407176470860325893090072105815344118098452780855915970560 - (4634400532594772002887518052259651496153991029773014854552215310987984371406071374110423328605295764431442101580580730112831057753231360109413 : Int) * 619169516352010960273421696194812837662779976800833247345500166987742156954033303621308202046150485151762969535369868989059773884543965) * (215833767991750962705362245643525898607695873023869130577058975492887056960289753124584945527782428469058823620108631030024035271781372699484260285305323520 : Int) = (-33463046903774637636274271122594943850979897435495894907303519262752735423193643921630092828533645794158981009893423412356986369389791730677011668000345719 : Int) * 619169516352010960273421696194812837662779976800833247345500166987742156954033303621308202046150485151762969535369868989059773884543965 * 647501303975252888116086736930577695823087619071607391731176926478661170880869259373754836583347285407176470860325893090072105815344118098452780855915970560 := rfl
  have hBridge82 : (((2 : Rat) * (q11EdgeS003G016082E2LogY * q11EdgeS003G016082E2LogH0)) - ((2 : Rat) * (((-q11EdgeS003G016082E2LogY) * q11EdgeS003G016082E2LogP6) / ((1 : Rat) - (q11EdgeS003G016082E2LogY ^ 2))))) = N3.frac (-33463046903774637636274271122594943850979897435495894907303519262752735423193643921630092828533645794158981009893423412356986369389791730677011668000345719) (215833767991750962705362245643525898607695873023869130577058975492887056960289753124584945527782428469058823620108631030024035271781372699484260285305323520) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge27 hBridge55).trans (N3.sub hInt78 hInt79 hInt80 hInt81)
  have hInt83 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt84 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt85 : (250000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt86 : (-2 : Int) * (693147180559945309418 : Int) * (250000000000000000000 : Int) = (-346573590279972654709 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge87 : ((q11EdgeS003G016082E2LogK : Rat) * L2.hi) = N3.frac (-346573590279972654709) (250000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge59).trans (N3.mul hInt83 hInt84 hInt85 hInt86)
  have hInt88 : (215833767991750962705362245643525898607695873023869130577058975492887056960289753124584945527782428469058823620108631030024035271781372699484260285305323520 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (250000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt90 : (20583512114691826124702667774536695347566211035143769319253823804177003570584273636301512291696780058771021234522688963892367865732323903988290813952000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt91 : ((-33463046903774637636274271122594943850979897435495894907303519262752735423193643921630092828533645794158981009893423412356986369389791730677011668000345719 : Int) * 250000000000000000000 + (-346573590279972654709 : Int) * 215833767991750962705362245643525898607695873023869130577058975492887056960289753124584945527782428469058823620108631030024035271781372699484260285305323520) * (20583512114691826124702667774536695347566211035143769319253823804177003570584273636301512291696780058771021234522688963892367865732323903988290813952000000000000000000000 : Int) = (-31726091614722989631774514063115725480464878316166623882023620759672179074653579423861336980740237134997966494719123006726257868658045274114527657586487837000238788034247 : Int) * 215833767991750962705362245643525898607695873023869130577058975492887056960289753124584945527782428469058823620108631030024035271781372699484260285305323520 * 250000000000000000000 := rfl
  have hBridge92 : ((((2 : Rat) * (q11EdgeS003G016082E2LogY * q11EdgeS003G016082E2LogH0)) - ((2 : Rat) * (((-q11EdgeS003G016082E2LogY) * q11EdgeS003G016082E2LogP6) / ((1 : Rat) - (q11EdgeS003G016082E2LogY ^ 2))))) + ((q11EdgeS003G016082E2LogK : Rat) * L2.hi)) = N3.frac (-31726091614722989631774514063115725480464878316166623882023620759672179074653579423861336980740237134997966494719123006726257868658045274114527657586487837000238788034247) (20583512114691826124702667774536695347566211035143769319253823804177003570584273636301512291696780058771021234522688963892367865732323903988290813952000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge82 hBridge87).trans (N3.add hInt88 hInt89 hInt90 hInt91)
  have hInt93 : (619169516352010960273421696194812837662779976800833247345500166987742156954033303621308202046150485151762969535369868989059773884543965 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (647501303975252888116086736930577695823087619071607391731176926478661170880869259373754836583347285407176470860325893090072105815344118098452780855915970560 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt95 : (647501303975252888116086736930577695823087619071607391731176926478661170880869259373754836583347285407176470860325893090072105815344118098452780855915970560 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt96 : ((-95996556793956925760435061290180202636234073123765548131353418543173016133811243506140296800479739334638900216088871771552234464140616 : Int) * 647501303975252888116086736930577695823087619071607391731176926478661170880869259373754836583347285407176470860325893090072105815344118098452780855915970560 + (4634400532594772002887518052259651496153991029773014854552215310987984371406071374110423328605295764431442101580580730112831057753231360109413 : Int) * 619169516352010960273421696194812837662779976800833247345500166987742156954033303621308202046150485151762969535369868989059773884543965) * (647501303975252888116086736930577695823087619071607391731176926478661170880869259373754836583347285407176470860325893090072105815344118098452780855915970560 : Int) = (-100389140711314644107757623823779056516835173003495376739851011758549101838958955796147466342852716535819732438151407352867797946709149529915528541280818331 : Int) * 619169516352010960273421696194812837662779976800833247345500166987742156954033303621308202046150485151762969535369868989059773884543965 * 647501303975252888116086736930577695823087619071607391731176926478661170880869259373754836583347285407176470860325893090072105815344118098452780855915970560 := rfl
  have hBridge97 : (((2 : Rat) * (q11EdgeS003G016082E2LogY * q11EdgeS003G016082E2LogH0)) + ((2 : Rat) * (((-q11EdgeS003G016082E2LogY) * q11EdgeS003G016082E2LogP6) / ((1 : Rat) - (q11EdgeS003G016082E2LogY ^ 2))))) = N3.frac (-100389140711314644107757623823779056516835173003495376739851011758549101838958955796147466342852716535819732438151407352867797946709149529915528541280818331) (647501303975252888116086736930577695823087619071607391731176926478661170880869259373754836583347285407176470860325893090072105815344118098452780855915970560) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge27 hBridge55).trans (N3.add hInt93 hInt94 hInt95 hInt96)
  have hInt98 : (647501303975252888116086736930577695823087619071607391731176926478661170880869259373754836583347285407176470860325893090072105815344118098452780855915970560 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (941599997910 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt100 : (129500260795050577623217347386115539164617523814321478346235385295732234176173851874750967316669457081435294172065178618014421163068823619690556171183194112 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt101 : ((-100389140711314644107757623823779056516835173003495376739851011758549101838958955796147466342852716535819732438151407352867797946709149529915528541280818331 : Int) * 941599997910 + (1 : Int) * 647501303975252888116086736930577695823087619071607391731176926478661170880869259373754836583347285407176470860325893090072105815344118098452780855915970560) * (129500260795050577623217347386115539164617523814321478346235385295732234176173851874750967316669457081435294172065178618014421163068823619690556171183194112 : Int) = (-20077828142125396683613448356606069331808967205073567297129470294994266646645614957687774796717375748232564101003237627941245645289630921029659762873418783 : Int) * 647501303975252888116086736930577695823087619071607391731176926478661170880869259373754836583347285407176470860325893090072105815344118098452780855915970560 * 941599997910 := rfl
  have hBridge102 : ((((2 : Rat) * (q11EdgeS003G016082E2LogY * q11EdgeS003G016082E2LogH0)) + ((2 : Rat) * (((-q11EdgeS003G016082E2LogY) * q11EdgeS003G016082E2LogP6) / ((1 : Rat) - (q11EdgeS003G016082E2LogY ^ 2))))) + ((q11EdgeS003G016082E2LogUp - q11EdgeS003G016082E2LogDown) / q11EdgeS003G016082E2LogDown)) = N3.frac (-20077828142125396683613448356606069331808967205073567297129470294994266646645614957687774796717375748232564101003237627941245645289630921029659762873418783) (129500260795050577623217347386115539164617523814321478346235385295732234176173851874750967316669457081435294172065178618014421163068823619690556171183194112) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge97 hBridge77).trans (N3.add hInt98 hInt99 hInt100 hInt101)
  have hInt103 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt105 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt106 : (-2 : Int) * (693147180559945309417 : Int) * (500000000000000000000 : Int) = (-693147180559945309417 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge107 : ((q11EdgeS003G016082E2LogK : Rat) * L2.lo) = N3.frac (-693147180559945309417) (500000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge58).trans (N3.mul hInt103 hInt104 hInt105 hInt106)
  have hInt108 : (129500260795050577623217347386115539164617523814321478346235385295732234176173851874750967316669457081435294172065178618014421163068823619690556171183194112 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt110 : (61750536344075478374108003323610086042698633105431307957761471412531010711752820908904536875090340176313063703568066891677103597196971711964872441856000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt111 : ((-20077828142125396683613448356606069331808967205073567297129470294994266646645614957687774796717375748232564101003237627941245645289630921029659762873418783 : Int) * 500000000000000000000 + (-693147180559945309417 : Int) * 129500260795050577623217347386115539164617523814321478346235385295732234176173851874750967316669457081435294172065178618014421163068823619690556171183194112) * (61750536344075478374108003323610086042698633105431307957761471412531010711752820908904536875090340176313063703568066891677103597196971711964872441856000000000000000000000 : Int) = (-95178274844102504519632073550669103448104017029056645439490759210528407816095670710490801976559109655567855764118880949864453630746601301902252978437198698703190427812779 : Int) * 129500260795050577623217347386115539164617523814321478346235385295732234176173851874750967316669457081435294172065178618014421163068823619690556171183194112 * 500000000000000000000 := rfl
  have hBridge112 : (((((2 : Rat) * (q11EdgeS003G016082E2LogY * q11EdgeS003G016082E2LogH0)) + ((2 : Rat) * (((-q11EdgeS003G016082E2LogY) * q11EdgeS003G016082E2LogP6) / ((1 : Rat) - (q11EdgeS003G016082E2LogY ^ 2))))) + ((q11EdgeS003G016082E2LogUp - q11EdgeS003G016082E2LogDown) / q11EdgeS003G016082E2LogDown)) + ((q11EdgeS003G016082E2LogK : Rat) * L2.lo)) = N3.frac (-95178274844102504519632073550669103448104017029056645439490759210528407816095670710490801976559109655567855764118880949864453630746601301902252978437198698703190427812779) (61750536344075478374108003323610086042698633105431307957761471412531010711752820908904536875090340176313063703568066891677103597196971711964872441856000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge102 hBridge107).trans (N3.add hInt108 hInt109 hInt110 hInt111)
  have hInt113 : 0 < (20583512114691826124702667774536695347566211035143769319253823804177003570584273636301512291696780058771021234522688963892367865732323903988290813952000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt114 : (-1694715966834 : Int) * 20583512114691826124702667774536695347566211035143769319253823804177003570584273636301512291696780058771021234522688963892367865732323903988290813952000000000000000000000 ≤ (-31726091614722989631774514063115725480464878316166623882023620759672179074653579423861336980740237134997966494719123006726257868658045274114527657586487837000238788034247 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 14731429520934259375275857072882956647622373104162573398851183278474922185655404353880353942925794227131240911556737478812630333197233539532899305010089267771649795555328 rfl
  have hInt115 : (-31726091614722989631774514063115725480464878316166623882023620759672179074653579423861336980740237134997966494719123006726257868658045274114527657586487837000238788034247 : Int) * 1099511627776 < ((-1694715966834 : Int)+1) * 20583512114691826124702667774536695347566211035143769319253823804177003570584273636301512291696780058771021234522688963892367865732323903988290813952000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 5852082593757566749426810701653738699943837930981195920402640525702081384928869282421158348770985831639780322965951485079737532535090364455391508941910732228350204444671 rfl
  have hBridge116 : (rdn ((((2 : Rat) * (q11EdgeS003G016082E2LogY * q11EdgeS003G016082E2LogH0)) - ((2 : Rat) * (((-q11EdgeS003G016082E2LogY) * q11EdgeS003G016082E2LogP6) / ((1 : Rat) - (q11EdgeS003G016082E2LogY ^ 2))))) + ((q11EdgeS003G016082E2LogK : Rat) * L2.hi))) = N3.frac (-1694715966834) 1099511627776 := root129_rdn_cert (-1694715966834 : Int) hInt113 hBridge92 hInt114 hInt115
  have hInt117 : 0 < (61750536344075478374108003323610086042698633105431307957761471412531010711752820908904536875090340176313063703568066891677103597196971711964872441856000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt118 : ((-1694715966832 : Int)-1) * 61750536344075478374108003323610086042698633105431307957761471412531010711752820908904536875090340176313063703568066891677103597196971711964872441856000000000000000000000 < (-95178274844102504519632073550669103448104017029056645439490759210528407816095670710490801976559109655567855764118880949864453630746601301902252978437198698703190427812779 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 55522106124369588220702397586950819136064572220927179206027654997949206911021908046641553244565646852341106592357245469699263948073016870280047161354112431069538335850495 rfl
  have hInt119 : (-95178274844102504519632073550669103448104017029056645439490759210528407816095670710490801976559109655567855764118880949864453630746601301902252978437198698703190427812779 : Int) * 1099511627776 ≤ (-1694715966832 : Int) * 61750536344075478374108003323610086042698633105431307957761471412531010711752820908904536875090340176313063703568066891677103597196971711964872441856000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 6228430219705890153405605736659266906634060884504128751733816414581803800730912862262983630524693323971957111210821421977839649123954841684825280501887568930461664149504 rfl
  have hBridge120 : (rup (((((2 : Rat) * (q11EdgeS003G016082E2LogY * q11EdgeS003G016082E2LogH0)) + ((2 : Rat) * (((-q11EdgeS003G016082E2LogY) * q11EdgeS003G016082E2LogP6) / ((1 : Rat) - (q11EdgeS003G016082E2LogY ^ 2))))) + ((q11EdgeS003G016082E2LogUp - q11EdgeS003G016082E2LogDown) / q11EdgeS003G016082E2LogDown)) + ((q11EdgeS003G016082E2LogK : Rat) * L2.lo))) = N3.frac (-1694715966832) 1099511627776 := root129_rup_cert (-1694715966832 : Int) hInt117 hBridge112 hInt118 hInt119
  have hBridge121 : q11EdgeS003G016082E2LogPositive.lo = N3.frac (-847357983417) (549755813888) := rfl
  have hBridge122 : q11EdgeS003G016082E2LogPositive.hi = N3.frac (-105919747927) (68719476736) := rfl
  have hInt123 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt124 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt125 : (-1694715966834 : Int) * 549755813888 = (-847357983417 : Int) * 1099511627776 := rfl
  have hBridge126 : (rdn ((((2 : Rat) * (q11EdgeS003G016082E2LogY * q11EdgeS003G016082E2LogH0)) - ((2 : Rat) * (((-q11EdgeS003G016082E2LogY) * q11EdgeS003G016082E2LogP6) / ((1 : Rat) - (q11EdgeS003G016082E2LogY ^ 2))))) + ((q11EdgeS003G016082E2LogK : Rat) * L2.hi))) = q11EdgeS003G016082E2LogPositive.lo := by simpa only [hBridge116, hBridge121] using N3.eq hInt123 hInt124 hInt125
  have hInt127 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt128 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt129 : (-1694715966832 : Int) * 68719476736 = (-105919747927 : Int) * 1099511627776 := rfl
  have hBridge130 : (rup (((((2 : Rat) * (q11EdgeS003G016082E2LogY * q11EdgeS003G016082E2LogH0)) + ((2 : Rat) * (((-q11EdgeS003G016082E2LogY) * q11EdgeS003G016082E2LogP6) / ((1 : Rat) - (q11EdgeS003G016082E2LogY ^ 2))))) + ((q11EdgeS003G016082E2LogUp - q11EdgeS003G016082E2LogDown) / q11EdgeS003G016082E2LogDown)) + ((q11EdgeS003G016082E2LogK : Rat) * L2.lo))) = q11EdgeS003G016082E2LogPositive.hi := by simpa only [hBridge120, hBridge122] using N3.eq hInt127 hInt128 hInt129
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_neg (not_le_of_gt hBridge66), abs_of_neg hBridge16]
  exact ⟨hBridge126, hBridge130⟩
def q11EdgeS003G016082E2LogValue : QI := ⟨((-847357983417 : Rat) / 549755813888), ((-105919747927 : Rat) / 68719476736)⟩
theorem q11EdgeS003G016082E2LogValue_exact : logI q11EdgeS003G016082E2LogArgument = q11EdgeS003G016082E2LogValue := by
  refine q11LogI082_exact q11EdgeS003G016082E2LogArgument q11EdgeS003G016082E2LogK q11EdgeS003G016082E2LogPositive q11EdgeS003G016082E2LogValue q11EdgeS003G016082E2LogK_exact q11EdgeS003G016082E2LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G016082E2LogArgument = N3.frac (1347817831111172105536538551779107762321) (6295417929987668396101649332458025000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (6295417929987668396101649332458025000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 6295417929987668396101649332458024999999 rfl
  have hInt7 : (0 : Int) * 6295417929987668396101649332458025000000 < (1347817831111172105536538551779107762321 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1347817831111172105536538551779107762320 rfl
  have hBridge8 : (0 : Rat) < q11EdgeS003G016082E2LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS003G016082E2LogPositive.lo = N3.frac (-847357983417) (549755813888) := rfl
  have hBridge10 : q11EdgeS003G016082E2LogPositive.hi = N3.frac (-105919747927) (68719476736) := rfl
  have hBridge11 : q11EdgeS003G016082E2LogValue.lo = N3.frac (-847357983417) (549755813888) := rfl
  have hBridge12 : q11EdgeS003G016082E2LogValue.hi = N3.frac (-105919747927) (68719476736) := rfl
  have hInt13 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (-847357983417 : Int) * 549755813888 = (-847357983417 : Int) * 549755813888 := rfl
  have hBridge16 : q11EdgeS003G016082E2LogPositive.lo = q11EdgeS003G016082E2LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (-105919747927 : Int) * 68719476736 = (-105919747927 : Int) * 68719476736 := rfl
  have hBridge20 : q11EdgeS003G016082E2LogPositive.hi = q11EdgeS003G016082E2LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS003G016082E2AtanMagnitude : Rat := ((29129616295547374889 : Rat) / 22344647806250000000)
def q11EdgeS003G016082E2AtanReduced : Rat := ((22344647806250000000 : Rat) / 29129616295547374889)
def q11EdgeS003G016082E2AtanRatio : Rat := ((1989742338357875333 : Rat) / 183552408600939499556)
def q11EdgeS003G016082E2AtanDown : Rat := ((11918911083 : Rat) / 1099511627776)
def q11EdgeS003G016082E2AtanUp : Rat := ((2979727771 : Rat) / 274877906944)
def q11EdgeS003G016082E2AtanIndex : Nat := 3
theorem q11EdgeS003G016082E2AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS003G016082E2AtanArgument = q11EdgeS003G016082E2AtanMagnitude := by
  have hBridge1 : q11EdgeS003G016082E2AtanArgument = N3.frac (29129616295547374889) (22344647806250000000) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (22344647806250000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 22344647806249999999 rfl
  have hInt5 : (0 : Int) * 22344647806250000000 ≤ (29129616295547374889 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 29129616295547374889 rfl
  have hBridge6 : (0 : Rat) ≤ q11EdgeS003G016082E2AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS003G016082E2AtanMagnitude = N3.frac (29129616295547374889) (22344647806250000000) := rfl
  have hInt8 : (22344647806250000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (22344647806250000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (29129616295547374889 : Int) * 22344647806250000000 = (29129616295547374889 : Int) * 22344647806250000000 := rfl
  have hBridge11 : q11EdgeS003G016082E2AtanArgument = q11EdgeS003G016082E2AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS003G016082E2AtanReduced_exact : q11AtanPArg082 q11EdgeS003G016082E2AtanMagnitude = q11EdgeS003G016082E2AtanReduced := by
  have hBridge1 : q11EdgeS003G016082E2AtanMagnitude = N3.frac (29129616295547374889) (22344647806250000000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (22344647806250000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 22344647806249999999 rfl
  have hInt5 : (1 : Int) * 22344647806250000000 < (29129616295547374889 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 6784968489297374888 rfl
  have hBridge6 : (1 : Rat) < q11EdgeS003G016082E2AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (22344647806250000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (29129616295547374889 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (29129616295547374889 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) * 22344647806250000000 * (29129616295547374889 : Int) = (22344647806250000000 : Int) * 1 * (29129616295547374889 : Int) := rfl
  have hBridge12 : ((1 : Rat) / q11EdgeS003G016082E2AtanMagnitude) = N3.frac (22344647806250000000) (29129616295547374889) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS003G016082E2AtanReduced = N3.frac (22344647806250000000) (29129616295547374889) := rfl
  have hInt14 : (29129616295547374889 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (29129616295547374889 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (22344647806250000000 : Int) * 29129616295547374889 = (22344647806250000000 : Int) * 29129616295547374889 := rfl
  have hBridge17 : ((1 : Rat) / q11EdgeS003G016082E2AtanMagnitude) = q11EdgeS003G016082E2AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS003G016082E2AtanIndex_exact : atIdx q11EdgeS003G016082E2AtanReduced = q11EdgeS003G016082E2AtanIndex := by
  have hBridge1 : q11EdgeS003G016082E2AtanReduced = N3.frac (22344647806250000000) (29129616295547374889) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt11 : 0 < (29129616295547374889 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 29129616295547374888 rfl
  have hInt12 : (1 : Int) * 29129616295547374889 ≤ (22344647806250000000 : Int) * 8 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 149627566154452625111 rfl
  have hBridge13 : ((1 : Rat) / (8 : Rat)) ≤ q11EdgeS003G016082E2AtanReduced := by simpa only [hBridge9, hBridge1] using N3.le hInt10 hInt11 hInt12
  have hBridge14 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hBridge15 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (3 : Int) * 1 * (8 : Int) = (3 : Int) * 1 * (8 : Int) := rfl
  have hBridge21 : ((3 : Rat) / (8 : Rat)) = N3.frac (3) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge14 hBridge15).trans (N3.div hInt16 hInt19 hInt17 hInt18 hInt20)
  have hInt22 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt23 : 0 < (29129616295547374889 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 29129616295547374888 rfl
  have hInt24 : (3 : Int) * 29129616295547374889 ≤ (22344647806250000000 : Int) * 8 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 91368333563357875333 rfl
  have hBridge25 : ((3 : Rat) / (8 : Rat)) ≤ q11EdgeS003G016082E2AtanReduced := by simpa only [hBridge21, hBridge1] using N3.le hInt22 hInt23 hInt24
  have hBridge26 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hBridge27 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt28 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (5 : Int) * 1 * (8 : Int) = (5 : Int) * 1 * (8 : Int) := rfl
  have hBridge33 : ((5 : Rat) / (8 : Rat)) = N3.frac (5) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge26 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hInt34 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt35 : 0 < (29129616295547374889 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 29129616295547374888 rfl
  have hInt36 : (5 : Int) * 29129616295547374889 ≤ (22344647806250000000 : Int) * 8 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 33109100972263125555 rfl
  have hBridge37 : ((5 : Rat) / (8 : Rat)) ≤ q11EdgeS003G016082E2AtanReduced := by simpa only [hBridge33, hBridge1] using N3.le hInt34 hInt35 hInt36
  simp only [atIdx, if_neg (not_lt_of_ge hBridge13), if_neg (not_lt_of_ge hBridge25), if_neg (not_lt_of_ge hBridge37), q11EdgeS003G016082E2AtanIndex]
theorem q11EdgeS003G016082E2AtanRatio_exact : (q11EdgeS003G016082E2AtanReduced - (q11EdgeS003G016082E2AtanIndex : Rat) / 4) / (1 + q11EdgeS003G016082E2AtanReduced * ((q11EdgeS003G016082E2AtanIndex : Rat) / 4)) = q11EdgeS003G016082E2AtanRatio := by
  have hBridge1 : q11EdgeS003G016082E2AtanReduced = N3.frac (22344647806250000000) (29129616295547374889) := rfl
  have hBridge2 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hBridge3 : (q11EdgeS003G016082E2AtanIndex : Rat) = (3 : Rat) := by simp only [q11EdgeS003G016082E2AtanIndex, Nat.cast_ofNat]
  have hBridge4 : (q11EdgeS003G016082E2AtanIndex : Rat) = N3.frac (3) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (3 : Int) * 1 * (4 : Int) = (3 : Int) * 1 * (4 : Int) := rfl
  have hBridge11 : ((q11EdgeS003G016082E2AtanIndex : Rat) / (4 : Rat)) = N3.frac (3) (4) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (29129616295547374889 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (116518465182189499556 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : ((22344647806250000000 : Int) * 4 - (3 : Int) * 29129616295547374889) * (116518465182189499556 : Int) = (1989742338357875333 : Int) * 29129616295547374889 * 4 := rfl
  have hBridge16 : (q11EdgeS003G016082E2AtanReduced - ((q11EdgeS003G016082E2AtanIndex : Rat) / (4 : Rat))) = N3.frac (1989742338357875333) (116518465182189499556) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (29129616295547374889 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (29129616295547374889 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (22344647806250000000 : Int) * (3 : Int) * (29129616295547374889 : Int) = (16758485854687500000 : Int) * 29129616295547374889 * 4 := rfl
  have hBridge22 : (q11EdgeS003G016082E2AtanReduced * ((q11EdgeS003G016082E2AtanIndex : Rat) / (4 : Rat))) = N3.frac (16758485854687500000) (29129616295547374889) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (29129616295547374889 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (29129616295547374889 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : ((1 : Int) * 29129616295547374889 + (16758485854687500000 : Int) * 1) * (29129616295547374889 : Int) = (45888102150234874889 : Int) * 1 * 29129616295547374889 := rfl
  have hBridge27 : ((1 : Rat) + (q11EdgeS003G016082E2AtanReduced * ((q11EdgeS003G016082E2AtanIndex : Rat) / (4 : Rat)))) = N3.frac (45888102150234874889) (29129616295547374889) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (116518465182189499556 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (29129616295547374889 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (183552408600939499556 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (45888102150234874889 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1989742338357875333 : Int) * 29129616295547374889 * (183552408600939499556 : Int) = (1989742338357875333 : Int) * 116518465182189499556 * (45888102150234874889 : Int) := rfl
  have hBridge33 : ((q11EdgeS003G016082E2AtanReduced - ((q11EdgeS003G016082E2AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS003G016082E2AtanReduced * ((q11EdgeS003G016082E2AtanIndex : Rat) / (4 : Rat))))) = N3.frac (1989742338357875333) (183552408600939499556) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS003G016082E2AtanRatio = N3.frac (1989742338357875333) (183552408600939499556) := rfl
  have hInt35 : (183552408600939499556 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (183552408600939499556 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (1989742338357875333 : Int) * 183552408600939499556 = (1989742338357875333 : Int) * 183552408600939499556 := rfl
  have hBridge38 : ((q11EdgeS003G016082E2AtanReduced - ((q11EdgeS003G016082E2AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS003G016082E2AtanReduced * ((q11EdgeS003G016082E2AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS003G016082E2AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS003G016082E2AtanDown_exact : rdn q11EdgeS003G016082E2AtanRatio = q11EdgeS003G016082E2AtanDown := by
  have hBridge1 : q11EdgeS003G016082E2AtanRatio = N3.frac (1989742338357875333) (183552408600939499556) := rfl
  have hInt2 : 0 < (183552408600939499556 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : (11918911083 : Int) * 183552408600939499556 ≤ (1989742338357875333 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 117609744745226070260 rfl
  have hInt4 : (1989742338357875333 : Int) * 1099511627776 < ((11918911083 : Int)+1) * 183552408600939499556 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 65942663855713429295 rfl
  have hBridge5 : (rdn q11EdgeS003G016082E2AtanRatio) = N3.frac (11918911083) 1099511627776 := root129_rdn_cert (11918911083 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS003G016082E2AtanDown = N3.frac (11918911083) (1099511627776) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (11918911083 : Int) * 1099511627776 = (11918911083 : Int) * 1099511627776 := rfl
  have hBridge10 : (rdn q11EdgeS003G016082E2AtanRatio) = q11EdgeS003G016082E2AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS003G016082E2AtanUp_exact : rup q11EdgeS003G016082E2AtanRatio = q11EdgeS003G016082E2AtanUp := by
  have hBridge1 : q11EdgeS003G016082E2AtanRatio = N3.frac (1989742338357875333) (183552408600939499556) := rfl
  have hInt2 : 0 < (183552408600939499556 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : ((11918911084 : Int)-1) * 183552408600939499556 < (1989742338357875333 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 117609744745226070259 rfl
  have hInt4 : (1989742338357875333 : Int) * 1099511627776 ≤ (11918911084 : Int) * 183552408600939499556 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 65942663855713429296 rfl
  have hBridge5 : (rup q11EdgeS003G016082E2AtanRatio) = N3.frac (11918911084) 1099511627776 := root129_rup_cert (11918911084 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS003G016082E2AtanUp = N3.frac (2979727771) (274877906944) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (11918911084 : Int) * 274877906944 = (2979727771 : Int) * 1099511627776 := rfl
  have hBridge10 : (rup q11EdgeS003G016082E2AtanRatio) = q11EdgeS003G016082E2AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS003G016082E2AtanH0 : Rat := ((994127264436972898229087526663729307462813614361866558898851935458697792645907463992231712594241172315880793529248276745877 : Rat) / (385 * 2 ^ 400))
def q11EdgeS003G016082E2AtanH1 : Rat := ((822297032909674804469197048134782900286238005147780264401660147974143146868984320641328477490768841 : Rat) / (1155 * 2 ^ 320))
def q11EdgeS003G016082E2AtanH2 : Rat := ((136035805845283444638493348364213420781075517576852047037691658088836766757 : Rat) / (385 * 2 ^ 240))
def q11EdgeS003G016082E2AtanH3 : Rat := ((16075048816214993280243855195690880707516388984791 : Rat) / (77 * 2 ^ 160))
def q11EdgeS003G016082E2AtanH4 : Rat := ((13296905471788280779671935 : Rat) / (99 * 2 ^ 80))
def q11EdgeS003G016082E2AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS003G016082E2AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS003G016082E2AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS003G016082E2AtanP1 : Rat := ((142060441404460232889 : Rat) / (1 * 2 ^ 80))
def q11EdgeS003G016082E2AtanP2 : Rat := ((20181169012030079265936168086624117286321 : Rat) / (1 * 2 ^ 160))
def q11EdgeS003G016082E2AtanP3 : Rat := ((2866945777907007684361804218809621011854724530990442354011369 : Rat) / (1 * 2 ^ 240))
def q11EdgeS003G016082E2AtanP4 : Rat := ((407279582692123125643230309881843193662910423614610121235268811490296689093715041 : Rat) / (1 * 2 ^ 320))
def q11EdgeS003G016082E2AtanP5 : Rat := ((57858317292267373321766559469904841045675396303668606762456606931610762729376687087342692829062183449 : Rat) / (1 * 2 ^ 400))
def q11EdgeS003G016082E2AtanP6 : Rat := ((8219378093458817430597910029925416123073528337751329269809342280289641334997636612169524602578016022982721994245381254161 : Rat) / (1 * 2 ^ 480))
theorem q11EdgeS003G016082E2AtanH6_exact : hsum (-q11EdgeS003G016082E2AtanDown ^ 2) 6 0 = q11EdgeS003G016082E2AtanH6 := by
  have hBridge1 : q11EdgeS003G016082E2AtanDown = N3.frac (11918911083) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (11918911083 : Int) * (11918911083 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (142060441404460232889 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS003G016082E2AtanDown * q11EdgeS003G016082E2AtanDown) = N3.frac (142060441404460232889) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G016082E2AtanDown ^ 2) = (q11EdgeS003G016082E2AtanDown * q11EdgeS003G016082E2AtanDown) := pow_two q11EdgeS003G016082E2AtanDown
  have hBridge8 : (q11EdgeS003G016082E2AtanDown ^ 2) = N3.frac (142060441404460232889) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G016082E2AtanDown ^ 2)) = N3.frac (-142060441404460232889) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (142060441404460232889) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G016082E2AtanH6 = N3.frac (0) (1) := rfl
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge15 : (0 : Rat) = q11EdgeS003G016082E2AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS003G016082E2AtanH5_exact : hsum (-q11EdgeS003G016082E2AtanDown ^ 2) 5 1 = q11EdgeS003G016082E2AtanH5 := by
  have hBridge1 : q11EdgeS003G016082E2AtanDown = N3.frac (11918911083) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (11918911083 : Int) * (11918911083 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (142060441404460232889 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS003G016082E2AtanDown * q11EdgeS003G016082E2AtanDown) = N3.frac (142060441404460232889) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G016082E2AtanDown ^ 2) = (q11EdgeS003G016082E2AtanDown * q11EdgeS003G016082E2AtanDown) := pow_two q11EdgeS003G016082E2AtanDown
  have hBridge8 : (q11EdgeS003G016082E2AtanDown ^ 2) = N3.frac (142060441404460232889) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G016082E2AtanDown ^ 2)) = N3.frac (-142060441404460232889) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (142060441404460232889) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G016082E2AtanH5 = N3.frac (1) (11) := rfl
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G016082E2AtanH6 = N3.frac (0) (1) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (-142060441404460232889 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS003G016082E2AtanDown ^ 2)) * q11EdgeS003G016082E2AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS003G016082E2AtanDown ^ 2)) * q11EdgeS003G016082E2AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS003G016082E2AtanDown ^ 2)) * q11EdgeS003G016082E2AtanH6)) = q11EdgeS003G016082E2AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G016082E2AtanDown ^ 2) 5 0 q11EdgeS003G016082E2AtanH6 q11EdgeS003G016082E2AtanH5 q11EdgeS003G016082E2AtanH6_exact hBridge33
private theorem root158SharedFracBridge_8aebecce5ba30e18 : q11EdgeS003G016082E2AtanH4 = N3.frac (13296905471788280779671935) (((99 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS003G016082E2AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G016082E2AtanH4_exact : hsum (-q11EdgeS003G016082E2AtanDown ^ 2) 4 2 = q11EdgeS003G016082E2AtanH4 := by
  have hBridge1 : q11EdgeS003G016082E2AtanDown = N3.frac (11918911083) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (11918911083 : Int) * (11918911083 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (142060441404460232889 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS003G016082E2AtanDown * q11EdgeS003G016082E2AtanDown) = N3.frac (142060441404460232889) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G016082E2AtanDown ^ 2) = (q11EdgeS003G016082E2AtanDown * q11EdgeS003G016082E2AtanDown) := pow_two q11EdgeS003G016082E2AtanDown
  have hBridge8 : (q11EdgeS003G016082E2AtanDown ^ 2) = N3.frac (142060441404460232889) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G016082E2AtanDown ^ 2)) = N3.frac (-142060441404460232889) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (142060441404460232889) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G016082E2AtanH4 = N3.frac (13296905471788280779671935) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_8aebecce5ba30e18
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G016082E2AtanH5 = N3.frac (1) (11) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-142060441404460232889 : Int) * (1 : Int) * (((11 * 2 ^ 80 : Nat) : Int) : Int) = (-142060441404460232889 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS003G016082E2AtanDown ^ 2)) * q11EdgeS003G016082E2AtanH5) = N3.frac (-142060441404460232889) (((11 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 80 : Nat) : Int) + (-142060441404460232889 : Int) * 9) * (((99 * 2 ^ 80 : Nat) : Int) : Int) = (13296905471788280779671935 : Int) * 9 * ((11 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS003G016082E2AtanDown ^ 2)) * q11EdgeS003G016082E2AtanH5)) = N3.frac (13296905471788280779671935) (((99 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (13296905471788280779671935 : Int) * ((99 * 2 ^ 80 : Nat) : Int) = (13296905471788280779671935 : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS003G016082E2AtanDown ^ 2)) * q11EdgeS003G016082E2AtanH5)) = q11EdgeS003G016082E2AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G016082E2AtanDown ^ 2) 4 1 q11EdgeS003G016082E2AtanH5 q11EdgeS003G016082E2AtanH4 q11EdgeS003G016082E2AtanH5_exact hBridge33
private theorem root158SharedFracBridge_7c4362b135d8968b : q11EdgeS003G016082E2AtanH3 = N3.frac (16075048816214993280243855195690880707516388984791) (((77 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS003G016082E2AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G016082E2AtanH3_exact : hsum (-q11EdgeS003G016082E2AtanDown ^ 2) 3 3 = q11EdgeS003G016082E2AtanH3 := by
  have hBridge1 : q11EdgeS003G016082E2AtanDown = N3.frac (11918911083) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (11918911083 : Int) * (11918911083 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (142060441404460232889 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS003G016082E2AtanDown * q11EdgeS003G016082E2AtanDown) = N3.frac (142060441404460232889) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G016082E2AtanDown ^ 2) = (q11EdgeS003G016082E2AtanDown * q11EdgeS003G016082E2AtanDown) := pow_two q11EdgeS003G016082E2AtanDown
  have hBridge8 : (q11EdgeS003G016082E2AtanDown ^ 2) = N3.frac (142060441404460232889) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G016082E2AtanDown ^ 2)) = N3.frac (-142060441404460232889) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (142060441404460232889) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G016082E2AtanH3 = N3.frac (16075048816214993280243855195690880707516388984791) (((77 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_7c4362b135d8968b
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G016082E2AtanH4 = N3.frac (13296905471788280779671935) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_8aebecce5ba30e18
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((11 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-142060441404460232889 : Int) * (13296905471788280779671935 : Int) * (((11 * 2 ^ 160 : Nat) : Int) : Int) = (-209884917848402856668280598318929814124141135 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS003G016082E2AtanDown ^ 2)) * q11EdgeS003G016082E2AtanH4) = N3.frac (-209884917848402856668280598318929814124141135) (((11 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((77 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 160 : Nat) : Int) + (-209884917848402856668280598318929814124141135 : Int) * 7) * (((77 * 2 ^ 160 : Nat) : Int) : Int) = (16075048816214993280243855195690880707516388984791 : Int) * 7 * ((11 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS003G016082E2AtanDown ^ 2)) * q11EdgeS003G016082E2AtanH4)) = N3.frac (16075048816214993280243855195690880707516388984791) (((77 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((77 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt31 : (((77 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt32 : (16075048816214993280243855195690880707516388984791 : Int) * ((77 * 2 ^ 160 : Nat) : Int) = (16075048816214993280243855195690880707516388984791 : Int) * ((77 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS003G016082E2AtanDown ^ 2)) * q11EdgeS003G016082E2AtanH4)) = q11EdgeS003G016082E2AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G016082E2AtanDown ^ 2) 3 2 q11EdgeS003G016082E2AtanH4 q11EdgeS003G016082E2AtanH3 q11EdgeS003G016082E2AtanH4_exact hBridge33
private theorem root158SharedFracBridge_1a2a672095873b94 : q11EdgeS003G016082E2AtanH2 = N3.frac (136035805845283444638493348364213420781075517576852047037691658088836766757) (((385 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS003G016082E2AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G016082E2AtanH2_exact : hsum (-q11EdgeS003G016082E2AtanDown ^ 2) 2 4 = q11EdgeS003G016082E2AtanH2 := by
  have hBridge1 : q11EdgeS003G016082E2AtanDown = N3.frac (11918911083) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (11918911083 : Int) * (11918911083 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (142060441404460232889 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS003G016082E2AtanDown * q11EdgeS003G016082E2AtanDown) = N3.frac (142060441404460232889) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G016082E2AtanDown ^ 2) = (q11EdgeS003G016082E2AtanDown * q11EdgeS003G016082E2AtanDown) := pow_two q11EdgeS003G016082E2AtanDown
  have hBridge8 : (q11EdgeS003G016082E2AtanDown ^ 2) = N3.frac (142060441404460232889) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G016082E2AtanDown ^ 2)) = N3.frac (-142060441404460232889) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (142060441404460232889) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G016082E2AtanH2 = N3.frac (136035805845283444638493348364213420781075517576852047037691658088836766757) (((385 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_1a2a672095873b94
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G016082E2AtanH3 = N3.frac (16075048816214993280243855195690880707516388984791) (((77 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_7c4362b135d8968b
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((77 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt22 : (((77 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt23 : (-142060441404460232889 : Int) * (16075048816214993280243855195690880707516388984791 : Int) * (((77 * 2 ^ 240 : Nat) : Int) : Int) = (-2283628530429747884111838598260987528148496514122547534403882138991199 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((77 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS003G016082E2AtanDown ^ 2)) * q11EdgeS003G016082E2AtanH3) = N3.frac (-2283628530429747884111838598260987528148496514122547534403882138991199) (((77 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((77 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt27 : (((385 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt28 : ((1 : Int) * ((77 * 2 ^ 240 : Nat) : Int) + (-2283628530429747884111838598260987528148496514122547534403882138991199 : Int) * 5) * (((385 * 2 ^ 240 : Nat) : Int) : Int) = (136035805845283444638493348364213420781075517576852047037691658088836766757 : Int) * 5 * ((77 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS003G016082E2AtanDown ^ 2)) * q11EdgeS003G016082E2AtanH3)) = N3.frac (136035805845283444638493348364213420781075517576852047037691658088836766757) (((385 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((385 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt31 : (((385 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt32 : (136035805845283444638493348364213420781075517576852047037691658088836766757 : Int) * ((385 * 2 ^ 240 : Nat) : Int) = (136035805845283444638493348364213420781075517576852047037691658088836766757 : Int) * ((385 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS003G016082E2AtanDown ^ 2)) * q11EdgeS003G016082E2AtanH3)) = q11EdgeS003G016082E2AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G016082E2AtanDown ^ 2) 2 3 q11EdgeS003G016082E2AtanH3 q11EdgeS003G016082E2AtanH2 q11EdgeS003G016082E2AtanH3_exact hBridge33
private theorem root158SharedFracBridge_7ab5e49669a6c75b : q11EdgeS003G016082E2AtanH1 = N3.frac (822297032909674804469197048134782900286238005147780264401660147974143146868984320641328477490768841) (((1155 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS003G016082E2AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G016082E2AtanH1_exact : hsum (-q11EdgeS003G016082E2AtanDown ^ 2) 1 5 = q11EdgeS003G016082E2AtanH1 := by
  have hBridge1 : q11EdgeS003G016082E2AtanDown = N3.frac (11918911083) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (11918911083 : Int) * (11918911083 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (142060441404460232889 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS003G016082E2AtanDown * q11EdgeS003G016082E2AtanDown) = N3.frac (142060441404460232889) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G016082E2AtanDown ^ 2) = (q11EdgeS003G016082E2AtanDown * q11EdgeS003G016082E2AtanDown) := pow_two q11EdgeS003G016082E2AtanDown
  have hBridge8 : (q11EdgeS003G016082E2AtanDown ^ 2) = N3.frac (142060441404460232889) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G016082E2AtanDown ^ 2)) = N3.frac (-142060441404460232889) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (142060441404460232889) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G016082E2AtanH1 = N3.frac (822297032909674804469197048134782900286238005147780264401660147974143146868984320641328477490768841) (((1155 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_7ab5e49669a6c75b
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G016082E2AtanH2 = N3.frac (136035805845283444638493348364213420781075517576852047037691658088836766757) (((385 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_1a2a672095873b94
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((385 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt22 : (((385 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt23 : (-142060441404460232889 : Int) * (136035805845283444638493348364213420781075517576852047037691658088836766757 : Int) * (((385 * 2 ^ 320 : Nat) : Int) : Int) = (-19325306625192417628769580164887945267745319843684009316957012470482518854097039170641993270973 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((385 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS003G016082E2AtanDown ^ 2)) * q11EdgeS003G016082E2AtanH2) = N3.frac (-19325306625192417628769580164887945267745319843684009316957012470482518854097039170641993270973) (((385 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((385 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt27 : (((1155 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt28 : ((1 : Int) * ((385 * 2 ^ 320 : Nat) : Int) + (-19325306625192417628769580164887945267745319843684009316957012470482518854097039170641993270973 : Int) * 3) * (((1155 * 2 ^ 320 : Nat) : Int) : Int) = (822297032909674804469197048134782900286238005147780264401660147974143146868984320641328477490768841 : Int) * 3 * ((385 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS003G016082E2AtanDown ^ 2)) * q11EdgeS003G016082E2AtanH2)) = N3.frac (822297032909674804469197048134782900286238005147780264401660147974143146868984320641328477490768841) (((1155 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((1155 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt31 : (((1155 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt32 : (822297032909674804469197048134782900286238005147780264401660147974143146868984320641328477490768841 : Int) * ((1155 * 2 ^ 320 : Nat) : Int) = (822297032909674804469197048134782900286238005147780264401660147974143146868984320641328477490768841 : Int) * ((1155 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS003G016082E2AtanDown ^ 2)) * q11EdgeS003G016082E2AtanH2)) = q11EdgeS003G016082E2AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G016082E2AtanDown ^ 2) 1 4 q11EdgeS003G016082E2AtanH2 q11EdgeS003G016082E2AtanH1 q11EdgeS003G016082E2AtanH2_exact hBridge33
private theorem root158SharedFracBridge_9ae6b8ae047070a5 : q11EdgeS003G016082E2AtanH0 = N3.frac (994127264436972898229087526663729307462813614361866558898851935458697792645907463992231712594241172315880793529248276745877) (((385 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS003G016082E2AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G016082E2AtanH0_exact : hsum (-q11EdgeS003G016082E2AtanDown ^ 2) 0 6 = q11EdgeS003G016082E2AtanH0 := by
  have hBridge1 : q11EdgeS003G016082E2AtanDown = N3.frac (11918911083) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (11918911083 : Int) * (11918911083 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (142060441404460232889 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS003G016082E2AtanDown * q11EdgeS003G016082E2AtanDown) = N3.frac (142060441404460232889) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G016082E2AtanDown ^ 2) = (q11EdgeS003G016082E2AtanDown * q11EdgeS003G016082E2AtanDown) := pow_two q11EdgeS003G016082E2AtanDown
  have hBridge8 : (q11EdgeS003G016082E2AtanDown ^ 2) = N3.frac (142060441404460232889) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G016082E2AtanDown ^ 2)) = N3.frac (-142060441404460232889) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (142060441404460232889) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G016082E2AtanH0 = N3.frac (994127264436972898229087526663729307462813614361866558898851935458697792645907463992231712594241172315880793529248276745877) (((385 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_9ae6b8ae047070a5
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G016082E2AtanH1 = N3.frac (822297032909674804469197048134782900286238005147780264401660147974143146868984320641328477490768841) (((1155 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_7ab5e49669a6c75b
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((1155 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt22 : (((385 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt23 : (-142060441404460232889 : Int) * (822297032909674804469197048134782900286238005147780264401660147974143146868984320641328477490768841 : Int) * (((385 * 2 ^ 400 : Nat) : Int) : Int) = (-38938626486908788441354557430264154123115877384493540951916809451541830576395940181748418611892786941927680259508203883 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((1155 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS003G016082E2AtanDown ^ 2)) * q11EdgeS003G016082E2AtanH1) = N3.frac (-38938626486908788441354557430264154123115877384493540951916809451541830576395940181748418611892786941927680259508203883) (((385 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((385 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt27 : (((385 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt28 : ((1 : Int) * ((385 * 2 ^ 400 : Nat) : Int) + (-38938626486908788441354557430264154123115877384493540951916809451541830576395940181748418611892786941927680259508203883 : Int) * 1) * (((385 * 2 ^ 400 : Nat) : Int) : Int) = (994127264436972898229087526663729307462813614361866558898851935458697792645907463992231712594241172315880793529248276745877 : Int) * 1 * ((385 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS003G016082E2AtanDown ^ 2)) * q11EdgeS003G016082E2AtanH1)) = N3.frac (994127264436972898229087526663729307462813614361866558898851935458697792645907463992231712594241172315880793529248276745877) (((385 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((385 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt31 : (((385 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt32 : (994127264436972898229087526663729307462813614361866558898851935458697792645907463992231712594241172315880793529248276745877 : Int) * ((385 * 2 ^ 400 : Nat) : Int) = (994127264436972898229087526663729307462813614361866558898851935458697792645907463992231712594241172315880793529248276745877 : Int) * ((385 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS003G016082E2AtanDown ^ 2)) * q11EdgeS003G016082E2AtanH1)) = q11EdgeS003G016082E2AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G016082E2AtanDown ^ 2) 0 5 q11EdgeS003G016082E2AtanH1 q11EdgeS003G016082E2AtanH0 q11EdgeS003G016082E2AtanH1_exact hBridge33
theorem q11EdgeS003G016082E2AtanP0_exact : (q11EdgeS003G016082E2AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS003G016082E2AtanP0 := by
  have hBridge1 : q11EdgeS003G016082E2AtanP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS003G016082E2AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_5d2de058708eb859 : q11EdgeS003G016082E2AtanP1 = N3.frac (142060441404460232889) (((1 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS003G016082E2AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G016082E2AtanP1_exact : (q11EdgeS003G016082E2AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS003G016082E2AtanP1 := by
  have hBridge1 : q11EdgeS003G016082E2AtanP1 = N3.frac (142060441404460232889) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_5d2de058708eb859
  have hBridge2 : q11EdgeS003G016082E2AtanP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS003G016082E2AtanDown = N3.frac (11918911083) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (11918911083 : Int) * (11918911083 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (142060441404460232889 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS003G016082E2AtanDown * q11EdgeS003G016082E2AtanDown) = N3.frac (142060441404460232889) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G016082E2AtanDown ^ 2) = (q11EdgeS003G016082E2AtanDown * q11EdgeS003G016082E2AtanDown) := pow_two q11EdgeS003G016082E2AtanDown
  have hBridge10 : (q11EdgeS003G016082E2AtanDown ^ 2) = N3.frac (142060441404460232889) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (142060441404460232889 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (142060441404460232889 : Int) * 1 * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G016082E2AtanP0 * (q11EdgeS003G016082E2AtanDown ^ 2)) = N3.frac (142060441404460232889) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (142060441404460232889 : Int) * ((1 * 2 ^ 80 : Nat) : Int) = (142060441404460232889 : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G016082E2AtanP0 * (q11EdgeS003G016082E2AtanDown ^ 2)) = q11EdgeS003G016082E2AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G016082E2AtanDown ^ 2) 0 q11EdgeS003G016082E2AtanP0 q11EdgeS003G016082E2AtanP1 q11EdgeS003G016082E2AtanP0_exact hBridge19
private theorem root158SharedFracBridge_a009b22a281f79b8 : q11EdgeS003G016082E2AtanP2 = N3.frac (20181169012030079265936168086624117286321) (((1 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS003G016082E2AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G016082E2AtanP2_exact : (q11EdgeS003G016082E2AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS003G016082E2AtanP2 := by
  have hBridge1 : q11EdgeS003G016082E2AtanP2 = N3.frac (20181169012030079265936168086624117286321) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_a009b22a281f79b8
  have hBridge2 : q11EdgeS003G016082E2AtanP1 = N3.frac (142060441404460232889) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_5d2de058708eb859
  have hBridge3 : q11EdgeS003G016082E2AtanDown = N3.frac (11918911083) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (11918911083 : Int) * (11918911083 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (142060441404460232889 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS003G016082E2AtanDown * q11EdgeS003G016082E2AtanDown) = N3.frac (142060441404460232889) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G016082E2AtanDown ^ 2) = (q11EdgeS003G016082E2AtanDown * q11EdgeS003G016082E2AtanDown) := pow_two q11EdgeS003G016082E2AtanDown
  have hBridge10 : (q11EdgeS003G016082E2AtanDown ^ 2) = N3.frac (142060441404460232889) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (142060441404460232889 : Int) * (142060441404460232889 : Int) * (((1 * 2 ^ 160 : Nat) : Int) : Int) = (20181169012030079265936168086624117286321 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G016082E2AtanP1 * (q11EdgeS003G016082E2AtanDown ^ 2)) = N3.frac (20181169012030079265936168086624117286321) (((1 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (20181169012030079265936168086624117286321 : Int) * ((1 * 2 ^ 160 : Nat) : Int) = (20181169012030079265936168086624117286321 : Int) * ((1 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G016082E2AtanP1 * (q11EdgeS003G016082E2AtanDown ^ 2)) = q11EdgeS003G016082E2AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G016082E2AtanDown ^ 2) 1 q11EdgeS003G016082E2AtanP1 q11EdgeS003G016082E2AtanP2 q11EdgeS003G016082E2AtanP1_exact hBridge19
private theorem root158SharedFracBridge_82b72a3c875a0a8c : q11EdgeS003G016082E2AtanP3 = N3.frac (2866945777907007684361804218809621011854724530990442354011369) (((1 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS003G016082E2AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G016082E2AtanP3_exact : (q11EdgeS003G016082E2AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS003G016082E2AtanP3 := by
  have hBridge1 : q11EdgeS003G016082E2AtanP3 = N3.frac (2866945777907007684361804218809621011854724530990442354011369) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_82b72a3c875a0a8c
  have hBridge2 : q11EdgeS003G016082E2AtanP2 = N3.frac (20181169012030079265936168086624117286321) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_a009b22a281f79b8
  have hBridge3 : q11EdgeS003G016082E2AtanDown = N3.frac (11918911083) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (11918911083 : Int) * (11918911083 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (142060441404460232889 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS003G016082E2AtanDown * q11EdgeS003G016082E2AtanDown) = N3.frac (142060441404460232889) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G016082E2AtanDown ^ 2) = (q11EdgeS003G016082E2AtanDown * q11EdgeS003G016082E2AtanDown) := pow_two q11EdgeS003G016082E2AtanDown
  have hBridge10 : (q11EdgeS003G016082E2AtanDown ^ 2) = N3.frac (142060441404460232889) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (20181169012030079265936168086624117286321 : Int) * (142060441404460232889 : Int) * (((1 * 2 ^ 240 : Nat) : Int) : Int) = (2866945777907007684361804218809621011854724530990442354011369 : Int) * ((1 * 2 ^ 160 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G016082E2AtanP2 * (q11EdgeS003G016082E2AtanDown ^ 2)) = N3.frac (2866945777907007684361804218809621011854724530990442354011369) (((1 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (2866945777907007684361804218809621011854724530990442354011369 : Int) * ((1 * 2 ^ 240 : Nat) : Int) = (2866945777907007684361804218809621011854724530990442354011369 : Int) * ((1 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G016082E2AtanP2 * (q11EdgeS003G016082E2AtanDown ^ 2)) = q11EdgeS003G016082E2AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G016082E2AtanDown ^ 2) 2 q11EdgeS003G016082E2AtanP2 q11EdgeS003G016082E2AtanP3 q11EdgeS003G016082E2AtanP2_exact hBridge19
private theorem root158SharedFracBridge_53221f8193fd9330 : q11EdgeS003G016082E2AtanP4 = N3.frac (407279582692123125643230309881843193662910423614610121235268811490296689093715041) (((1 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS003G016082E2AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G016082E2AtanP4_exact : (q11EdgeS003G016082E2AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS003G016082E2AtanP4 := by
  have hBridge1 : q11EdgeS003G016082E2AtanP4 = N3.frac (407279582692123125643230309881843193662910423614610121235268811490296689093715041) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_53221f8193fd9330
  have hBridge2 : q11EdgeS003G016082E2AtanP3 = N3.frac (2866945777907007684361804218809621011854724530990442354011369) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_82b72a3c875a0a8c
  have hBridge3 : q11EdgeS003G016082E2AtanDown = N3.frac (11918911083) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (11918911083 : Int) * (11918911083 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (142060441404460232889 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS003G016082E2AtanDown * q11EdgeS003G016082E2AtanDown) = N3.frac (142060441404460232889) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G016082E2AtanDown ^ 2) = (q11EdgeS003G016082E2AtanDown * q11EdgeS003G016082E2AtanDown) := pow_two q11EdgeS003G016082E2AtanDown
  have hBridge10 : (q11EdgeS003G016082E2AtanDown ^ 2) = N3.frac (142060441404460232889) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (2866945777907007684361804218809621011854724530990442354011369 : Int) * (142060441404460232889 : Int) * (((1 * 2 ^ 320 : Nat) : Int) : Int) = (407279582692123125643230309881843193662910423614610121235268811490296689093715041 : Int) * ((1 * 2 ^ 240 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G016082E2AtanP3 * (q11EdgeS003G016082E2AtanDown ^ 2)) = N3.frac (407279582692123125643230309881843193662910423614610121235268811490296689093715041) (((1 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (407279582692123125643230309881843193662910423614610121235268811490296689093715041 : Int) * ((1 * 2 ^ 320 : Nat) : Int) = (407279582692123125643230309881843193662910423614610121235268811490296689093715041 : Int) * ((1 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G016082E2AtanP3 * (q11EdgeS003G016082E2AtanDown ^ 2)) = q11EdgeS003G016082E2AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G016082E2AtanDown ^ 2) 3 q11EdgeS003G016082E2AtanP3 q11EdgeS003G016082E2AtanP4 q11EdgeS003G016082E2AtanP3_exact hBridge19
private theorem root158SharedFracBridge_3e53a50d504756f0 : q11EdgeS003G016082E2AtanP5 = N3.frac (57858317292267373321766559469904841045675396303668606762456606931610762729376687087342692829062183449) (((1 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS003G016082E2AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G016082E2AtanP5_exact : (q11EdgeS003G016082E2AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS003G016082E2AtanP5 := by
  have hBridge1 : q11EdgeS003G016082E2AtanP5 = N3.frac (57858317292267373321766559469904841045675396303668606762456606931610762729376687087342692829062183449) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_3e53a50d504756f0
  have hBridge2 : q11EdgeS003G016082E2AtanP4 = N3.frac (407279582692123125643230309881843193662910423614610121235268811490296689093715041) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_53221f8193fd9330
  have hBridge3 : q11EdgeS003G016082E2AtanDown = N3.frac (11918911083) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (11918911083 : Int) * (11918911083 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (142060441404460232889 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS003G016082E2AtanDown * q11EdgeS003G016082E2AtanDown) = N3.frac (142060441404460232889) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G016082E2AtanDown ^ 2) = (q11EdgeS003G016082E2AtanDown * q11EdgeS003G016082E2AtanDown) := pow_two q11EdgeS003G016082E2AtanDown
  have hBridge10 : (q11EdgeS003G016082E2AtanDown ^ 2) = N3.frac (142060441404460232889) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (407279582692123125643230309881843193662910423614610121235268811490296689093715041 : Int) * (142060441404460232889 : Int) * (((1 * 2 ^ 400 : Nat) : Int) : Int) = (57858317292267373321766559469904841045675396303668606762456606931610762729376687087342692829062183449 : Int) * ((1 * 2 ^ 320 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G016082E2AtanP4 * (q11EdgeS003G016082E2AtanDown ^ 2)) = N3.frac (57858317292267373321766559469904841045675396303668606762456606931610762729376687087342692829062183449) (((1 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (57858317292267373321766559469904841045675396303668606762456606931610762729376687087342692829062183449 : Int) * ((1 * 2 ^ 400 : Nat) : Int) = (57858317292267373321766559469904841045675396303668606762456606931610762729376687087342692829062183449 : Int) * ((1 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G016082E2AtanP4 * (q11EdgeS003G016082E2AtanDown ^ 2)) = q11EdgeS003G016082E2AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G016082E2AtanDown ^ 2) 4 q11EdgeS003G016082E2AtanP4 q11EdgeS003G016082E2AtanP5 q11EdgeS003G016082E2AtanP4_exact hBridge19
private theorem root158SharedFracBridge_ed30079768f33b65 : q11EdgeS003G016082E2AtanP6 = N3.frac (8219378093458817430597910029925416123073528337751329269809342280289641334997636612169524602578016022982721994245381254161) (((1 * 2 ^ 480 : Nat) : Int)) := by simp only [q11EdgeS003G016082E2AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G016082E2AtanP6_exact : (q11EdgeS003G016082E2AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS003G016082E2AtanP6 := by
  have hBridge1 : q11EdgeS003G016082E2AtanP6 = N3.frac (8219378093458817430597910029925416123073528337751329269809342280289641334997636612169524602578016022982721994245381254161) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_ed30079768f33b65
  have hBridge2 : q11EdgeS003G016082E2AtanP5 = N3.frac (57858317292267373321766559469904841045675396303668606762456606931610762729376687087342692829062183449) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_3e53a50d504756f0
  have hBridge3 : q11EdgeS003G016082E2AtanDown = N3.frac (11918911083) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (11918911083 : Int) * (11918911083 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (142060441404460232889 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS003G016082E2AtanDown * q11EdgeS003G016082E2AtanDown) = N3.frac (142060441404460232889) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G016082E2AtanDown ^ 2) = (q11EdgeS003G016082E2AtanDown * q11EdgeS003G016082E2AtanDown) := pow_two q11EdgeS003G016082E2AtanDown
  have hBridge10 : (q11EdgeS003G016082E2AtanDown ^ 2) = N3.frac (142060441404460232889) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (57858317292267373321766559469904841045675396303668606762456606931610762729376687087342692829062183449 : Int) * (142060441404460232889 : Int) * (((1 * 2 ^ 480 : Nat) : Int) : Int) = (8219378093458817430597910029925416123073528337751329269809342280289641334997636612169524602578016022982721994245381254161 : Int) * ((1 * 2 ^ 400 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G016082E2AtanP5 * (q11EdgeS003G016082E2AtanDown ^ 2)) = N3.frac (8219378093458817430597910029925416123073528337751329269809342280289641334997636612169524602578016022982721994245381254161) (((1 * 2 ^ 480 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (8219378093458817430597910029925416123073528337751329269809342280289641334997636612169524602578016022982721994245381254161 : Int) * ((1 * 2 ^ 480 : Nat) : Int) = (8219378093458817430597910029925416123073528337751329269809342280289641334997636612169524602578016022982721994245381254161 : Int) * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G016082E2AtanP5 * (q11EdgeS003G016082E2AtanDown ^ 2)) = q11EdgeS003G016082E2AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G016082E2AtanDown ^ 2) 5 q11EdgeS003G016082E2AtanP5 q11EdgeS003G016082E2AtanP6 q11EdgeS003G016082E2AtanP5_exact hBridge19
def q11EdgeS003G016082E2AtanSeries : QI := ⟨((186217962283611064267492519256680152677420641347815511023909070489751798718000283888356668006407410225462419831885291555907167559915183936432386536268216510053 : Rat) / (5005 * 2 ^ 520)), ((186217962299235415761824135808593270002691274480887387410423248469537954429867283014057186078327431775945229754858209937549680037374779988442600274812928940443 : Rat) / (5005 * 2 ^ 520))⟩
def q11EdgeS003G016082E2AtanShifted : QI := ⟨((1072027586878531359655516728242056348223837774548174783839442265835684623067543603071390349742229837164075335029026665019848498657200156843856517229163259269773406030208386901 : Rat) / (477313995361328125 * 2 ^ 520)), ((1072027586880021413930219827749997591217861368439583042555332286188848797862587228324334565506120356861352357908029065266036967256206502297047140656889432988371863987075463339 : Rat) / (477313995361328125 * 2 ^ 520))⟩
def q11EdgeS003G016082E2AtanPositive : QI := ⟨((1501458299615589356066776686457268903996520055330631019432199083441441997046824066409954984238311571081611733869510167446210723350430397192631056229623338583126460427607426901 : Rat) / (477313995361328125 * 2 ^ 520)), ((1501458299617079410349671445961470242020251656438350345026511250514828941477549628311559774827704788852484140154558142845669285876465961723522245841855590497840873024766916779 : Rat) / (477313995361328125 * 2 ^ 520))⟩
def q11EdgeS003G016082E2AtanValue : QI := ⟨((1007653430319 : Rat) / 1099511627776), ((1007653430321 : Rat) / 1099511627776)⟩
private theorem root158SharedFracBridge_1449345de8592e12 : q11EdgeS003G016082E2AtanSeries.lo = N3.frac (186217962283611064267492519256680152677420641347815511023909070489751798718000283888356668006407410225462419831885291555907167559915183936432386536268216510053) (((5005 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS003G016082E2AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_f218378eb22e36e5 : q11EdgeS003G016082E2AtanSeries.hi = N3.frac (186217962299235415761824135808593270002691274480887387410423248469537954429867283014057186078327431775945229754858209937549680037374779988442600274812928940443) (((5005 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS003G016082E2AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G016082E2AtanSeries_exact : atser q11EdgeS003G016082E2AtanRatio = q11EdgeS003G016082E2AtanSeries := by
  refine q11Atser082_exact q11EdgeS003G016082E2AtanRatio q11EdgeS003G016082E2AtanDown q11EdgeS003G016082E2AtanUp q11EdgeS003G016082E2AtanH0 q11EdgeS003G016082E2AtanP6 q11EdgeS003G016082E2AtanSeries
    q11EdgeS003G016082E2AtanDown_exact q11EdgeS003G016082E2AtanUp_exact q11EdgeS003G016082E2AtanH0_exact q11EdgeS003G016082E2AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G016082E2AtanDown = N3.frac (11918911083) (1099511627776) := rfl
  have hBridge5 : q11EdgeS003G016082E2AtanUp = N3.frac (2979727771) (274877906944) := rfl
  have hBridge6 : q11EdgeS003G016082E2AtanH0 = N3.frac (994127264436972898229087526663729307462813614361866558898851935458697792645907463992231712594241172315880793529248276745877) (((385 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_9ae6b8ae047070a5
  have hBridge7 : q11EdgeS003G016082E2AtanP6 = N3.frac (8219378093458817430597910029925416123073528337751329269809342280289641334997636612169524602578016022982721994245381254161) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_ed30079768f33b65
  have hInt8 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt9 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt10 : (0 : Int) * 1099511627776 ≤ (11918911083 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 11918911083 rfl
  have hBridge11 : (0 : Rat) ≤ q11EdgeS003G016082E2AtanDown := by simpa only [hBridge1, hBridge4] using N3.le hInt8 hInt9 hInt10
  have hInt12 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((385 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt14 : (((385 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt15 : (11918911083 : Int) * (994127264436972898229087526663729307462813614361866558898851935458697792645907463992231712594241172315880793529248276745877 : Int) * (((385 * 2 ^ 440 : Nat) : Int) : Int) = (11848914470010308031673302394529381256830443798580939301426598609514673809514942367169433985143571790690664366902591970365084549854791 : Int) * 1099511627776 * ((385 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS003G016082E2AtanDown * q11EdgeS003G016082E2AtanH0) = N3.frac (11848914470010308031673302394529381256830443798580939301426598609514673809514942367169433985143571790690664366902591970365084549854791) (((385 * 2 ^ 440 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hInt17 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt19 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (11918911083 : Int) * (8219378093458817430597910029925416123073528337751329269809342280289641334997636612169524602578016022982721994245381254161 : Int) * (((1 * 2 ^ 520 : Nat) : Int) : Int) = (97966036653493708877627013172314903892687968928738885731912867001484698557798246795593919460508285548480347894719136851779982766363 : Int) * 1099511627776 * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge21 : (q11EdgeS003G016082E2AtanDown * q11EdgeS003G016082E2AtanP6) = N3.frac (97966036653493708877627013172314903892687968928738885731912867001484698557798246795593919460508285548480347894719136851779982766363) (((1 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt23 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt26 : (13 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (97966036653493708877627013172314903892687968928738885731912867001484698557798246795593919460508285548480347894719136851779982766363 : Int) * 1 * (((13 * 2 ^ 520 : Nat) : Int) : Int) = (97966036653493708877627013172314903892687968928738885731912867001484698557798246795593919460508285548480347894719136851779982766363 : Int) * ((1 * 2 ^ 520 : Nat) : Int) * (13 : Int) := rfl
  have hBridge28 : ((q11EdgeS003G016082E2AtanDown * q11EdgeS003G016082E2AtanP6) / (13 : Rat)) = N3.frac (97966036653493708877627013172314903892687968928738885731912867001484698557798246795593919460508285548480347894719136851779982766363) (((13 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge21 hBridge22).trans (N3.div hInt23 hInt26 hInt24 hInt25 hInt27)
  have hInt29 : (((385 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt30 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt31 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt32 : ((11848914470010308031673302394529381256830443798580939301426598609514673809514942367169433985143571790690664366902591970365084549854791 : Int) * ((13 * 2 ^ 520 : Nat) : Int) - (97966036653493708877627013172314903892687968928738885731912867001484698557798246795593919460508285548480347894719136851779982766363 : Int) * ((385 * 2 ^ 440 : Nat) : Int)) * (((5005 * 2 ^ 520 : Nat) : Int) : Int) = (186217962283611064267492519256680152677420641347815511023909070489751798718000283888356668006407410225462419831885291555907167559915183936432386536268216510053 : Int) * ((385 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge33 : ((q11EdgeS003G016082E2AtanDown * q11EdgeS003G016082E2AtanH0) - ((q11EdgeS003G016082E2AtanDown * q11EdgeS003G016082E2AtanP6) / (13 : Rat))) = N3.frac (186217962283611064267492519256680152677420641347815511023909070489751798718000283888356668006407410225462419831885291555907167559915183936432386536268216510053) (((5005 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge28).trans (N3.sub hInt29 hInt30 hInt31 hInt32)
  have hInt34 : (((385 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt35 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt36 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt37 : ((11848914470010308031673302394529381256830443798580939301426598609514673809514942367169433985143571790690664366902591970365084549854791 : Int) * ((13 * 2 ^ 520 : Nat) : Int) + (97966036653493708877627013172314903892687968928738885731912867001484698557798246795593919460508285548480347894719136851779982766363 : Int) * ((385 * 2 ^ 440 : Nat) : Int)) * (((5005 * 2 ^ 520 : Nat) : Int) : Int) = (186217962283611064267492594690528375867576477120615653706385067859487873846942297461264259149625299730112452439203276147287039889783062870167762406854946609563 : Int) * ((385 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge38 : ((q11EdgeS003G016082E2AtanDown * q11EdgeS003G016082E2AtanH0) + ((q11EdgeS003G016082E2AtanDown * q11EdgeS003G016082E2AtanP6) / (13 : Rat))) = N3.frac (186217962283611064267492594690528375867576477120615653706385067859487873846942297461264259149625299730112452439203276147287039889783062870167762406854946609563) (((5005 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge28).trans (N3.add hInt34 hInt35 hInt36 hInt37)
  have hInt39 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((2979727771 : Int) * 1099511627776 - (11918911083 : Int) * 274877906944) * (1099511627776 : Int) = (1 : Int) * 274877906944 * 1099511627776 := rfl
  have hBridge43 : (q11EdgeS003G016082E2AtanUp - q11EdgeS003G016082E2AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt45 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt47 : ((186217962283611064267492594690528375867576477120615653706385067859487873846942297461264259149625299730112452439203276147287039889783062870167762406854946609563 : Int) * 1099511627776 + (1 : Int) * ((5005 * 2 ^ 520 : Nat) : Int)) * (((5005 * 2 ^ 520 : Nat) : Int) : Int) = (186217962299235415761824135808593270002691274480887387410423248469537954429867283014057186078327431775945229754858209937549680037374779988442600274812928940443 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) * 1099511627776 := rfl
  have hBridge48 : (((q11EdgeS003G016082E2AtanDown * q11EdgeS003G016082E2AtanH0) + ((q11EdgeS003G016082E2AtanDown * q11EdgeS003G016082E2AtanP6) / (13 : Rat))) + (q11EdgeS003G016082E2AtanUp - q11EdgeS003G016082E2AtanDown)) = N3.frac (186217962299235415761824135808593270002691274480887387410423248469537954429867283014057186078327431775945229754858209937549680037374779988442600274812928940443) (((5005 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge38 hBridge43).trans (N3.add hInt44 hInt45 hInt46 hInt47)
  have hInt49 : (2 : Nat) * 6 + 1 = 13 := rfl
  have hBridge50 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt49
  have hBridge51 : q11EdgeS003G016082E2AtanSeries.lo = N3.frac (186217962283611064267492519256680152677420641347815511023909070489751798718000283888356668006407410225462419831885291555907167559915183936432386536268216510053) (((5005 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_1449345de8592e12
  have hBridge52 : q11EdgeS003G016082E2AtanSeries.hi = N3.frac (186217962299235415761824135808593270002691274480887387410423248469537954429867283014057186078327431775945229754858209937549680037374779988442600274812928940443) (((5005 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_f218378eb22e36e5
  have hInt53 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt54 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt55 : (186217962283611064267492519256680152677420641347815511023909070489751798718000283888356668006407410225462419831885291555907167559915183936432386536268216510053 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) = (186217962283611064267492519256680152677420641347815511023909070489751798718000283888356668006407410225462419831885291555907167559915183936432386536268216510053 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge56 : ((q11EdgeS003G016082E2AtanDown * q11EdgeS003G016082E2AtanH0) - ((q11EdgeS003G016082E2AtanDown * q11EdgeS003G016082E2AtanP6) / (13 : Rat))) = q11EdgeS003G016082E2AtanSeries.lo := by simpa only [hBridge33, hBridge51] using N3.eq hInt53 hInt54 hInt55
  have hInt57 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt58 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt59 : (186217962299235415761824135808593270002691274480887387410423248469537954429867283014057186078327431775945229754858209937549680037374779988442600274812928940443 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) = (186217962299235415761824135808593270002691274480887387410423248469537954429867283014057186078327431775945229754858209937549680037374779988442600274812928940443 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge60 : (((q11EdgeS003G016082E2AtanDown * q11EdgeS003G016082E2AtanH0) + ((q11EdgeS003G016082E2AtanDown * q11EdgeS003G016082E2AtanP6) / (13 : Rat))) + (q11EdgeS003G016082E2AtanUp - q11EdgeS003G016082E2AtanDown)) = q11EdgeS003G016082E2AtanSeries.hi := by simpa only [hBridge48, hBridge52] using N3.eq hInt57 hInt58 hInt59
  simp only [q11QIFields082, q11AtserFinish082, abs_of_nonneg hBridge11, nAtan, hBridge50]
  exact ⟨hBridge56, hBridge60⟩
private theorem root158SharedFracBridge_0ed5d1d94cbe733c : q11EdgeS003G016082E2AtanShifted.lo = N3.frac (1072027586878531359655516728242056348223837774548174783839442265835684623067543603071390349742229837164075335029026665019848498657200156843856517229163259269773406030208386901) (((477313995361328125 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS003G016082E2AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_84c5a9f9fe2c8533 : q11EdgeS003G016082E2AtanShifted.hi = N3.frac (1072027586880021413930219827749997591217861368439583042555332286188848797862587228324334565506120356861352357908029065266036967256206502297047140656889432988371863987075463339) (((477313995361328125 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS003G016082E2AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G016082E2AtanShifted_exact : atanS q11EdgeS003G016082E2AtanReduced = q11EdgeS003G016082E2AtanShifted := by
  refine q11AtanS082_exact q11EdgeS003G016082E2AtanReduced q11EdgeS003G016082E2AtanRatio q11EdgeS003G016082E2AtanIndex q11EdgeS003G016082E2AtanSeries q11EdgeS003G016082E2AtanShifted
    q11EdgeS003G016082E2AtanIndex_exact q11EdgeS003G016082E2AtanRatio_exact q11EdgeS003G016082E2AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt4 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge5 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt4
  have hBridge6 : (atTab 3).lo = N3.frac (643501108793284386802) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge7 : (atTab 3).hi = N3.frac (643501108793284386803) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge8 : q11EdgeS003G016082E2AtanSeries.lo = N3.frac (186217962283611064267492519256680152677420641347815511023909070489751798718000283888356668006407410225462419831885291555907167559915183936432386536268216510053) (((5005 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_1449345de8592e12
  have hBridge9 : q11EdgeS003G016082E2AtanSeries.hi = N3.frac (186217962299235415761824135808593270002691274480887387410423248469537954429867283014057186078327431775945229754858209937549680037374779988442600274812928940443) (((5005 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_f218378eb22e36e5
  have hInt10 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt12 : (((477313995361328125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt13 : ((643501108793284386802 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) + (186217962283611064267492519256680152677420641347815511023909070489751798718000283888356668006407410225462419831885291555907167559915183936432386536268216510053 : Int) * 1000000000000000000000) * (((477313995361328125 * 2 ^ 520 : Nat) : Int) : Int) = (1072027586878531359655516728242056348223837774548174783839442265835684623067543603071390349742229837164075335029026665019848498657200156843856517229163259269773406030208386901 : Int) * 1000000000000000000000 * ((5005 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge14 : ((atTab 3).lo + q11EdgeS003G016082E2AtanSeries.lo) = N3.frac (1072027586878531359655516728242056348223837774548174783839442265835684623067543603071390349742229837164075335029026665019848498657200156843856517229163259269773406030208386901) (((477313995361328125 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge6 hBridge8).trans (N3.add hInt10 hInt11 hInt12 hInt13)
  have hInt15 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt17 : (((477313995361328125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt18 : ((643501108793284386803 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) + (186217962299235415761824135808593270002691274480887387410423248469537954429867283014057186078327431775945229754858209937549680037374779988442600274812928940443 : Int) * 1000000000000000000000) * (((477313995361328125 * 2 ^ 520 : Nat) : Int) : Int) = (1072027586880021413930219827749997591217861368439583042555332286188848797862587228324334565506120356861352357908029065266036967256206502297047140656889432988371863987075463339 : Int) * 1000000000000000000000 * ((5005 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge19 : ((atTab 3).hi + q11EdgeS003G016082E2AtanSeries.hi) = N3.frac (1072027586880021413930219827749997591217861368439583042555332286188848797862587228324334565506120356861352357908029065266036967256206502297047140656889432988371863987075463339) (((477313995361328125 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge7 hBridge9).trans (N3.add hInt15 hInt16 hInt17 hInt18)
  have hBridge20 : q11EdgeS003G016082E2AtanShifted.lo = N3.frac (1072027586878531359655516728242056348223837774548174783839442265835684623067543603071390349742229837164075335029026665019848498657200156843856517229163259269773406030208386901) (((477313995361328125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_0ed5d1d94cbe733c
  have hBridge21 : q11EdgeS003G016082E2AtanShifted.hi = N3.frac (1072027586880021413930219827749997591217861368439583042555332286188848797862587228324334565506120356861352357908029065266036967256206502297047140656889432988371863987075463339) (((477313995361328125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_84c5a9f9fe2c8533
  have hInt22 : (((477313995361328125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt23 : (((477313995361328125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt24 : (1072027586878531359655516728242056348223837774548174783839442265835684623067543603071390349742229837164075335029026665019848498657200156843856517229163259269773406030208386901 : Int) * ((477313995361328125 * 2 ^ 520 : Nat) : Int) = (1072027586878531359655516728242056348223837774548174783839442265835684623067543603071390349742229837164075335029026665019848498657200156843856517229163259269773406030208386901 : Int) * ((477313995361328125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge25 : ((atTab 3).lo + q11EdgeS003G016082E2AtanSeries.lo) = q11EdgeS003G016082E2AtanShifted.lo := by simpa only [hBridge14, hBridge20] using N3.eq hInt22 hInt23 hInt24
  have hInt26 : (((477313995361328125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt27 : (((477313995361328125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt28 : (1072027586880021413930219827749997591217861368439583042555332286188848797862587228324334565506120356861352357908029065266036967256206502297047140656889432988371863987075463339 : Int) * ((477313995361328125 * 2 ^ 520 : Nat) : Int) = (1072027586880021413930219827749997591217861368439583042555332286188848797862587228324334565506120356861352357908029065266036967256206502297047140656889432988371863987075463339 : Int) * ((477313995361328125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge29 : ((atTab 3).hi + q11EdgeS003G016082E2AtanSeries.hi) = q11EdgeS003G016082E2AtanShifted.hi := by simpa only [hBridge19, hBridge21] using N3.eq hInt26 hInt27 hInt28
  simp only [q11QIFields082, q11EdgeS003G016082E2AtanIndex, add]
  exact ⟨hBridge25, hBridge29⟩
private theorem root158SharedFracBridge_eadadebab0b6b191 : q11EdgeS003G016082E2AtanPositive.lo = N3.frac (1501458299615589356066776686457268903996520055330631019432199083441441997046824066409954984238311571081611733869510167446210723350430397192631056229623338583126460427607426901) (((477313995361328125 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS003G016082E2AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_7d48935830c367ce : q11EdgeS003G016082E2AtanPositive.hi = N3.frac (1501458299617079410349671445961470242020251656438350345026511250514828941477549628311559774827704788852484140154558142845669285876465961723522245841855590497840873024766916779) (((477313995361328125 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS003G016082E2AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G016082E2AtanPositive_exact : atanP q11EdgeS003G016082E2AtanMagnitude = q11EdgeS003G016082E2AtanPositive := by
  refine q11AtanP082_exact q11EdgeS003G016082E2AtanMagnitude q11EdgeS003G016082E2AtanReduced q11EdgeS003G016082E2AtanShifted q11EdgeS003G016082E2AtanPositive
    q11EdgeS003G016082E2AtanReduced_exact q11EdgeS003G016082E2AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G016082E2AtanMagnitude = N3.frac (29129616295547374889) (22344647806250000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (22344647806250000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 22344647806249999999 rfl
  have hInt7 : (1 : Int) * 22344647806250000000 < (29129616295547374889 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 6784968489297374888 rfl
  have hBridge8 : (1 : Rat) < q11EdgeS003G016082E2AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS003G016082E2AtanShifted.lo = N3.frac (1072027586878531359655516728242056348223837774548174783839442265835684623067543603071390349742229837164075335029026665019848498657200156843856517229163259269773406030208386901) (((477313995361328125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_0ed5d1d94cbe733c
  have hBridge24 : q11EdgeS003G016082E2AtanShifted.hi = N3.frac (1072027586880021413930219827749997591217861368439583042555332286188848797862587228324334565506120356861352357908029065266036967256206502297047140656889432988371863987075463339) (((477313995361328125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_84c5a9f9fe2c8533
  have hInt25 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (((477313995361328125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt32 : (((477313995361328125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt33 : ((157079632679489661923 : Int) * ((477313995361328125 * 2 ^ 520 : Nat) : Int) - (1072027586880021413930219827749997591217861368439583042555332286188848797862587228324334565506120356861352357908029065266036967256206502297047140656889432988371863987075463339 : Int) * 100000000000000000000) * (((477313995361328125 * 2 ^ 520 : Nat) : Int) : Int) = (1501458299615589356066776686457268903996520055330631019432199083441441997046824066409954984238311571081611733869510167446210723350430397192631056229623338583126460427607426901 : Int) * 100000000000000000000 * ((477313995361328125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS003G016082E2AtanShifted.hi) = N3.frac (1501458299615589356066776686457268903996520055330631019432199083441441997046824066409954984238311571081611733869510167446210723350430397192631056229623338583126460427607426901) (((477313995361328125 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (((477313995361328125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt42 : (((477313995361328125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt43 : ((314159265358979323847 : Int) * ((477313995361328125 * 2 ^ 520 : Nat) : Int) - (1072027586878531359655516728242056348223837774548174783839442265835684623067543603071390349742229837164075335029026665019848498657200156843856517229163259269773406030208386901 : Int) * 200000000000000000000) * (((477313995361328125 * 2 ^ 520 : Nat) : Int) : Int) = (1501458299617079410349671445961470242020251656438350345026511250514828941477549628311559774827704788852484140154558142845669285876465961723522245841855590497840873024766916779 : Int) * 200000000000000000000 * ((477313995361328125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS003G016082E2AtanShifted.lo) = N3.frac (1501458299617079410349671445961470242020251656438350345026511250514828941477549628311559774827704788852484140154558142845669285876465961723522245841855590497840873024766916779) (((477313995361328125 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS003G016082E2AtanPositive.lo = N3.frac (1501458299615589356066776686457268903996520055330631019432199083441441997046824066409954984238311571081611733869510167446210723350430397192631056229623338583126460427607426901) (((477313995361328125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_eadadebab0b6b191
  have hBridge46 : q11EdgeS003G016082E2AtanPositive.hi = N3.frac (1501458299617079410349671445961470242020251656438350345026511250514828941477549628311559774827704788852484140154558142845669285876465961723522245841855590497840873024766916779) (((477313995361328125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_7d48935830c367ce
  have hInt47 : (((477313995361328125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt48 : (((477313995361328125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt49 : (1501458299615589356066776686457268903996520055330631019432199083441441997046824066409954984238311571081611733869510167446210723350430397192631056229623338583126460427607426901 : Int) * ((477313995361328125 * 2 ^ 520 : Nat) : Int) = (1501458299615589356066776686457268903996520055330631019432199083441441997046824066409954984238311571081611733869510167446210723350430397192631056229623338583126460427607426901 : Int) * ((477313995361328125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS003G016082E2AtanShifted.hi) = q11EdgeS003G016082E2AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((477313995361328125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt52 : (((477313995361328125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt53 : (1501458299617079410349671445961470242020251656438350345026511250514828941477549628311559774827704788852484140154558142845669285876465961723522245841855590497840873024766916779 : Int) * ((477313995361328125 * 2 ^ 520 : Nat) : Int) = (1501458299617079410349671445961470242020251656438350345026511250514828941477549628311559774827704788852484140154558142845669285876465961723522245841855590497840873024766916779 : Int) * ((477313995361328125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS003G016082E2AtanShifted.lo) = q11EdgeS003G016082E2AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS003G016082E2AtanValue_exact : atanI q11EdgeS003G016082E2AtanArgument = q11EdgeS003G016082E2AtanValue := by
  refine q11AtanI082_exact q11EdgeS003G016082E2AtanArgument q11EdgeS003G016082E2AtanMagnitude q11EdgeS003G016082E2AtanPositive q11EdgeS003G016082E2AtanValue
    q11EdgeS003G016082E2AtanMagnitude_exact q11EdgeS003G016082E2AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G016082E2AtanArgument = N3.frac (29129616295547374889) (22344647806250000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (22344647806250000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 22344647806249999999 rfl
  have hInt7 : (0 : Int) * 22344647806250000000 ≤ (29129616295547374889 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 29129616295547374889 rfl
  have hBridge8 : (0 : Rat) ≤ q11EdgeS003G016082E2AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS003G016082E2AtanPositive.lo = N3.frac (1501458299615589356066776686457268903996520055330631019432199083441441997046824066409954984238311571081611733869510167446210723350430397192631056229623338583126460427607426901) (((477313995361328125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_eadadebab0b6b191
  have hBridge10 : q11EdgeS003G016082E2AtanPositive.hi = N3.frac (1501458299617079410349671445961470242020251656438350345026511250514828941477549628311559774827704788852484140154558142845669285876465961723522245841855590497840873024766916779) (((477313995361328125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_7d48935830c367ce
  have hInt11 : 0 < ((477313995361328125 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 477313995361328125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt12 : (1007653430319 : Int) * ((477313995361328125 * 2 ^ 520 : Nat) : Int) ≤ (1501458299615589356066776686457268903996520055330631019432199083441441997046824066409954984238311571081611733869510167446210723350430397192631056229623338583126460427607426901 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 439474430922158588628749499621344913533899799972028132380954227208002659872887901983609813013979271222380066818894444929505883081330152032115027417142520015890961025441202176 rfl
  have hInt13 : (1501458299615589356066776686457268903996520055330631019432199083441441997046824066409954984238311571081611733869510167446210723350430397192631056229623338583126460427607426901 : Int) * 1099511627776 < ((1007653430319 : Int)+1) * ((477313995361328125 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 1198857568329860417312851943640868462150529544072525794755433102524112305227651712735466868195135759431638718586949370610607353819885487191075900641340167984109038974558797823 rfl
  have hBridge14 : (rdn q11EdgeS003G016082E2AtanPositive.lo) = N3.frac (1007653430319) 1099511627776 := root129_rdn_cert (1007653430319 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((477313995361328125 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 477313995361328125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt16 : ((1007653430321 : Int)-1) * ((477313995361328125 * 2 ^ 520 : Nat) : Int) < (1501458299617079410349671445961470242020251656438350345026511250514828941477549628311559774827704788852484140154558142845669285876465961723522245841855590497840873024766916779 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 439474441730356998451607937669467189528670859062583631186316218009807929938081534847876443191233874643473763124938541451830583607376239291469643072396352886401430671016853503 rfl
  have hInt17 : (1501458299617079410349671445961470242020251656438350345026511250514828941477549628311559774827704788852484140154558142845669285876465961723522245841855590497840873024766916779 : Int) * 1099511627776 ≤ (1007653430321 : Int) * ((477313995361328125 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 1198857557521662007489993505592746186155758484981970295950071111722307035162458079871200238017881156010545022280905274088282653293839399931721284986086335113598569328983146496 rfl
  have hBridge18 : (rup q11EdgeS003G016082E2AtanPositive.hi) = N3.frac (1007653430321) 1099511627776 := root129_rup_cert (1007653430321 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS003G016082E2AtanValue.lo = N3.frac (1007653430319) (1099511627776) := rfl
  have hBridge20 : q11EdgeS003G016082E2AtanValue.hi = N3.frac (1007653430321) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1007653430319 : Int) * 1099511627776 = (1007653430319 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn q11EdgeS003G016082E2AtanPositive.lo) = q11EdgeS003G016082E2AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1007653430321 : Int) * 1099511627776 = (1007653430321 : Int) * 1099511627776 := rfl
  have hBridge28 : (rup q11EdgeS003G016082E2AtanPositive.hi) = q11EdgeS003G016082E2AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS003G016082E2 : EV := ⟨⟨((-430984650023 : Rat) / 1099511627776), ((-430984650021 : Rat) / 1099511627776)⟩, ⟨((-847357983417 : Rat) / 1099511627776), ((-105919747927 : Rat) / 137438953472)⟩, ⟨((1007653430319 : Rat) / 1099511627776), ((1007653430321 : Rat) / 1099511627776)⟩⟩
theorem q11EdgeS003G016082E2AtU_exact : edge q11EdgeS003G016082E2U q11EdgeS003G016082Y = q11EdgeS003G016082E2 := by
  refine q11Edge082_exact q11EdgeS003G016082E2U q11EdgeS003G016082Y q11EdgeS003G016082E2LogArgument q11EdgeS003G016082E2AtanArgument q11EdgeS003G016082E2LogValue q11EdgeS003G016082E2AtanValue q11EdgeS003G016082E2
    q11EdgeS003G016082E2LogArgument_exact q11EdgeS003G016082E2AtanArgument_exact q11EdgeS003G016082E2LogValue_exact q11EdgeS003G016082E2AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G016082E2U = N3.frac (29129616295547374889) (79343669753721805000) := rfl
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
  have hInt18 : (0 : Int) * 79343669753721805000 ≤ (29129616295547374889 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 29129616295547374889 rfl
  have hBridge19 : (0 : Rat) ≤ q11EdgeS003G016082E2U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt21 : 0 < (15868733950744361 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 15868733950744360 rfl
  have hInt22 : (0 : Int) * 15868733950744361 ≤ (4468929561250000 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 4468929561250000 rfl
  have hBridge23 : (0 : Rat) ≤ q11EdgeS003G016082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS003G016082E2LogValue.lo = N3.frac (-847357983417) (549755813888) := rfl
  have hBridge25 : q11EdgeS003G016082E2LogValue.hi = N3.frac (-105919747927) (68719476736) := rfl
  have hInt26 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) * (-847357983417 : Int) * (1099511627776 : Int) = (-847357983417 : Int) * 2 * 549755813888 := rfl
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS003G016082E2LogValue.lo) = N3.frac (-847357983417) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1 : Int) * (-105919747927 : Int) * (137438953472 : Int) = (-105919747927 : Int) * 2 * 68719476736 := rfl
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS003G016082E2LogValue.hi) = N3.frac (-105919747927) (137438953472) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS003G016082E2AtanValue.lo = N3.frac (1007653430319) (1099511627776) := rfl
  have hBridge37 : q11EdgeS003G016082E2AtanValue.hi = N3.frac (1007653430321) (1099511627776) := rfl
  have hInt38 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : ((-847357983417 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (-1946869611193 : Int) * 1099511627776 * 1 := rfl
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G016082E2LogValue.lo) - (1 : Rat)) = N3.frac (-1946869611193) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (79343669753721805000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt44 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (87239287484636038849814855680000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (29129616295547374889 : Int) * (-1946869611193 : Int) * (87239287484636038849814855680000 : Int) = (-56711564751513594727259241532577 : Int) * 79343669753721805000 * 1099511627776 := rfl
  have hBridge47 : (q11EdgeS003G016082E2U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G016082E2LogValue.lo) - (1 : Rat))) = N3.frac (-56711564751513594727259241532577) (87239287484636038849814855680000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (15868733950744361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt50 : (1090491093557950485622685696 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (4468929561250000 : Int) * (1007653430319 : Int) * (1090491093557950485622685696 : Int) = (281445762640471632346171875 : Int) * 15868733950744361 * 1099511627776 := rfl
  have hBridge52 : (q11EdgeS003G016082Y * q11EdgeS003G016082E2AtanValue.lo) = N3.frac (281445762640471632346171875) (1090491093557950485622685696) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (87239287484636038849814855680000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (1090491093557950485622685696 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt55 : (87239287484636038849814855680000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt56 : ((-56711564751513594727259241532577 : Int) * 1090491093557950485622685696 + (281445762640471632346171875 : Int) * 87239287484636038849814855680000) * (87239287484636038849814855680000 : Int) = (-34195903740275864139565491532577 : Int) * 87239287484636038849814855680000 * 1090491093557950485622685696 := rfl
  have hBridge57 : ((q11EdgeS003G016082E2U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G016082E2LogValue.lo) - (1 : Rat))) + (q11EdgeS003G016082Y * q11EdgeS003G016082E2AtanValue.lo)) = N3.frac (-34195903740275864139565491532577) (87239287484636038849814855680000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt59 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt60 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt61 : ((-105919747927 : Int) * 1 - (1 : Int) * 137438953472) * (137438953472 : Int) = (-243358701399 : Int) * 137438953472 * 1 := rfl
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G016082E2LogValue.hi) - (1 : Rat)) = N3.frac (-243358701399) (137438953472) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (79343669753721805000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt64 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt65 : (10904910935579504856226856960000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt66 : (29129616295547374889 : Int) * (-243358701399 : Int) * (10904910935579504856226856960000 : Int) = (-7088945593935558138870461769711 : Int) * 79343669753721805000 * 137438953472 := rfl
  have hBridge67 : (q11EdgeS003G016082E2U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G016082E2LogValue.hi) - (1 : Rat))) = N3.frac (-7088945593935558138870461769711) (10904910935579504856226856960000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (15868733950744361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : (1090491093557950485622685696 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt71 : (4468929561250000 : Int) * (1007653430321 : Int) * (1090491093557950485622685696 : Int) = (281445762641030248541328125 : Int) * 15868733950744361 * 1099511627776 := rfl
  have hBridge72 : (q11EdgeS003G016082Y * q11EdgeS003G016082E2AtanValue.hi) = N3.frac (281445762641030248541328125) (1090491093557950485622685696) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (10904910935579504856226856960000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (1090491093557950485622685696 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (10904910935579504856226856960000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : ((-7088945593935558138870461769711 : Int) * 1090491093557950485622685696 + (281445762641030248541328125 : Int) * 10904910935579504856226856960000) * (10904910935579504856226856960000 : Int) = (-4274487967525255653457180519711 : Int) * 10904910935579504856226856960000 * 1090491093557950485622685696 := rfl
  have hBridge77 : ((q11EdgeS003G016082E2U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G016082E2LogValue.hi) - (1 : Rat))) + (q11EdgeS003G016082Y * q11EdgeS003G016082E2AtanValue.hi)) = N3.frac (-4274487967525255653457180519711) (10904910935579504856226856960000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (87239287484636038849814855680000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt79 : (-430984650023 : Int) * 87239287484636038849814855680000 ≤ (-34195903740275864139565491532577 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 79625081841807793249771478581248 rfl
  have hInt80 : (-34195903740275864139565491532577 : Int) * 1099511627776 < ((-430984650023 : Int)+1) * 87239287484636038849814855680000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7614205642828245600043377098751 rfl
  have hBridge81 : (rdn ((q11EdgeS003G016082E2U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G016082E2LogValue.lo) - (1 : Rat))) + (q11EdgeS003G016082Y * q11EdgeS003G016082E2AtanValue.lo))) = N3.frac (-430984650023) 1099511627776 := root129_rdn_cert (-430984650023 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (10904910935579504856226856960000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt83 : ((-430984650021 : Int)-1) * 10904910935579504856226856960000 < (-4274487967525255653457180519711 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 9193818293730259199735590027263 rfl
  have hInt84 : (-4274487967525255653457180519711 : Int) * 1099511627776 ≤ (-430984650021 : Int) * 10904910935579504856226856960000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1711092641849245656491266932736 rfl
  have hBridge85 : (rup ((q11EdgeS003G016082E2U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G016082E2LogValue.hi) - (1 : Rat))) + (q11EdgeS003G016082Y * q11EdgeS003G016082E2AtanValue.hi))) = N3.frac (-430984650021) 1099511627776 := root129_rup_cert (-430984650021 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS003G016082E2.g.lo = N3.frac (-430984650023) (1099511627776) := rfl
  have hInt87 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (-430984650023 : Int) * 1099511627776 = (-430984650023 : Int) * 1099511627776 := rfl
  have hBridge90 : (rdn ((q11EdgeS003G016082E2U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G016082E2LogValue.lo) - (1 : Rat))) + (q11EdgeS003G016082Y * q11EdgeS003G016082E2AtanValue.lo))) = q11EdgeS003G016082E2.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS003G016082E2.g.hi = N3.frac (-430984650021) (1099511627776) := rfl
  have hInt92 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (-430984650021 : Int) * 1099511627776 = (-430984650021 : Int) * 1099511627776 := rfl
  have hBridge95 : (rup ((q11EdgeS003G016082E2U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G016082E2LogValue.hi) - (1 : Rat))) + (q11EdgeS003G016082Y * q11EdgeS003G016082E2AtanValue.hi))) = q11EdgeS003G016082E2.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS003G016082E2.l.lo = N3.frac (-847357983417) (1099511627776) := rfl
  have hInt97 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (-847357983417 : Int) * 1099511627776 = (-847357983417 : Int) * 1099511627776 := rfl
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS003G016082E2LogValue.lo) = q11EdgeS003G016082E2.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS003G016082E2.l.hi = N3.frac (-105919747927) (137438953472) := rfl
  have hInt102 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (-105919747927 : Int) * 137438953472 = (-105919747927 : Int) * 137438953472 := rfl
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS003G016082E2LogValue.hi) = q11EdgeS003G016082E2.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS003G016082E2.a.lo = N3.frac (1007653430319) (1099511627776) := rfl
  have hInt107 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (1007653430319 : Int) * 1099511627776 = (1007653430319 : Int) * 1099511627776 := rfl
  have hBridge110 : q11EdgeS003G016082E2AtanValue.lo = q11EdgeS003G016082E2.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS003G016082E2.a.hi = N3.frac (1007653430321) (1099511627776) := rfl
  have hInt112 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt113 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt114 : (1007653430321 : Int) * 1099511627776 = (1007653430321 : Int) * 1099511627776 := rfl
  have hBridge115 : q11EdgeS003G016082E2AtanValue.hi = q11EdgeS003G016082E2.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS003G016082E2_exact : edge (q11EdgeS003G016082X - 2) q11EdgeS003G016082Y = q11EdgeS003G016082E2 := by
  rw [q11EdgeS003G016082E2U_exact]
  exact q11EdgeS003G016082E2AtU_exact

end Li2Lean.P0.Q11Data
end
