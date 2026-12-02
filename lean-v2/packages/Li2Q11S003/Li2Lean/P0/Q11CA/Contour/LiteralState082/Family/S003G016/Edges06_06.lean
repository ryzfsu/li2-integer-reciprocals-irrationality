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
def q11EdgeS003G016082P06U : Rat := ((108473286049269179889 : Rat) / 79343669753721805000)
def q11EdgeS003G016082P06LogArgument : Rat := ((12265737071911928622136405094934642052321 : Rat) / 6295417929987668396101649332458025000000)
def q11EdgeS003G016082P06AtanArgument : Rat := ((108473286049269179889 : Rat) / 22344647806250000000)
theorem q11EdgeS003G016082P06U_exact : q11EdgeS003G016082X - pinnedEdge 6 = q11EdgeS003G016082P06U := by
  have hBridge1 : q11EdgeS003G016082X = N3.frac (187816955802990984889) (79343669753721805000) := rfl
  have hBridge2 : pinnedEdge 6 = N3.frac (32) (32) := by simp only [pinnedEdge, pinnedEdge32Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (79343669753721805000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (32 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (79343669753721805000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((187816955802990984889 : Int) * 32 - (32 : Int) * 79343669753721805000) * (79343669753721805000 : Int) = (108473286049269179889 : Int) * 79343669753721805000 * 32 := rfl
  have hBridge7 : (q11EdgeS003G016082X - pinnedEdge 6) = N3.frac (108473286049269179889) (79343669753721805000) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS003G016082P06U = N3.frac (108473286049269179889) (79343669753721805000) := rfl
  have hInt9 : (79343669753721805000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (79343669753721805000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (108473286049269179889 : Int) * 79343669753721805000 = (108473286049269179889 : Int) * 79343669753721805000 := rfl
  have hBridge12 : (q11EdgeS003G016082X - pinnedEdge 6) = q11EdgeS003G016082P06U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS003G016082P06LogArgument_exact : q11EdgeS003G016082P06U ^ 2 + q11EdgeS003G016082Y ^ 2 = q11EdgeS003G016082P06LogArgument := by
  have hBridge1 : q11EdgeS003G016082P06U = N3.frac (108473286049269179889) (79343669753721805000) := rfl
  have hInt2 : (79343669753721805000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (79343669753721805000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (6295417929987668396101649332458025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (108473286049269179889 : Int) * (108473286049269179889 : Int) * (6295417929987668396101649332458025000000 : Int) = (11766453786326575684597342594934642052321 : Int) * 79343669753721805000 * 79343669753721805000 := rfl
  have hBridge6 : (q11EdgeS003G016082P06U * q11EdgeS003G016082P06U) = N3.frac (11766453786326575684597342594934642052321) (6295417929987668396101649332458025000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G016082P06U ^ 2) = (q11EdgeS003G016082P06U * q11EdgeS003G016082P06U) := pow_two q11EdgeS003G016082P06U
  have hBridge8 : (q11EdgeS003G016082P06U ^ 2) = N3.frac (11766453786326575684597342594934642052321) (6295417929987668396101649332458025000000) := hBridge7.trans hBridge6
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
  have hInt20 : ((11766453786326575684597342594934642052321 : Int) * 251816717199506735844065973298321 + (19971331423414117501562500000000 : Int) * 6295417929987668396101649332458025000000) * (6295417929987668396101649332458025000000 : Int) = (12265737071911928622136405094934642052321 : Int) * 6295417929987668396101649332458025000000 * 251816717199506735844065973298321 := rfl
  have hBridge21 : ((q11EdgeS003G016082P06U ^ 2) + (q11EdgeS003G016082Y ^ 2)) = N3.frac (12265737071911928622136405094934642052321) (6295417929987668396101649332458025000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS003G016082P06LogArgument = N3.frac (12265737071911928622136405094934642052321) (6295417929987668396101649332458025000000) := rfl
  have hInt23 : (6295417929987668396101649332458025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (6295417929987668396101649332458025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (12265737071911928622136405094934642052321 : Int) * 6295417929987668396101649332458025000000 = (12265737071911928622136405094934642052321 : Int) * 6295417929987668396101649332458025000000 := rfl
  have hBridge26 : ((q11EdgeS003G016082P06U ^ 2) + (q11EdgeS003G016082Y ^ 2)) = q11EdgeS003G016082P06LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS003G016082P06AtanArgument_exact : q11EdgeS003G016082P06U / q11EdgeS003G016082Y = q11EdgeS003G016082P06AtanArgument := by
  have hBridge1 : q11EdgeS003G016082P06U = N3.frac (108473286049269179889) (79343669753721805000) := rfl
  have hBridge2 : q11EdgeS003G016082Y = N3.frac (4468929561250000) (15868733950744361) := rfl
  have hInt3 : (79343669753721805000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (15868733950744361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (22344647806250000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4468929561250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (108473286049269179889 : Int) * 15868733950744361 * (22344647806250000000 : Int) = (108473286049269179889 : Int) * 79343669753721805000 * (4468929561250000 : Int) := rfl
  have hBridge8 : (q11EdgeS003G016082P06U / q11EdgeS003G016082Y) = N3.frac (108473286049269179889) (22344647806250000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS003G016082P06AtanArgument = N3.frac (108473286049269179889) (22344647806250000000) := rfl
  have hInt10 : (22344647806250000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (22344647806250000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (108473286049269179889 : Int) * 22344647806250000000 = (108473286049269179889 : Int) * 22344647806250000000 := rfl
  have hBridge13 : (q11EdgeS003G016082P06U / q11EdgeS003G016082Y) = q11EdgeS003G016082P06AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS003G016082P06LogK : Int := 1
def q11EdgeS003G016082P06LogDown : Rat := ((1071121940099 : Rat) / 1099511627776)
def q11EdgeS003G016082P06LogUp : Rat := ((267780485025 : Rat) / 274877906944)
def q11EdgeS003G016082P06LogY : Rat := ((-28389687677 : Rat) / 2170633567875)
theorem q11EdgeS003G016082P06LogK_exact : logRed q11EdgeS003G016082P06LogArgument = q11EdgeS003G016082P06LogK := by
  have hBridge1 : q11EdgeS003G016082P06LogArgument = N3.frac (12265737071911928622136405094934642052321) (6295417929987668396101649332458025000000) := rfl
  have hInt2 : (6295417929987668396101649332458025000000 : Nat) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.natNe0 _ rfl
  have hInt3 : (1836392901922338873645292698748183722081 : Int) * 12265737071911928622136405094934642052321 + (-3577953480802327009183732439496986715701 : Int) * 6295417929987668396101649332458025000000 = 1 := rfl
  have hBridge4 : q11EdgeS003G016082P06LogArgument.num = (12265737071911928622136405094934642052321 : Int) ∧ q11EdgeS003G016082P06LogArgument.den = (6295417929987668396101649332458025000000 : Nat) := N3.canonical hInt2 (1836392901922338873645292698748183722081) (-3577953480802327009183732439496986715701) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 133 ≤ 12265737071911928622136405094934642052321 := Nat.le_of_ble_eq_true rfl
  have hInt6 : (12265737071911928622136405094934642052321 : Nat) < 2 ^ (133 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge7 : Nat.log2 12265737071911928622136405094934642052321 = 133 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 132 ≤ 6295417929987668396101649332458025000000 := Nat.le_of_ble_eq_true rfl
  have hInt9 : (6295417929987668396101649332458025000000 : Nat) < 2 ^ (132 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge10 : Nat.log2 6295417929987668396101649332458025000000 = 132 := N3.log2 hInt8 hInt9
  have hBridge11 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt12 : 0 ≤ (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1 rfl
  have hInt13 : ((2 : Int) ^ 1) = 2 := rfl
  have hBridge14 : pow2z (1 : Int) = (2 : Rat) := by rw [root129_pow2z_nonneg _ hInt12]; exact_mod_cast hInt13
  have hBridge15 : pow2z (1 : Int) = (2 : Rat) := hBridge14
  have hBridge16 : pow2z (1 : Int) = N3.frac (2) (1) := hBridge15.trans hBridge11
  have hInt17 : (6295417929987668396101649332458025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (12590835859975336792203298664916050000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (12265737071911928622136405094934642052321 : Int) * 1 * (12590835859975336792203298664916050000000 : Int) = (12265737071911928622136405094934642052321 : Int) * 6295417929987668396101649332458025000000 * (2 : Int) := rfl
  have hBridge22 : (q11EdgeS003G016082P06LogArgument / pow2z (1 : Int)) = N3.frac (12265737071911928622136405094934642052321) (12590835859975336792203298664916050000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt39 : 0 < (12590835859975336792203298664916050000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 12590835859975336792203298664916049999999 rfl
  have hInt40 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt41 : (12265737071911928622136405094934642052321 : Int) * 3 ≤ (4 : Int) * 12590835859975336792203298664916050000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 13566132224165561302403979374860273843037 rfl
  have hBridge42 : (q11EdgeS003G016082P06LogArgument / pow2z (1 : Int)) ≤ ((4 : Rat) / (3 : Rat)) := by simpa only [hBridge22, hBridge30] using N3.le hInt39 hInt40 hInt41
  have hInt43 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt44 : 0 < (12590835859975336792203298664916050000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 12590835859975336792203298664916049999999 rfl
  have hInt45 : (2 : Int) * 12590835859975336792203298664916050000000 ≤ (12265737071911928622136405094934642052321 : Int) * 3 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 11615539495785112282002617954971826156963 rfl
  have hBridge46 : ((2 : Rat) / (3 : Rat)) ≤ (q11EdgeS003G016082P06LogArgument / pow2z (1 : Int)) := by simpa only [hBridge38, hBridge22] using N3.le hInt43 hInt44 hInt45
  have hInt47 : (133 : Int) - 132 = 1 := rfl
  have he : (Nat.log2 q11EdgeS003G016082P06LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS003G016082P06LogArgument.den : Int) = 1 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 12265737071911928622136405094934642052321 : Int) - (Nat.log2 6295417929987668396101649332458025000000 : Int)) = 1
    rw [hBridge7, hBridge10]
    exact hInt47
  exact root129_logRed_middle q11EdgeS003G016082P06LogArgument (1) he hBridge42 hBridge46
theorem q11EdgeS003G016082P06LogDown_exact : rdn (q11EdgeS003G016082P06LogArgument / pow2z q11EdgeS003G016082P06LogK) = q11EdgeS003G016082P06LogDown := by
  have hBridge1 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt2 : 0 ≤ (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1 rfl
  have hInt3 : ((2 : Int) ^ 1) = 2 := rfl
  have hBridge4 : pow2z (1 : Int) = (2 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (1 : Int) = (2 : Rat) := hBridge4
  have hBridge6 : pow2z (1 : Int) = N3.frac (2) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS003G016082P06LogK = pow2z (1 : Int) := by simp only [q11EdgeS003G016082P06LogK]
  have hBridge8 : pow2z q11EdgeS003G016082P06LogK = N3.frac (2) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G016082P06LogArgument = N3.frac (12265737071911928622136405094934642052321) (6295417929987668396101649332458025000000) := rfl
  have hInt10 : (6295417929987668396101649332458025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (12590835859975336792203298664916050000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (12265737071911928622136405094934642052321 : Int) * 1 * (12590835859975336792203298664916050000000 : Int) = (12265737071911928622136405094934642052321 : Int) * 6295417929987668396101649332458025000000 * (2 : Int) := rfl
  have hBridge15 : (q11EdgeS003G016082P06LogArgument / pow2z q11EdgeS003G016082P06LogK) = N3.frac (12265737071911928622136405094934642052321) (12590835859975336792203298664916050000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (12590835859975336792203298664916050000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : (1071121940099 : Int) * 12590835859975336792203298664916050000000 ≤ (12265737071911928622136405094934642052321 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 5468760680991109848112114315675118868096 rfl
  have hInt18 : (12265737071911928622136405094934642052321 : Int) * 1099511627776 < ((1071121940099 : Int)+1) * 12590835859975336792203298664916050000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7122075178984226944091184349240931131903 rfl
  have hBridge19 : (rdn (q11EdgeS003G016082P06LogArgument / pow2z q11EdgeS003G016082P06LogK)) = N3.frac (1071121940099) 1099511627776 := root129_rdn_cert (1071121940099 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS003G016082P06LogDown = N3.frac (1071121940099) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1071121940099 : Int) * 1099511627776 = (1071121940099 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn (q11EdgeS003G016082P06LogArgument / pow2z q11EdgeS003G016082P06LogK)) = q11EdgeS003G016082P06LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS003G016082P06LogUp_exact : rup (q11EdgeS003G016082P06LogArgument / pow2z q11EdgeS003G016082P06LogK) = q11EdgeS003G016082P06LogUp := by
  have hBridge1 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt2 : 0 ≤ (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1 rfl
  have hInt3 : ((2 : Int) ^ 1) = 2 := rfl
  have hBridge4 : pow2z (1 : Int) = (2 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (1 : Int) = (2 : Rat) := hBridge4
  have hBridge6 : pow2z (1 : Int) = N3.frac (2) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS003G016082P06LogK = pow2z (1 : Int) := by simp only [q11EdgeS003G016082P06LogK]
  have hBridge8 : pow2z q11EdgeS003G016082P06LogK = N3.frac (2) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G016082P06LogArgument = N3.frac (12265737071911928622136405094934642052321) (6295417929987668396101649332458025000000) := rfl
  have hInt10 : (6295417929987668396101649332458025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (12590835859975336792203298664916050000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (12265737071911928622136405094934642052321 : Int) * 1 * (12590835859975336792203298664916050000000 : Int) = (12265737071911928622136405094934642052321 : Int) * 6295417929987668396101649332458025000000 * (2 : Int) := rfl
  have hBridge15 : (q11EdgeS003G016082P06LogArgument / pow2z q11EdgeS003G016082P06LogK) = N3.frac (12265737071911928622136405094934642052321) (12590835859975336792203298664916050000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (12590835859975336792203298664916050000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : ((1071121940100 : Int)-1) * 12590835859975336792203298664916050000000 < (12265737071911928622136405094934642052321 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 5468760680991109848112114315675118868095 rfl
  have hInt18 : (12265737071911928622136405094934642052321 : Int) * 1099511627776 ≤ (1071121940100 : Int) * 12590835859975336792203298664916050000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 7122075178984226944091184349240931131904 rfl
  have hBridge19 : (rup (q11EdgeS003G016082P06LogArgument / pow2z q11EdgeS003G016082P06LogK)) = N3.frac (1071121940100) 1099511627776 := root129_rup_cert (1071121940100 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS003G016082P06LogUp = N3.frac (267780485025) (274877906944) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1071121940100 : Int) * 274877906944 = (267780485025 : Int) * 1099511627776 := rfl
  have hBridge24 : (rup (q11EdgeS003G016082P06LogArgument / pow2z q11EdgeS003G016082P06LogK)) = q11EdgeS003G016082P06LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS003G016082P06LogY_exact : logCoordinate q11EdgeS003G016082P06LogDown = q11EdgeS003G016082P06LogY := by
  have hBridge1 : q11EdgeS003G016082P06LogDown = N3.frac (1071121940099) (1099511627776) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((1071121940099 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (-28389687677 : Int) * 1099511627776 * 1 := rfl
  have hBridge7 : (q11EdgeS003G016082P06LogDown - (1 : Rat)) = N3.frac (-28389687677) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : ((1071121940099 : Int) * 1 + (1 : Int) * 1099511627776) * (1099511627776 : Int) = (2170633567875 : Int) * 1099511627776 * 1 := rfl
  have hBridge13 : (q11EdgeS003G016082P06LogDown + (1 : Rat)) = N3.frac (2170633567875) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (2170633567875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (2170633567875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (-28389687677 : Int) * 1099511627776 * (2170633567875 : Int) = (-28389687677 : Int) * 1099511627776 * (2170633567875 : Int) := rfl
  have hBridge19 : ((q11EdgeS003G016082P06LogDown - (1 : Rat)) / (q11EdgeS003G016082P06LogDown + (1 : Rat))) = N3.frac (-28389687677) (2170633567875) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS003G016082P06LogDown = ((q11EdgeS003G016082P06LogDown - (1 : Rat)) / (q11EdgeS003G016082P06LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS003G016082P06LogDown = N3.frac (-28389687677) (2170633567875) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS003G016082P06LogY = N3.frac (-28389687677) (2170633567875) := rfl
  have hInt23 : (2170633567875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (2170633567875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (-28389687677 : Int) * 2170633567875 = (-28389687677 : Int) * 2170633567875 := rfl
  have hBridge26 : logCoordinate q11EdgeS003G016082P06LogDown = q11EdgeS003G016082P06LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS003G016082P06LogH0 : Rat := ((19867267072916973073498468264939352320481236954618275298385316005089955323596852111977062299360796107136957247466531194701852 : Rat) / 19866134190367655225727835953988841386664396189571295834970319652850464061153822100615449294784696480070240795612335205078125)
def q11EdgeS003G016082P06LogH1 : Rat := ((1405606178744115049674742877912721652110160333453475997776536506136070462607430531539990078213475063 : Rat) / 4216385730650314958756207411537970951774389466424743267386199601786569934584242418587207794189453125)
def q11EdgeS003G016082P06LogH2 : Rat := ((178998902890946012718410130965289050454310246229128119348132540156131215072 : Rat) / 894885157790358261943534583629212085292160499027680924343247211456298828125)
def q11EdgeS003G016082P06LogH3 : Rat := ((27136511762919639969342334085273694294746823893743 : Rat) / 189930309224806119212854088838018090750696533203125)
def q11EdgeS003G016082P06LogH4 : Rat := ((639943268088158679050356 : Rat) / 5758683438427030505796875)
def q11EdgeS003G016082P06LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS003G016082P06LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS003G016082P06LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS003G016082P06LogP1 : Rat := ((805974366397605656329 : Rat) / 4711650085985752232015625)
def q11EdgeS003G016082P06LogP2 : Rat := ((649594679290021889713649582772814857756241 : Rat) / 22199646532769546401502425968080036581250244140625)
def q11EdgeS003G016082P06LogP3 : Rat := ((523556660056031241495016061221856473243768585735178979100899289 : Rat) / 104596966494976939707685860424193620358823954431806861286873050689697265625)
def q11EdgeS003G016082P06LogP4 : Rat := ((421973247361906393787135901792657516570155038062553357718002499451323010116974450081 : Rat) / 492824306179906943231245022127814786571032535036658303980205148260767914431924438536167144775390625)
def q11EdgeS003G016082P06LogP5 : Rat := ((340099620679252628254543456897571103522154080873163997710085775634744512433445816067172156934179852212649 : Rat) / 2322015684588427234175980825790903538701033320858982630061465933450054240914083102669338229260548939228989183902740478515625)
def q11EdgeS003G016082P06LogP6 : Rat := ((274111576289026659308707531342814197957199783027931956385851951535203563864665237242423017226325109125912643547872528520705521 : Rat) / 10940525399951328511779906605326334805694110464787282626477947451035294352142514962101331430993282762600648959021832331642523058690130710601806640625)
theorem q11EdgeS003G016082P06LogH6_exact : hsum (q11EdgeS003G016082P06LogY ^ 2) 6 0 = q11EdgeS003G016082P06LogH6 := by
  have hBridge1 : q11EdgeS003G016082P06LogY = N3.frac (-28389687677) (2170633567875) := rfl
  have hInt2 : (2170633567875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2170633567875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4711650085985752232015625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-28389687677 : Int) * (-28389687677 : Int) * (4711650085985752232015625 : Int) = (805974366397605656329 : Int) * 2170633567875 * 2170633567875 := rfl
  have hBridge6 : (q11EdgeS003G016082P06LogY * q11EdgeS003G016082P06LogY) = N3.frac (805974366397605656329) (4711650085985752232015625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G016082P06LogY ^ 2) = (q11EdgeS003G016082P06LogY * q11EdgeS003G016082P06LogY) := pow_two q11EdgeS003G016082P06LogY
  have hBridge8 : (q11EdgeS003G016082P06LogY ^ 2) = N3.frac (805974366397605656329) (4711650085985752232015625) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G016082P06LogH6 = N3.frac (0) (1) := rfl
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge14 : (0 : Rat) = q11EdgeS003G016082P06LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS003G016082P06LogH5_exact : hsum (q11EdgeS003G016082P06LogY ^ 2) 5 1 = q11EdgeS003G016082P06LogH5 := by
  have hBridge1 : q11EdgeS003G016082P06LogY = N3.frac (-28389687677) (2170633567875) := rfl
  have hInt2 : (2170633567875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2170633567875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4711650085985752232015625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-28389687677 : Int) * (-28389687677 : Int) * (4711650085985752232015625 : Int) = (805974366397605656329 : Int) * 2170633567875 * 2170633567875 := rfl
  have hBridge6 : (q11EdgeS003G016082P06LogY * q11EdgeS003G016082P06LogY) = N3.frac (805974366397605656329) (4711650085985752232015625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G016082P06LogY ^ 2) = (q11EdgeS003G016082P06LogY * q11EdgeS003G016082P06LogY) := pow_two q11EdgeS003G016082P06LogY
  have hBridge8 : (q11EdgeS003G016082P06LogY ^ 2) = N3.frac (805974366397605656329) (4711650085985752232015625) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G016082P06LogH5 = N3.frac (1) (11) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G016082P06LogH6 = N3.frac (0) (1) := rfl
  have hInt19 : (4711650085985752232015625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (805974366397605656329 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 4711650085985752232015625 * 1 := rfl
  have hBridge23 : ((q11EdgeS003G016082P06LogY ^ 2) * q11EdgeS003G016082P06LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS003G016082P06LogY ^ 2) * q11EdgeS003G016082P06LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS003G016082P06LogY ^ 2) * q11EdgeS003G016082P06LogH6)) = q11EdgeS003G016082P06LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G016082P06LogY ^ 2) 5 0 q11EdgeS003G016082P06LogH6 q11EdgeS003G016082P06LogH5 q11EdgeS003G016082P06LogH6_exact hBridge32
theorem q11EdgeS003G016082P06LogH4_exact : hsum (q11EdgeS003G016082P06LogY ^ 2) 4 2 = q11EdgeS003G016082P06LogH4 := by
  have hBridge1 : q11EdgeS003G016082P06LogY = N3.frac (-28389687677) (2170633567875) := rfl
  have hInt2 : (2170633567875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2170633567875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4711650085985752232015625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-28389687677 : Int) * (-28389687677 : Int) * (4711650085985752232015625 : Int) = (805974366397605656329 : Int) * 2170633567875 * 2170633567875 := rfl
  have hBridge6 : (q11EdgeS003G016082P06LogY * q11EdgeS003G016082P06LogY) = N3.frac (805974366397605656329) (4711650085985752232015625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G016082P06LogY ^ 2) = (q11EdgeS003G016082P06LogY * q11EdgeS003G016082P06LogY) := pow_two q11EdgeS003G016082P06LogY
  have hBridge8 : (q11EdgeS003G016082P06LogY ^ 2) = N3.frac (805974366397605656329) (4711650085985752232015625) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G016082P06LogH4 = N3.frac (639943268088158679050356) (5758683438427030505796875) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G016082P06LogH5 = N3.frac (1) (11) := rfl
  have hInt19 : (4711650085985752232015625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (51828150945843274552171875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (805974366397605656329 : Int) * (1 : Int) * (51828150945843274552171875 : Int) = (805974366397605656329 : Int) * 4711650085985752232015625 * 11 := rfl
  have hBridge23 : ((q11EdgeS003G016082P06LogY ^ 2) * q11EdgeS003G016082P06LogH5) = N3.frac (805974366397605656329) (51828150945843274552171875) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (51828150945843274552171875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (5758683438427030505796875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 51828150945843274552171875 + (805974366397605656329 : Int) * 9) * (5758683438427030505796875 : Int) = (639943268088158679050356 : Int) * 9 * 51828150945843274552171875 := rfl
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS003G016082P06LogY ^ 2) * q11EdgeS003G016082P06LogH5)) = N3.frac (639943268088158679050356) (5758683438427030505796875) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (5758683438427030505796875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (5758683438427030505796875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (639943268088158679050356 : Int) * 5758683438427030505796875 = (639943268088158679050356 : Int) * 5758683438427030505796875 := rfl
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS003G016082P06LogY ^ 2) * q11EdgeS003G016082P06LogH5)) = q11EdgeS003G016082P06LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G016082P06LogY ^ 2) 4 1 q11EdgeS003G016082P06LogH5 q11EdgeS003G016082P06LogH4 q11EdgeS003G016082P06LogH5_exact hBridge32
theorem q11EdgeS003G016082P06LogH3_exact : hsum (q11EdgeS003G016082P06LogY ^ 2) 3 3 = q11EdgeS003G016082P06LogH3 := by
  have hBridge1 : q11EdgeS003G016082P06LogY = N3.frac (-28389687677) (2170633567875) := rfl
  have hInt2 : (2170633567875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2170633567875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4711650085985752232015625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-28389687677 : Int) * (-28389687677 : Int) * (4711650085985752232015625 : Int) = (805974366397605656329 : Int) * 2170633567875 * 2170633567875 := rfl
  have hBridge6 : (q11EdgeS003G016082P06LogY * q11EdgeS003G016082P06LogY) = N3.frac (805974366397605656329) (4711650085985752232015625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G016082P06LogY ^ 2) = (q11EdgeS003G016082P06LogY * q11EdgeS003G016082P06LogY) := pow_two q11EdgeS003G016082P06LogY
  have hBridge8 : (q11EdgeS003G016082P06LogY ^ 2) = N3.frac (805974366397605656329) (4711650085985752232015625) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G016082P06LogH3 = N3.frac (27136511762919639969342334085273694294746823893743) (189930309224806119212854088838018090750696533203125) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G016082P06LogH4 = N3.frac (639943268088158679050356) (5758683438427030505796875) := rfl
  have hInt19 : (4711650085985752232015625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (5758683438427030505796875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (27132901317829445601836298405431155821528076171875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (805974366397605656329 : Int) * (639943268088158679050356 : Int) * (27132901317829445601836298405431155821528076171875 : Int) = (515777870027766786576525691791210459821103124 : Int) * 4711650085985752232015625 * 5758683438427030505796875 := rfl
  have hBridge23 : ((q11EdgeS003G016082P06LogY ^ 2) * q11EdgeS003G016082P06LogH4) = N3.frac (515777870027766786576525691791210459821103124) (27132901317829445601836298405431155821528076171875) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (27132901317829445601836298405431155821528076171875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (189930309224806119212854088838018090750696533203125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 27132901317829445601836298405431155821528076171875 + (515777870027766786576525691791210459821103124 : Int) * 7) * (189930309224806119212854088838018090750696533203125 : Int) = (27136511762919639969342334085273694294746823893743 : Int) * 7 * 27132901317829445601836298405431155821528076171875 := rfl
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS003G016082P06LogY ^ 2) * q11EdgeS003G016082P06LogH4)) = N3.frac (27136511762919639969342334085273694294746823893743) (189930309224806119212854088838018090750696533203125) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (189930309224806119212854088838018090750696533203125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (189930309224806119212854088838018090750696533203125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (27136511762919639969342334085273694294746823893743 : Int) * 189930309224806119212854088838018090750696533203125 = (27136511762919639969342334085273694294746823893743 : Int) * 189930309224806119212854088838018090750696533203125 := rfl
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS003G016082P06LogY ^ 2) * q11EdgeS003G016082P06LogH4)) = q11EdgeS003G016082P06LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G016082P06LogY ^ 2) 3 2 q11EdgeS003G016082P06LogH4 q11EdgeS003G016082P06LogH3 q11EdgeS003G016082P06LogH4_exact hBridge32
theorem q11EdgeS003G016082P06LogH2_exact : hsum (q11EdgeS003G016082P06LogY ^ 2) 2 4 = q11EdgeS003G016082P06LogH2 := by
  have hBridge1 : q11EdgeS003G016082P06LogY = N3.frac (-28389687677) (2170633567875) := rfl
  have hInt2 : (2170633567875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2170633567875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4711650085985752232015625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-28389687677 : Int) * (-28389687677 : Int) * (4711650085985752232015625 : Int) = (805974366397605656329 : Int) * 2170633567875 * 2170633567875 := rfl
  have hBridge6 : (q11EdgeS003G016082P06LogY * q11EdgeS003G016082P06LogY) = N3.frac (805974366397605656329) (4711650085985752232015625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G016082P06LogY ^ 2) = (q11EdgeS003G016082P06LogY * q11EdgeS003G016082P06LogY) := pow_two q11EdgeS003G016082P06LogY
  have hBridge8 : (q11EdgeS003G016082P06LogY ^ 2) = N3.frac (805974366397605656329) (4711650085985752232015625) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G016082P06LogH2 = N3.frac (178998902890946012718410130965289050454310246229128119348132540156131215072) (894885157790358261943534583629212085292160499027680924343247211456298828125) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G016082P06LogH3 = N3.frac (27136511762919639969342334085273694294746823893743) (189930309224806119212854088838018090750696533203125) := rfl
  have hInt19 : (4711650085985752232015625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (189930309224806119212854088838018090750696533203125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (894885157790358261943534583629212085292160499027680924343247211456298828125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (805974366397605656329 : Int) * (27136511762919639969342334085273694294746823893743 : Int) * (894885157790358261943534583629212085292160499027680924343247211456298828125 : Int) = (21871332874360329703214239446633395878146423591934479483097864871449447 : Int) * 4711650085985752232015625 * 189930309224806119212854088838018090750696533203125 := rfl
  have hBridge23 : ((q11EdgeS003G016082P06LogY ^ 2) * q11EdgeS003G016082P06LogH3) = N3.frac (21871332874360329703214239446633395878146423591934479483097864871449447) (894885157790358261943534583629212085292160499027680924343247211456298828125) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (894885157790358261943534583629212085292160499027680924343247211456298828125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (894885157790358261943534583629212085292160499027680924343247211456298828125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 894885157790358261943534583629212085292160499027680924343247211456298828125 + (21871332874360329703214239446633395878146423591934479483097864871449447 : Int) * 5) * (894885157790358261943534583629212085292160499027680924343247211456298828125 : Int) = (178998902890946012718410130965289050454310246229128119348132540156131215072 : Int) * 5 * 894885157790358261943534583629212085292160499027680924343247211456298828125 := rfl
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS003G016082P06LogY ^ 2) * q11EdgeS003G016082P06LogH3)) = N3.frac (178998902890946012718410130965289050454310246229128119348132540156131215072) (894885157790358261943534583629212085292160499027680924343247211456298828125) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (894885157790358261943534583629212085292160499027680924343247211456298828125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (894885157790358261943534583629212085292160499027680924343247211456298828125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (178998902890946012718410130965289050454310246229128119348132540156131215072 : Int) * 894885157790358261943534583629212085292160499027680924343247211456298828125 = (178998902890946012718410130965289050454310246229128119348132540156131215072 : Int) * 894885157790358261943534583629212085292160499027680924343247211456298828125 := rfl
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS003G016082P06LogY ^ 2) * q11EdgeS003G016082P06LogH3)) = q11EdgeS003G016082P06LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G016082P06LogY ^ 2) 2 3 q11EdgeS003G016082P06LogH3 q11EdgeS003G016082P06LogH2 q11EdgeS003G016082P06LogH3_exact hBridge32
theorem q11EdgeS003G016082P06LogH1_exact : hsum (q11EdgeS003G016082P06LogY ^ 2) 1 5 = q11EdgeS003G016082P06LogH1 := by
  have hBridge1 : q11EdgeS003G016082P06LogY = N3.frac (-28389687677) (2170633567875) := rfl
  have hInt2 : (2170633567875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2170633567875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4711650085985752232015625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-28389687677 : Int) * (-28389687677 : Int) * (4711650085985752232015625 : Int) = (805974366397605656329 : Int) * 2170633567875 * 2170633567875 := rfl
  have hBridge6 : (q11EdgeS003G016082P06LogY * q11EdgeS003G016082P06LogY) = N3.frac (805974366397605656329) (4711650085985752232015625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G016082P06LogY ^ 2) = (q11EdgeS003G016082P06LogY * q11EdgeS003G016082P06LogY) := pow_two q11EdgeS003G016082P06LogY
  have hBridge8 : (q11EdgeS003G016082P06LogY ^ 2) = N3.frac (805974366397605656329) (4711650085985752232015625) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G016082P06LogH1 = N3.frac (1405606178744115049674742877912721652110160333453475997776536506136070462607430531539990078213475063) (4216385730650314958756207411537970951774389466424743267386199601786569934584242418587207794189453125) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G016082P06LogH2 = N3.frac (178998902890946012718410130965289050454310246229128119348132540156131215072) (894885157790358261943534583629212085292160499027680924343247211456298828125) := rfl
  have hInt19 : (4711650085985752232015625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (894885157790358261943534583629212085292160499027680924343247211456298828125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (4216385730650314958756207411537970951774389466424743267386199601786569934584242418587207794189453125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (805974366397605656329 : Int) * (178998902890946012718410130965289050454310246229128119348132540156131215072 : Int) * (4216385730650314958756207411537970951774389466424743267386199601786569934584242418587207794189453125 : Int) = (144268527343396756007074066731334852030511311894908647803305540547151079349725344254146816990688 : Int) * 4711650085985752232015625 * 894885157790358261943534583629212085292160499027680924343247211456298828125 := rfl
  have hBridge23 : ((q11EdgeS003G016082P06LogY ^ 2) * q11EdgeS003G016082P06LogH2) = N3.frac (144268527343396756007074066731334852030511311894908647803305540547151079349725344254146816990688) (4216385730650314958756207411537970951774389466424743267386199601786569934584242418587207794189453125) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (4216385730650314958756207411537970951774389466424743267386199601786569934584242418587207794189453125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (4216385730650314958756207411537970951774389466424743267386199601786569934584242418587207794189453125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 4216385730650314958756207411537970951774389466424743267386199601786569934584242418587207794189453125 + (144268527343396756007074066731334852030511311894908647803305540547151079349725344254146816990688 : Int) * 3) * (4216385730650314958756207411537970951774389466424743267386199601786569934584242418587207794189453125 : Int) = (1405606178744115049674742877912721652110160333453475997776536506136070462607430531539990078213475063 : Int) * 3 * 4216385730650314958756207411537970951774389466424743267386199601786569934584242418587207794189453125 := rfl
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS003G016082P06LogY ^ 2) * q11EdgeS003G016082P06LogH2)) = N3.frac (1405606178744115049674742877912721652110160333453475997776536506136070462607430531539990078213475063) (4216385730650314958756207411537970951774389466424743267386199601786569934584242418587207794189453125) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (4216385730650314958756207411537970951774389466424743267386199601786569934584242418587207794189453125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (4216385730650314958756207411537970951774389466424743267386199601786569934584242418587207794189453125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1405606178744115049674742877912721652110160333453475997776536506136070462607430531539990078213475063 : Int) * 4216385730650314958756207411537970951774389466424743267386199601786569934584242418587207794189453125 = (1405606178744115049674742877912721652110160333453475997776536506136070462607430531539990078213475063 : Int) * 4216385730650314958756207411537970951774389466424743267386199601786569934584242418587207794189453125 := rfl
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS003G016082P06LogY ^ 2) * q11EdgeS003G016082P06LogH2)) = q11EdgeS003G016082P06LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G016082P06LogY ^ 2) 1 4 q11EdgeS003G016082P06LogH2 q11EdgeS003G016082P06LogH1 q11EdgeS003G016082P06LogH2_exact hBridge32
theorem q11EdgeS003G016082P06LogH0_exact : hsum (q11EdgeS003G016082P06LogY ^ 2) 0 6 = q11EdgeS003G016082P06LogH0 := by
  have hBridge1 : q11EdgeS003G016082P06LogY = N3.frac (-28389687677) (2170633567875) := rfl
  have hInt2 : (2170633567875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2170633567875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4711650085985752232015625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-28389687677 : Int) * (-28389687677 : Int) * (4711650085985752232015625 : Int) = (805974366397605656329 : Int) * 2170633567875 * 2170633567875 := rfl
  have hBridge6 : (q11EdgeS003G016082P06LogY * q11EdgeS003G016082P06LogY) = N3.frac (805974366397605656329) (4711650085985752232015625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G016082P06LogY ^ 2) = (q11EdgeS003G016082P06LogY * q11EdgeS003G016082P06LogY) := pow_two q11EdgeS003G016082P06LogY
  have hBridge8 : (q11EdgeS003G016082P06LogY ^ 2) = N3.frac (805974366397605656329) (4711650085985752232015625) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G016082P06LogH0 = N3.frac (19867267072916973073498468264939352320481236954618275298385316005089955323596852111977062299360796107136957247466531194701852) (19866134190367655225727835953988841386664396189571295834970319652850464061153822100615449294784696480070240795612335205078125) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G016082P06LogH1 = N3.frac (1405606178744115049674742877912721652110160333453475997776536506136070462607430531539990078213475063) (4216385730650314958756207411537970951774389466424743267386199601786569934584242418587207794189453125) := rfl
  have hInt19 : (4711650085985752232015625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (4216385730650314958756207411537970951774389466424743267386199601786569934584242418587207794189453125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (19866134190367655225727835953988841386664396189571295834970319652850464061153822100615449294784696480070240795612335205078125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (805974366397605656329 : Int) * (1405606178744115049674742877912721652110160333453475997776536506136070462607430531539990078213475063 : Int) * (19866134190367655225727835953988841386664396189571295834970319652850464061153822100615449294784696480070240795612335205078125 : Int) = (1132882549317847770632310950510933816840765046979463414996352239491262443030011361613004576099627066716451854195989623727 : Int) * 4711650085985752232015625 * 4216385730650314958756207411537970951774389466424743267386199601786569934584242418587207794189453125 := rfl
  have hBridge23 : ((q11EdgeS003G016082P06LogY ^ 2) * q11EdgeS003G016082P06LogH1) = N3.frac (1132882549317847770632310950510933816840765046979463414996352239491262443030011361613004576099627066716451854195989623727) (19866134190367655225727835953988841386664396189571295834970319652850464061153822100615449294784696480070240795612335205078125) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (19866134190367655225727835953988841386664396189571295834970319652850464061153822100615449294784696480070240795612335205078125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (19866134190367655225727835953988841386664396189571295834970319652850464061153822100615449294784696480070240795612335205078125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 19866134190367655225727835953988841386664396189571295834970319652850464061153822100615449294784696480070240795612335205078125 + (1132882549317847770632310950510933816840765046979463414996352239491262443030011361613004576099627066716451854195989623727 : Int) * 1) * (19866134190367655225727835953988841386664396189571295834970319652850464061153822100615449294784696480070240795612335205078125 : Int) = (19867267072916973073498468264939352320481236954618275298385316005089955323596852111977062299360796107136957247466531194701852 : Int) * 1 * 19866134190367655225727835953988841386664396189571295834970319652850464061153822100615449294784696480070240795612335205078125 := rfl
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS003G016082P06LogY ^ 2) * q11EdgeS003G016082P06LogH1)) = N3.frac (19867267072916973073498468264939352320481236954618275298385316005089955323596852111977062299360796107136957247466531194701852) (19866134190367655225727835953988841386664396189571295834970319652850464061153822100615449294784696480070240795612335205078125) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (19866134190367655225727835953988841386664396189571295834970319652850464061153822100615449294784696480070240795612335205078125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (19866134190367655225727835953988841386664396189571295834970319652850464061153822100615449294784696480070240795612335205078125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (19867267072916973073498468264939352320481236954618275298385316005089955323596852111977062299360796107136957247466531194701852 : Int) * 19866134190367655225727835953988841386664396189571295834970319652850464061153822100615449294784696480070240795612335205078125 = (19867267072916973073498468264939352320481236954618275298385316005089955323596852111977062299360796107136957247466531194701852 : Int) * 19866134190367655225727835953988841386664396189571295834970319652850464061153822100615449294784696480070240795612335205078125 := rfl
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS003G016082P06LogY ^ 2) * q11EdgeS003G016082P06LogH1)) = q11EdgeS003G016082P06LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G016082P06LogY ^ 2) 0 5 q11EdgeS003G016082P06LogH1 q11EdgeS003G016082P06LogH0 q11EdgeS003G016082P06LogH1_exact hBridge32
theorem q11EdgeS003G016082P06LogP0_exact : (q11EdgeS003G016082P06LogY ^ 2) ^ (0 : Nat) = q11EdgeS003G016082P06LogP0 := by
  have hBridge1 : q11EdgeS003G016082P06LogP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS003G016082P06LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS003G016082P06LogP1_exact : (q11EdgeS003G016082P06LogY ^ 2) ^ (1 : Nat) = q11EdgeS003G016082P06LogP1 := by
  have hBridge1 : q11EdgeS003G016082P06LogP1 = N3.frac (805974366397605656329) (4711650085985752232015625) := rfl
  have hBridge2 : q11EdgeS003G016082P06LogP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS003G016082P06LogY = N3.frac (-28389687677) (2170633567875) := rfl
  have hInt4 : (2170633567875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2170633567875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4711650085985752232015625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-28389687677 : Int) * (-28389687677 : Int) * (4711650085985752232015625 : Int) = (805974366397605656329 : Int) * 2170633567875 * 2170633567875 := rfl
  have hBridge8 : (q11EdgeS003G016082P06LogY * q11EdgeS003G016082P06LogY) = N3.frac (805974366397605656329) (4711650085985752232015625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G016082P06LogY ^ 2) = (q11EdgeS003G016082P06LogY * q11EdgeS003G016082P06LogY) := pow_two q11EdgeS003G016082P06LogY
  have hBridge10 : (q11EdgeS003G016082P06LogY ^ 2) = N3.frac (805974366397605656329) (4711650085985752232015625) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4711650085985752232015625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4711650085985752232015625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) * (805974366397605656329 : Int) * (4711650085985752232015625 : Int) = (805974366397605656329 : Int) * 1 * 4711650085985752232015625 := rfl
  have hBridge15 : (q11EdgeS003G016082P06LogP0 * (q11EdgeS003G016082P06LogY ^ 2)) = N3.frac (805974366397605656329) (4711650085985752232015625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (4711650085985752232015625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (4711650085985752232015625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (805974366397605656329 : Int) * 4711650085985752232015625 = (805974366397605656329 : Int) * 4711650085985752232015625 := rfl
  have hBridge19 : (q11EdgeS003G016082P06LogP0 * (q11EdgeS003G016082P06LogY ^ 2)) = q11EdgeS003G016082P06LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G016082P06LogY ^ 2) 0 q11EdgeS003G016082P06LogP0 q11EdgeS003G016082P06LogP1 q11EdgeS003G016082P06LogP0_exact hBridge19
theorem q11EdgeS003G016082P06LogP2_exact : (q11EdgeS003G016082P06LogY ^ 2) ^ (2 : Nat) = q11EdgeS003G016082P06LogP2 := by
  have hBridge1 : q11EdgeS003G016082P06LogP2 = N3.frac (649594679290021889713649582772814857756241) (22199646532769546401502425968080036581250244140625) := rfl
  have hBridge2 : q11EdgeS003G016082P06LogP1 = N3.frac (805974366397605656329) (4711650085985752232015625) := rfl
  have hBridge3 : q11EdgeS003G016082P06LogY = N3.frac (-28389687677) (2170633567875) := rfl
  have hInt4 : (2170633567875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2170633567875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4711650085985752232015625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-28389687677 : Int) * (-28389687677 : Int) * (4711650085985752232015625 : Int) = (805974366397605656329 : Int) * 2170633567875 * 2170633567875 := rfl
  have hBridge8 : (q11EdgeS003G016082P06LogY * q11EdgeS003G016082P06LogY) = N3.frac (805974366397605656329) (4711650085985752232015625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G016082P06LogY ^ 2) = (q11EdgeS003G016082P06LogY * q11EdgeS003G016082P06LogY) := pow_two q11EdgeS003G016082P06LogY
  have hBridge10 : (q11EdgeS003G016082P06LogY ^ 2) = N3.frac (805974366397605656329) (4711650085985752232015625) := hBridge9.trans hBridge8
  have hInt11 : (4711650085985752232015625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4711650085985752232015625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (22199646532769546401502425968080036581250244140625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (805974366397605656329 : Int) * (805974366397605656329 : Int) * (22199646532769546401502425968080036581250244140625 : Int) = (649594679290021889713649582772814857756241 : Int) * 4711650085985752232015625 * 4711650085985752232015625 := rfl
  have hBridge15 : (q11EdgeS003G016082P06LogP1 * (q11EdgeS003G016082P06LogY ^ 2)) = N3.frac (649594679290021889713649582772814857756241) (22199646532769546401502425968080036581250244140625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (22199646532769546401502425968080036581250244140625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (22199646532769546401502425968080036581250244140625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (649594679290021889713649582772814857756241 : Int) * 22199646532769546401502425968080036581250244140625 = (649594679290021889713649582772814857756241 : Int) * 22199646532769546401502425968080036581250244140625 := rfl
  have hBridge19 : (q11EdgeS003G016082P06LogP1 * (q11EdgeS003G016082P06LogY ^ 2)) = q11EdgeS003G016082P06LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G016082P06LogY ^ 2) 1 q11EdgeS003G016082P06LogP1 q11EdgeS003G016082P06LogP2 q11EdgeS003G016082P06LogP1_exact hBridge19
theorem q11EdgeS003G016082P06LogP3_exact : (q11EdgeS003G016082P06LogY ^ 2) ^ (3 : Nat) = q11EdgeS003G016082P06LogP3 := by
  have hBridge1 : q11EdgeS003G016082P06LogP3 = N3.frac (523556660056031241495016061221856473243768585735178979100899289) (104596966494976939707685860424193620358823954431806861286873050689697265625) := rfl
  have hBridge2 : q11EdgeS003G016082P06LogP2 = N3.frac (649594679290021889713649582772814857756241) (22199646532769546401502425968080036581250244140625) := rfl
  have hBridge3 : q11EdgeS003G016082P06LogY = N3.frac (-28389687677) (2170633567875) := rfl
  have hInt4 : (2170633567875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2170633567875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4711650085985752232015625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-28389687677 : Int) * (-28389687677 : Int) * (4711650085985752232015625 : Int) = (805974366397605656329 : Int) * 2170633567875 * 2170633567875 := rfl
  have hBridge8 : (q11EdgeS003G016082P06LogY * q11EdgeS003G016082P06LogY) = N3.frac (805974366397605656329) (4711650085985752232015625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G016082P06LogY ^ 2) = (q11EdgeS003G016082P06LogY * q11EdgeS003G016082P06LogY) := pow_two q11EdgeS003G016082P06LogY
  have hBridge10 : (q11EdgeS003G016082P06LogY ^ 2) = N3.frac (805974366397605656329) (4711650085985752232015625) := hBridge9.trans hBridge8
  have hInt11 : (22199646532769546401502425968080036581250244140625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4711650085985752232015625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (104596966494976939707685860424193620358823954431806861286873050689697265625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (649594679290021889713649582772814857756241 : Int) * (805974366397605656329 : Int) * (104596966494976939707685860424193620358823954431806861286873050689697265625 : Int) = (523556660056031241495016061221856473243768585735178979100899289 : Int) * 22199646532769546401502425968080036581250244140625 * 4711650085985752232015625 := rfl
  have hBridge15 : (q11EdgeS003G016082P06LogP2 * (q11EdgeS003G016082P06LogY ^ 2)) = N3.frac (523556660056031241495016061221856473243768585735178979100899289) (104596966494976939707685860424193620358823954431806861286873050689697265625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (104596966494976939707685860424193620358823954431806861286873050689697265625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (104596966494976939707685860424193620358823954431806861286873050689697265625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (523556660056031241495016061221856473243768585735178979100899289 : Int) * 104596966494976939707685860424193620358823954431806861286873050689697265625 = (523556660056031241495016061221856473243768585735178979100899289 : Int) * 104596966494976939707685860424193620358823954431806861286873050689697265625 := rfl
  have hBridge19 : (q11EdgeS003G016082P06LogP2 * (q11EdgeS003G016082P06LogY ^ 2)) = q11EdgeS003G016082P06LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G016082P06LogY ^ 2) 2 q11EdgeS003G016082P06LogP2 q11EdgeS003G016082P06LogP3 q11EdgeS003G016082P06LogP2_exact hBridge19
theorem q11EdgeS003G016082P06LogP4_exact : (q11EdgeS003G016082P06LogY ^ 2) ^ (4 : Nat) = q11EdgeS003G016082P06LogP4 := by
  have hBridge1 : q11EdgeS003G016082P06LogP4 = N3.frac (421973247361906393787135901792657516570155038062553357718002499451323010116974450081) (492824306179906943231245022127814786571032535036658303980205148260767914431924438536167144775390625) := rfl
  have hBridge2 : q11EdgeS003G016082P06LogP3 = N3.frac (523556660056031241495016061221856473243768585735178979100899289) (104596966494976939707685860424193620358823954431806861286873050689697265625) := rfl
  have hBridge3 : q11EdgeS003G016082P06LogY = N3.frac (-28389687677) (2170633567875) := rfl
  have hInt4 : (2170633567875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2170633567875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4711650085985752232015625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-28389687677 : Int) * (-28389687677 : Int) * (4711650085985752232015625 : Int) = (805974366397605656329 : Int) * 2170633567875 * 2170633567875 := rfl
  have hBridge8 : (q11EdgeS003G016082P06LogY * q11EdgeS003G016082P06LogY) = N3.frac (805974366397605656329) (4711650085985752232015625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G016082P06LogY ^ 2) = (q11EdgeS003G016082P06LogY * q11EdgeS003G016082P06LogY) := pow_two q11EdgeS003G016082P06LogY
  have hBridge10 : (q11EdgeS003G016082P06LogY ^ 2) = N3.frac (805974366397605656329) (4711650085985752232015625) := hBridge9.trans hBridge8
  have hInt11 : (104596966494976939707685860424193620358823954431806861286873050689697265625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4711650085985752232015625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (492824306179906943231245022127814786571032535036658303980205148260767914431924438536167144775390625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (523556660056031241495016061221856473243768585735178979100899289 : Int) * (805974366397605656329 : Int) * (492824306179906943231245022127814786571032535036658303980205148260767914431924438536167144775390625 : Int) = (421973247361906393787135901792657516570155038062553357718002499451323010116974450081 : Int) * 104596966494976939707685860424193620358823954431806861286873050689697265625 * 4711650085985752232015625 := rfl
  have hBridge15 : (q11EdgeS003G016082P06LogP3 * (q11EdgeS003G016082P06LogY ^ 2)) = N3.frac (421973247361906393787135901792657516570155038062553357718002499451323010116974450081) (492824306179906943231245022127814786571032535036658303980205148260767914431924438536167144775390625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (492824306179906943231245022127814786571032535036658303980205148260767914431924438536167144775390625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (492824306179906943231245022127814786571032535036658303980205148260767914431924438536167144775390625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (421973247361906393787135901792657516570155038062553357718002499451323010116974450081 : Int) * 492824306179906943231245022127814786571032535036658303980205148260767914431924438536167144775390625 = (421973247361906393787135901792657516570155038062553357718002499451323010116974450081 : Int) * 492824306179906943231245022127814786571032535036658303980205148260767914431924438536167144775390625 := rfl
  have hBridge19 : (q11EdgeS003G016082P06LogP3 * (q11EdgeS003G016082P06LogY ^ 2)) = q11EdgeS003G016082P06LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G016082P06LogY ^ 2) 3 q11EdgeS003G016082P06LogP3 q11EdgeS003G016082P06LogP4 q11EdgeS003G016082P06LogP3_exact hBridge19
theorem q11EdgeS003G016082P06LogP5_exact : (q11EdgeS003G016082P06LogY ^ 2) ^ (5 : Nat) = q11EdgeS003G016082P06LogP5 := by
  have hBridge1 : q11EdgeS003G016082P06LogP5 = N3.frac (340099620679252628254543456897571103522154080873163997710085775634744512433445816067172156934179852212649) (2322015684588427234175980825790903538701033320858982630061465933450054240914083102669338229260548939228989183902740478515625) := rfl
  have hBridge2 : q11EdgeS003G016082P06LogP4 = N3.frac (421973247361906393787135901792657516570155038062553357718002499451323010116974450081) (492824306179906943231245022127814786571032535036658303980205148260767914431924438536167144775390625) := rfl
  have hBridge3 : q11EdgeS003G016082P06LogY = N3.frac (-28389687677) (2170633567875) := rfl
  have hInt4 : (2170633567875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2170633567875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4711650085985752232015625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-28389687677 : Int) * (-28389687677 : Int) * (4711650085985752232015625 : Int) = (805974366397605656329 : Int) * 2170633567875 * 2170633567875 := rfl
  have hBridge8 : (q11EdgeS003G016082P06LogY * q11EdgeS003G016082P06LogY) = N3.frac (805974366397605656329) (4711650085985752232015625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G016082P06LogY ^ 2) = (q11EdgeS003G016082P06LogY * q11EdgeS003G016082P06LogY) := pow_two q11EdgeS003G016082P06LogY
  have hBridge10 : (q11EdgeS003G016082P06LogY ^ 2) = N3.frac (805974366397605656329) (4711650085985752232015625) := hBridge9.trans hBridge8
  have hInt11 : (492824306179906943231245022127814786571032535036658303980205148260767914431924438536167144775390625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4711650085985752232015625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2322015684588427234175980825790903538701033320858982630061465933450054240914083102669338229260548939228989183902740478515625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (421973247361906393787135901792657516570155038062553357718002499451323010116974450081 : Int) * (805974366397605656329 : Int) * (2322015684588427234175980825790903538701033320858982630061465933450054240914083102669338229260548939228989183902740478515625 : Int) = (340099620679252628254543456897571103522154080873163997710085775634744512433445816067172156934179852212649 : Int) * 492824306179906943231245022127814786571032535036658303980205148260767914431924438536167144775390625 * 4711650085985752232015625 := rfl
  have hBridge15 : (q11EdgeS003G016082P06LogP4 * (q11EdgeS003G016082P06LogY ^ 2)) = N3.frac (340099620679252628254543456897571103522154080873163997710085775634744512433445816067172156934179852212649) (2322015684588427234175980825790903538701033320858982630061465933450054240914083102669338229260548939228989183902740478515625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (2322015684588427234175980825790903538701033320858982630061465933450054240914083102669338229260548939228989183902740478515625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (2322015684588427234175980825790903538701033320858982630061465933450054240914083102669338229260548939228989183902740478515625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (340099620679252628254543456897571103522154080873163997710085775634744512433445816067172156934179852212649 : Int) * 2322015684588427234175980825790903538701033320858982630061465933450054240914083102669338229260548939228989183902740478515625 = (340099620679252628254543456897571103522154080873163997710085775634744512433445816067172156934179852212649 : Int) * 2322015684588427234175980825790903538701033320858982630061465933450054240914083102669338229260548939228989183902740478515625 := rfl
  have hBridge19 : (q11EdgeS003G016082P06LogP4 * (q11EdgeS003G016082P06LogY ^ 2)) = q11EdgeS003G016082P06LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G016082P06LogY ^ 2) 4 q11EdgeS003G016082P06LogP4 q11EdgeS003G016082P06LogP5 q11EdgeS003G016082P06LogP4_exact hBridge19
theorem q11EdgeS003G016082P06LogP6_exact : (q11EdgeS003G016082P06LogY ^ 2) ^ (6 : Nat) = q11EdgeS003G016082P06LogP6 := by
  have hBridge1 : q11EdgeS003G016082P06LogP6 = N3.frac (274111576289026659308707531342814197957199783027931956385851951535203563864665237242423017226325109125912643547872528520705521) (10940525399951328511779906605326334805694110464787282626477947451035294352142514962101331430993282762600648959021832331642523058690130710601806640625) := rfl
  have hBridge2 : q11EdgeS003G016082P06LogP5 = N3.frac (340099620679252628254543456897571103522154080873163997710085775634744512433445816067172156934179852212649) (2322015684588427234175980825790903538701033320858982630061465933450054240914083102669338229260548939228989183902740478515625) := rfl
  have hBridge3 : q11EdgeS003G016082P06LogY = N3.frac (-28389687677) (2170633567875) := rfl
  have hInt4 : (2170633567875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2170633567875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4711650085985752232015625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-28389687677 : Int) * (-28389687677 : Int) * (4711650085985752232015625 : Int) = (805974366397605656329 : Int) * 2170633567875 * 2170633567875 := rfl
  have hBridge8 : (q11EdgeS003G016082P06LogY * q11EdgeS003G016082P06LogY) = N3.frac (805974366397605656329) (4711650085985752232015625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G016082P06LogY ^ 2) = (q11EdgeS003G016082P06LogY * q11EdgeS003G016082P06LogY) := pow_two q11EdgeS003G016082P06LogY
  have hBridge10 : (q11EdgeS003G016082P06LogY ^ 2) = N3.frac (805974366397605656329) (4711650085985752232015625) := hBridge9.trans hBridge8
  have hInt11 : (2322015684588427234175980825790903538701033320858982630061465933450054240914083102669338229260548939228989183902740478515625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4711650085985752232015625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (10940525399951328511779906605326334805694110464787282626477947451035294352142514962101331430993282762600648959021832331642523058690130710601806640625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (340099620679252628254543456897571103522154080873163997710085775634744512433445816067172156934179852212649 : Int) * (805974366397605656329 : Int) * (10940525399951328511779906605326334805694110464787282626477947451035294352142514962101331430993282762600648959021832331642523058690130710601806640625 : Int) = (274111576289026659308707531342814197957199783027931956385851951535203563864665237242423017226325109125912643547872528520705521 : Int) * 2322015684588427234175980825790903538701033320858982630061465933450054240914083102669338229260548939228989183902740478515625 * 4711650085985752232015625 := rfl
  have hBridge15 : (q11EdgeS003G016082P06LogP5 * (q11EdgeS003G016082P06LogY ^ 2)) = N3.frac (274111576289026659308707531342814197957199783027931956385851951535203563864665237242423017226325109125912643547872528520705521) (10940525399951328511779906605326334805694110464787282626477947451035294352142514962101331430993282762600648959021832331642523058690130710601806640625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (10940525399951328511779906605326334805694110464787282626477947451035294352142514962101331430993282762600648959021832331642523058690130710601806640625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (10940525399951328511779906605326334805694110464787282626477947451035294352142514962101331430993282762600648959021832331642523058690130710601806640625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (274111576289026659308707531342814197957199783027931956385851951535203563864665237242423017226325109125912643547872528520705521 : Int) * 10940525399951328511779906605326334805694110464787282626477947451035294352142514962101331430993282762600648959021832331642523058690130710601806640625 = (274111576289026659308707531342814197957199783027931956385851951535203563864665237242423017226325109125912643547872528520705521 : Int) * 10940525399951328511779906605326334805694110464787282626477947451035294352142514962101331430993282762600648959021832331642523058690130710601806640625 := rfl
  have hBridge19 : (q11EdgeS003G016082P06LogP5 * (q11EdgeS003G016082P06LogY ^ 2)) = q11EdgeS003G016082P06LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G016082P06LogY ^ 2) 5 q11EdgeS003G016082P06LogP5 q11EdgeS003G016082P06LogP6 q11EdgeS003G016082P06LogP5_exact hBridge19
def q11EdgeS003G016082P06LogPositive : QI := ⟨((22917523395 : Rat) / 34359738368), ((366680374321 : Rat) / 549755813888)⟩
theorem q11EdgeS003G016082P06LogPositive_exact : logPos q11EdgeS003G016082P06LogArgument q11EdgeS003G016082P06LogK = q11EdgeS003G016082P06LogPositive := by
  refine q11LogPos082_exact q11EdgeS003G016082P06LogArgument q11EdgeS003G016082P06LogK q11EdgeS003G016082P06LogDown q11EdgeS003G016082P06LogUp q11EdgeS003G016082P06LogY q11EdgeS003G016082P06LogH0 q11EdgeS003G016082P06LogP6 q11EdgeS003G016082P06LogPositive
    q11EdgeS003G016082P06LogDown_exact q11EdgeS003G016082P06LogUp_exact q11EdgeS003G016082P06LogY_exact q11EdgeS003G016082P06LogH0_exact q11EdgeS003G016082P06LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G016082P06LogDown = N3.frac (1071121940099) (1099511627776) := rfl
  have hBridge5 : q11EdgeS003G016082P06LogUp = N3.frac (267780485025) (274877906944) := rfl
  have hBridge6 : q11EdgeS003G016082P06LogY = N3.frac (-28389687677) (2170633567875) := rfl
  have hBridge7 : q11EdgeS003G016082P06LogH0 = N3.frac (19867267072916973073498468264939352320481236954618275298385316005089955323596852111977062299360796107136957247466531194701852) (19866134190367655225727835953988841386664396189571295834970319652850464061153822100615449294784696480070240795612335205078125) := rfl
  have hBridge8 : q11EdgeS003G016082P06LogP6 = N3.frac (274111576289026659308707531342814197957199783027931956385851951535203563864665237242423017226325109125912643547872528520705521) (10940525399951328511779906605326334805694110464787282626477947451035294352142514962101331430993282762600648959021832331642523058690130710601806640625) := rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt11 : (0 : Int) * 1099511627776 < (1071121940099 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1071121940098 rfl
  have hBridge12 : (0 : Rat) < q11EdgeS003G016082P06LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (2170633567875 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2170633567874 rfl
  have hInt14 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt15 : (-28389687677 : Int) * 1 < (0 : Int) * 2170633567875 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 28389687676 rfl
  have hBridge16 : q11EdgeS003G016082P06LogY < (0 : Rat) := by simpa only [hBridge6, hBridge1] using N3.lt hInt13 hInt14 hInt15
  have hBridge17 : (-q11EdgeS003G016082P06LogY) = N3.frac (28389687677) (2170633567875) := (congrArg (fun a : Rat => -a) hBridge6).trans (N3.neg (-28389687677) (2170633567875))
  have hInt18 : (2170633567875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (19866134190367655225727835953988841386664396189571295834970319652850464061153822100615449294784696480070240795612335205078125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (43122097737521267920619501050509503117072800746201696744948752142796034218911783055451939936084658350483820608790381811559200286865234375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (-28389687677 : Int) * (19867267072916973073498468264939352320481236954618275298385316005089955323596852111977062299360796107136957247466531194701852 : Int) * (43122097737521267920619501050509503117072800746201696744948752142796034218911783055451939936084658350483820608790381811559200286865234375 : Int) = (-564025507195658850908840279779524301725127527480243458477563103787453173926798099719386629666824478219695646919676420128163255413477804 : Int) * 2170633567875 * 19866134190367655225727835953988841386664396189571295834970319652850464061153822100615449294784696480070240795612335205078125 := rfl
  have hBridge22 : (q11EdgeS003G016082P06LogY * q11EdgeS003G016082P06LogH0) = N3.frac (-564025507195658850908840279779524301725127527480243458477563103787453173926798099719386629666824478219695646919676420128163255413477804) (43122097737521267920619501050509503117072800746201696744948752142796034218911783055451939936084658350483820608790381811559200286865234375) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (43122097737521267920619501050509503117072800746201696744948752142796034218911783055451939936084658350483820608790381811559200286865234375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (43122097737521267920619501050509503117072800746201696744948752142796034218911783055451939936084658350483820608790381811559200286865234375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (2 : Int) * (-564025507195658850908840279779524301725127527480243458477563103787453173926798099719386629666824478219695646919676420128163255413477804 : Int) * (43122097737521267920619501050509503117072800746201696744948752142796034218911783055451939936084658350483820608790381811559200286865234375 : Int) = (-1128051014391317701817680559559048603450255054960486916955126207574906347853596199438773259333648956439391293839352840256326510826955608 : Int) * 1 * 43122097737521267920619501050509503117072800746201696744948752142796034218911783055451939936084658350483820608790381811559200286865234375 := rfl
  have hBridge27 : ((2 : Rat) * (q11EdgeS003G016082P06LogY * q11EdgeS003G016082P06LogH0)) = N3.frac (-1128051014391317701817680559559048603450255054960486916955126207574906347853596199438773259333648956439391293839352840256326510826955608) (43122097737521267920619501050509503117072800746201696744948752142796034218911783055451939936084658350483820608790381811559200286865234375) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge22).trans (N3.mul hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (2170633567875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (10940525399951328511779906605326334805694110464787282626477947451035294352142514962101331430993282762600648959021832331642523058690130710601806640625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (23747871683323413558871032641453781597980601864055593840437828020647502842141943902661583451344828718142583263711964584053240085951516448403708636760711669921875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (28389687677 : Int) * (274111576289026659308707531342814197957199783027931956385851951535203563864665237242423017226325109125912643547872528520705521 : Int) * (23747871683323413558871032641453781597980601864055593840437828020647502842141943902661583451344828718142583263711964584053240085951516448403708636760711669921875 : Int) = (7781942039495625540100891541360183498246153253655153609001922605645369848735169181471498193771360670547602417909530282511104568879564717 : Int) * 2170633567875 * 10940525399951328511779906605326334805694110464787282626477947451035294352142514962101331430993282762600648959021832331642523058690130710601806640625 := rfl
  have hBridge32 : ((-q11EdgeS003G016082P06LogY) * q11EdgeS003G016082P06LogP6) = N3.frac (7781942039495625540100891541360183498246153253655153609001922605645369848735169181471498193771360670547602417909530282511104568879564717) (23747871683323413558871032641453781597980601864055593840437828020647502842141943902661583451344828718142583263711964584053240085951516448403708636760711669921875) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge8).trans (N3.mul hInt28 hInt29 hInt30 hInt31)
  have hInt33 : (2170633567875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (2170633567875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (4711650085985752232015625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (-28389687677 : Int) * (-28389687677 : Int) * (4711650085985752232015625 : Int) = (805974366397605656329 : Int) * 2170633567875 * 2170633567875 := rfl
  have hBridge37 : (q11EdgeS003G016082P06LogY * q11EdgeS003G016082P06LogY) = N3.frac (805974366397605656329) (4711650085985752232015625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt33 hInt34 hInt35 hInt36)
  have hBridge38 : (q11EdgeS003G016082P06LogY ^ 2) = (q11EdgeS003G016082P06LogY * q11EdgeS003G016082P06LogY) := pow_two q11EdgeS003G016082P06LogY
  have hBridge39 : (q11EdgeS003G016082P06LogY ^ 2) = N3.frac (805974366397605656329) (4711650085985752232015625) := hBridge38.trans hBridge37
  have hInt40 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (4711650085985752232015625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : (4711650085985752232015625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt43 : ((1 : Int) * 4711650085985752232015625 - (805974366397605656329 : Int) * 1) * (4711650085985752232015625 : Int) = (4710844111619354626359296 : Int) * 1 * 4711650085985752232015625 := rfl
  have hBridge44 : ((1 : Rat) - (q11EdgeS003G016082P06LogY ^ 2)) = N3.frac (4710844111619354626359296) (4711650085985752232015625) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge39).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (23747871683323413558871032641453781597980601864055593840437828020647502842141943902661583451344828718142583263711964584053240085951516448403708636760711669921875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (4711650085985752232015625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (23743809374899834221797351721538348427787705773238505310887530372502180380844243003611511689753993200174437169296102055376124416000000000000000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt48 : (4710844111619354626359296 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (7781942039495625540100891541360183498246153253655153609001922605645369848735169181471498193771360670547602417909530282511104568879564717 : Int) * 4711650085985752232015625 * (23743809374899834221797351721538348427787705773238505310887530372502180380844243003611511689753993200174437169296102055376124416000000000000000000000000000000000 : Int) = (7781942039495625540100891541360183498246153253655153609001922605645369848735169181471498193771360670547602417909530282511104568879564717 : Int) * 23747871683323413558871032641453781597980601864055593840437828020647502842141943902661583451344828718142583263711964584053240085951516448403708636760711669921875 * (4710844111619354626359296 : Int) := rfl
  have hBridge50 : (((-q11EdgeS003G016082P06LogY) * q11EdgeS003G016082P06LogP6) / ((1 : Rat) - (q11EdgeS003G016082P06LogY ^ 2))) = N3.frac (7781942039495625540100891541360183498246153253655153609001922605645369848735169181471498193771360670547602417909530282511104568879564717) (23743809374899834221797351721538348427787705773238505310887530372502180380844243003611511689753993200174437169296102055376124416000000000000000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge32 hBridge44).trans (N3.div hInt45 hInt48 hInt46 hInt47 hInt49)
  have hInt51 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt52 : (23743809374899834221797351721538348427787705773238505310887530372502180380844243003611511689753993200174437169296102055376124416000000000000000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt53 : (11871904687449917110898675860769174213893852886619252655443765186251090190422121501805755844876996600087218584648051027688062208000000000000000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (2 : Int) * (7781942039495625540100891541360183498246153253655153609001922605645369848735169181471498193771360670547602417909530282511104568879564717 : Int) * (11871904687449917110898675860769174213893852886619252655443765186251090190422121501805755844876996600087218584648051027688062208000000000000000000000000000000000 : Int) = (7781942039495625540100891541360183498246153253655153609001922605645369848735169181471498193771360670547602417909530282511104568879564717 : Int) * 1 * 23743809374899834221797351721538348427787705773238505310887530372502180380844243003611511689753993200174437169296102055376124416000000000000000000000000000000000 := rfl
  have hBridge55 : ((2 : Rat) * (((-q11EdgeS003G016082P06LogY) * q11EdgeS003G016082P06LogP6) / ((1 : Rat) - (q11EdgeS003G016082P06LogY ^ 2)))) = N3.frac (7781942039495625540100891541360183498246153253655153609001922605645369848735169181471498193771360670547602417909530282511104568879564717) (11871904687449917110898675860769174213893852886619252655443765186251090190422121501805755844876996600087218584648051027688062208000000000000000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge50).trans (N3.mul hInt51 hInt52 hInt53 hInt54)
  have hInt56 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge57 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt56
  have hBridge58 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge60 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge61 : (q11EdgeS003G016082P06LogK : Rat) = (1 : Rat) := by simp only [q11EdgeS003G016082P06LogK, Int.cast_ofNat, Int.cast_one]
  have hBridge62 : (q11EdgeS003G016082P06LogK : Rat) = N3.frac (1) (1) := hBridge61.trans hBridge60
  have hInt63 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt64 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt65 : (0 : Int) * 1 ≤ (1 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1 rfl
  have hBridge66 : (0 : Rat) ≤ (q11EdgeS003G016082P06LogK : Rat) := by simpa only [hBridge1, hBridge62] using N3.le hInt63 hInt64 hInt65
  have hInt67 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt68 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : ((267780485025 : Int) * 1099511627776 - (1071121940099 : Int) * 274877906944) * (1099511627776 : Int) = (1 : Int) * 274877906944 * 1099511627776 := rfl
  have hBridge71 : (q11EdgeS003G016082P06LogUp - q11EdgeS003G016082P06LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt67 hInt68 hInt69 hInt70)
  have hInt72 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt73 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (1071121940099 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (1071121940099 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : (1 : Int) * 1099511627776 * (1071121940099 : Int) = (1 : Int) * 1099511627776 * (1071121940099 : Int) := rfl
  have hBridge77 : ((q11EdgeS003G016082P06LogUp - q11EdgeS003G016082P06LogDown) / q11EdgeS003G016082P06LogDown) = N3.frac (1) (1071121940099) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge71 hBridge4).trans (N3.div hInt72 hInt75 hInt73 hInt74 hInt76)
  have hInt78 : (43122097737521267920619501050509503117072800746201696744948752142796034218911783055451939936084658350483820608790381811559200286865234375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt79 : (11871904687449917110898675860769174213893852886619252655443765186251090190422121501805755844876996600087218584648051027688062208000000000000000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt80 : (182827332186728723507839608255845282893965334453936490893833983868266788932500671127808640011105747641343166203579985826396158003200000000000000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt81 : ((-1128051014391317701817680559559048603450255054960486916955126207574906347853596199438773259333648956439391293839352840256326510826955608 : Int) * 11871904687449917110898675860769174213893852886619252655443765186251090190422121501805755844876996600087218584648051027688062208000000000000000000000000000000000 - (7781942039495625540100891541360183498246153253655153609001922605645369848735169181471498193771360670547602417909530282511104568879564717 : Int) * 43122097737521267920619501050509503117072800746201696744948752142796034218911783055451939936084658350483820608790381811559200286865234375) * (182827332186728723507839608255845282893965334453936490893833983868266788932500671127808640011105747641343166203579985826396158003200000000000000000000000000000000 : Int) = (-4782665230876420973703510324728434969257990594457243624788847295864662856062643823819491976327392564937068437633908395494440374790612287676918728421332750415413 : Int) * 43122097737521267920619501050509503117072800746201696744948752142796034218911783055451939936084658350483820608790381811559200286865234375 * 11871904687449917110898675860769174213893852886619252655443765186251090190422121501805755844876996600087218584648051027688062208000000000000000000000000000000000 := rfl
  have hBridge82 : (((2 : Rat) * (q11EdgeS003G016082P06LogY * q11EdgeS003G016082P06LogH0)) - ((2 : Rat) * (((-q11EdgeS003G016082P06LogY) * q11EdgeS003G016082P06LogP6) / ((1 : Rat) - (q11EdgeS003G016082P06LogY ^ 2))))) = N3.frac (-4782665230876420973703510324728434969257990594457243624788847295864662856062643823819491976327392564937068437633908395494440374790612287676918728421332750415413) (182827332186728723507839608255845282893965334453936490893833983868266788932500671127808640011105747641343166203579985826396158003200000000000000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge27 hBridge55).trans (N3.sub hInt78 hInt79 hInt80 hInt81)
  have hInt83 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt84 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt85 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt86 : (1 : Int) * (693147180559945309417 : Int) * (1000000000000000000000 : Int) = (693147180559945309417 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge87 : ((q11EdgeS003G016082P06LogK : Rat) * L2.lo) = N3.frac (693147180559945309417) (1000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge58).trans (N3.mul hInt83 hInt84 hInt85 hInt86)
  have hInt88 : (182827332186728723507839608255845282893965334453936490893833983868266788932500671127808640011105747641343166203579985826396158003200000000000000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt90 : (182827332186728723507839608255845282893965334453936490893833983868266788932500671127808640011105747641343166203579985826396158003200000000000000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt91 : ((-4782665230876420973703510324728434969257990594457243624788847295864662856062643823819491976327392564937068437633908395494440374790612287676918728421332750415413 : Int) * 1000000000000000000000 + (693147180559945309417 : Int) * 182827332186728723507839608255845282893965334453936490893833983868266788932500671127808640011105747641343166203579985826396158003200000000000000000000000000000000) * (182827332186728723507839608255845282893965334453936490893833983868266788932500671127808640011105747641343166203579985826396158003200000000000000000000000000000000 : Int) = (121943584603651134241937680335754132455023674628986991340249217137805026374701840412842605849226692378636172807987881825854078484631769827444926147713067249584587 : Int) * 182827332186728723507839608255845282893965334453936490893833983868266788932500671127808640011105747641343166203579985826396158003200000000000000000000000000000000 * 1000000000000000000000 := rfl
  have hBridge92 : ((((2 : Rat) * (q11EdgeS003G016082P06LogY * q11EdgeS003G016082P06LogH0)) - ((2 : Rat) * (((-q11EdgeS003G016082P06LogY) * q11EdgeS003G016082P06LogP6) / ((1 : Rat) - (q11EdgeS003G016082P06LogY ^ 2))))) + ((q11EdgeS003G016082P06LogK : Rat) * L2.lo)) = N3.frac (121943584603651134241937680335754132455023674628986991340249217137805026374701840412842605849226692378636172807987881825854078484631769827444926147713067249584587) (182827332186728723507839608255845282893965334453936490893833983868266788932500671127808640011105747641343166203579985826396158003200000000000000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge82 hBridge87).trans (N3.add hInt88 hInt89 hInt90 hInt91)
  have hInt93 : (43122097737521267920619501050509503117072800746201696744948752142796034218911783055451939936084658350483820608790381811559200286865234375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (11871904687449917110898675860769174213893852886619252655443765186251090190422121501805755844876996600087218584648051027688062208000000000000000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt95 : (914136660933643617539198041279226414469826672269682454469169919341333944662503355639043200055528738206715831017899929131980790016000000000000000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt96 : ((-1128051014391317701817680559559048603450255054960486916955126207574906347853596199438773259333648956439391293839352840256326510826955608 : Int) * 11871904687449917110898675860769174213893852886619252655443765186251090190422121501805755844876996600087218584648051027688062208000000000000000000000000000000000 + (7781942039495625540100891541360183498246153253655153609001922605645369848735169181471498193771360670547602417909530282511104568879564717 : Int) * 43122097737521267920619501050509503117072800746201696744948752142796034218911783055451939936084658350483820608790381811559200286865234375) * (914136660933643617539198041279226414469826672269682454469169919341333944662503355639043200055528738206715831017899929131980790016000000000000000000000000000000000 : Int) = (-23913326154382104868516353204568092519956777434988848655685506571722251386657432823016190494680257608631395577447701187928937543180703370721086932003056299110647 : Int) * 43122097737521267920619501050509503117072800746201696744948752142796034218911783055451939936084658350483820608790381811559200286865234375 * 11871904687449917110898675860769174213893852886619252655443765186251090190422121501805755844876996600087218584648051027688062208000000000000000000000000000000000 := rfl
  have hBridge97 : (((2 : Rat) * (q11EdgeS003G016082P06LogY * q11EdgeS003G016082P06LogH0)) + ((2 : Rat) * (((-q11EdgeS003G016082P06LogY) * q11EdgeS003G016082P06LogP6) / ((1 : Rat) - (q11EdgeS003G016082P06LogY ^ 2))))) = N3.frac (-23913326154382104868516353204568092519956777434988848655685506571722251386657432823016190494680257608631395577447701187928937543180703370721086932003056299110647) (914136660933643617539198041279226414469826672269682454469169919341333944662503355639043200055528738206715831017899929131980790016000000000000000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge27 hBridge55).trans (N3.add hInt93 hInt94 hInt95 hInt96)
  have hInt98 : (914136660933643617539198041279226414469826672269682454469169919341333944662503355639043200055528738206715831017899929131980790016000000000000000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (1071121940099 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt100 : (914136660933643617539198041279226414469826672269682454469169919341333944662503355639043200055528738206715831017899929131980790016000000000000000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt101 : ((-23913326154382104868516353204568092519956777434988848655685506571722251386657432823016190494680257608631395577447701187928937543180703370721086932003056299110647 : Int) * 1071121940099 + (1 : Int) * 914136660933643617539198041279226414469826672269682454469169919341333944662503355639043200055528738206715831017899929131980790016000000000000000000000000000000000) * (914136660933643617539198041279226414469826672269682454469169919341333944662503355639043200055528738206715831017899929131980790016000000000000000000000000000000000 : Int) = (-23913326153528666406739393235077336869578033811193474756879978941051720369521371382648314851088619936323089943592237847063929159180703370721086932003056299110647 : Int) * 914136660933643617539198041279226414469826672269682454469169919341333944662503355639043200055528738206715831017899929131980790016000000000000000000000000000000000 * 1071121940099 := rfl
  have hBridge102 : ((((2 : Rat) * (q11EdgeS003G016082P06LogY * q11EdgeS003G016082P06LogH0)) + ((2 : Rat) * (((-q11EdgeS003G016082P06LogY) * q11EdgeS003G016082P06LogP6) / ((1 : Rat) - (q11EdgeS003G016082P06LogY ^ 2))))) + ((q11EdgeS003G016082P06LogUp - q11EdgeS003G016082P06LogDown) / q11EdgeS003G016082P06LogDown)) = N3.frac (-23913326153528666406739393235077336869578033811193474756879978941051720369521371382648314851088619936323089943592237847063929159180703370721086932003056299110647) (914136660933643617539198041279226414469826672269682454469169919341333944662503355639043200055528738206715831017899929131980790016000000000000000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge97 hBridge77).trans (N3.add hInt98 hInt99 hInt100 hInt101)
  have hInt103 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt105 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt106 : (1 : Int) * (693147180559945309418 : Int) * (500000000000000000000 : Int) = (346573590279972654709 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge107 : ((q11EdgeS003G016082P06LogK : Rat) * L2.hi) = N3.frac (346573590279972654709) (500000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge59).trans (N3.mul hInt103 hInt104 hInt105 hInt106)
  have hInt108 : (914136660933643617539198041279226414469826672269682454469169919341333944662503355639043200055528738206715831017899929131980790016000000000000000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt110 : (914136660933643617539198041279226414469826672269682454469169919341333944662503355639043200055528738206715831017899929131980790016000000000000000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt111 : ((-23913326153528666406739393235077336869578033811193474756879978941051720369521371382648314851088619936323089943592237847063929159180703370721086932003056299110647 : Int) * 500000000000000000000 + (346573590279972654709 : Int) * 914136660933643617539198041279226414469826672269682454469169919341333944662503355639043200055528738206715831017899929131980790016000000000000000000000000000000000) * (914136660933643617539198041279226414469826672269682454469169919341333944662503355639043200055528738206715831017899929131980790016000000000000000000000000000000000 : Int) = (609717923019109109672380696728269143869369490347306926482780169899566408238770219720003508221344308137182159484572241997885380968949107134020118238684943700889353 : Int) * 914136660933643617539198041279226414469826672269682454469169919341333944662503355639043200055528738206715831017899929131980790016000000000000000000000000000000000 * 500000000000000000000 := rfl
  have hBridge112 : (((((2 : Rat) * (q11EdgeS003G016082P06LogY * q11EdgeS003G016082P06LogH0)) + ((2 : Rat) * (((-q11EdgeS003G016082P06LogY) * q11EdgeS003G016082P06LogP6) / ((1 : Rat) - (q11EdgeS003G016082P06LogY ^ 2))))) + ((q11EdgeS003G016082P06LogUp - q11EdgeS003G016082P06LogDown) / q11EdgeS003G016082P06LogDown)) + ((q11EdgeS003G016082P06LogK : Rat) * L2.hi)) = N3.frac (609717923019109109672380696728269143869369490347306926482780169899566408238770219720003508221344308137182159484572241997885380968949107134020118238684943700889353) (914136660933643617539198041279226414469826672269682454469169919341333944662503355639043200055528738206715831017899929131980790016000000000000000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge102 hBridge107).trans (N3.add hInt108 hInt109 hInt110 hInt111)
  have hInt113 : 0 < (182827332186728723507839608255845282893965334453936490893833983868266788932500671127808640011105747641343166203579985826396158003200000000000000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt114 : (733360748640 : Int) * 182827332186728723507839608255845282893965334453936490893833983868266788932500671127808640011105747641343166203579985826396158003200000000000000000000000000000000 ≤ (121943584603651134241937680335754132455023674628986991340249217137805026374701840412842605849226692378636172807987881825854078484631769827444926147713067249584587 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 87485458880768690763551069010788186587629165529599431191864786175474053395376051364050363600333108780219587860669289639457127289733387664099591376504512170688512 rfl
  have hInt115 : (121943584603651134241937680335754132455023674628986991340249217137805026374701840412842605849226692378636172807987881825854078484631769827444926147713067249584587 : Int) * 1099511627776 < ((733360748640 : Int)+1) * 182827332186728723507839608255845282893965334453936490893833983868266788932500671127808640011105747641343166203579985826396158003200000000000000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 95341873305960032744288539245057096306336168924337059701969197692792735537124619763758276410772638861123578342910696186939030713466612335900408623495487829311487 rfl
  have hBridge116 : (rdn ((((2 : Rat) * (q11EdgeS003G016082P06LogY * q11EdgeS003G016082P06LogH0)) - ((2 : Rat) * (((-q11EdgeS003G016082P06LogY) * q11EdgeS003G016082P06LogP6) / ((1 : Rat) - (q11EdgeS003G016082P06LogY ^ 2))))) + ((q11EdgeS003G016082P06LogK : Rat) * L2.lo))) = N3.frac (733360748640) 1099511627776 := root129_rdn_cert (733360748640 : Int) hInt113 hBridge92 hInt114 hInt115
  have hInt117 : 0 < (914136660933643617539198041279226414469826672269682454469169919341333944662503355639043200055528738206715831017899929131980790016000000000000000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt118 : ((733360748642 : Int)-1) * 914136660933643617539198041279226414469826672269682454469169919341333944662503355639043200055528738206715831017899929131980790016000000000000000000000000000000000 < (609717923019109109672380696728269143869369490347306926482780169899566408238770219720003508221344308137182159484572241997885380968949107134020118238684943700889353 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 461656146791652213565899293910135957354878858108338738247852685940854584150842111217990524498456835475321858310468117678746528772274391348468542187770175897468927 rfl
  have hInt119 : (609717923019109109672380696728269143869369490347306926482780169899566408238770219720003508221344308137182159484572241997885380968949107134020118238684943700889353 : Int) * 1099511627776 ≤ (733360748642 : Int) * 914136660933643617539198041279226414469826672269682454469169919341333944662503355639043200055528738206715831017899929131980790016000000000000000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 452480514141991403973298747369090457114947814161343716221317233400479360511661244421052675557071902731393972707431811453234261243725608651531457812229824102531072 rfl
  have hBridge120 : (rup (((((2 : Rat) * (q11EdgeS003G016082P06LogY * q11EdgeS003G016082P06LogH0)) + ((2 : Rat) * (((-q11EdgeS003G016082P06LogY) * q11EdgeS003G016082P06LogP6) / ((1 : Rat) - (q11EdgeS003G016082P06LogY ^ 2))))) + ((q11EdgeS003G016082P06LogUp - q11EdgeS003G016082P06LogDown) / q11EdgeS003G016082P06LogDown)) + ((q11EdgeS003G016082P06LogK : Rat) * L2.hi))) = N3.frac (733360748642) 1099511627776 := root129_rup_cert (733360748642 : Int) hInt117 hBridge112 hInt118 hInt119
  have hBridge121 : q11EdgeS003G016082P06LogPositive.lo = N3.frac (22917523395) (34359738368) := rfl
  have hBridge122 : q11EdgeS003G016082P06LogPositive.hi = N3.frac (366680374321) (549755813888) := rfl
  have hInt123 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt124 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt125 : (733360748640 : Int) * 34359738368 = (22917523395 : Int) * 1099511627776 := rfl
  have hBridge126 : (rdn ((((2 : Rat) * (q11EdgeS003G016082P06LogY * q11EdgeS003G016082P06LogH0)) - ((2 : Rat) * (((-q11EdgeS003G016082P06LogY) * q11EdgeS003G016082P06LogP6) / ((1 : Rat) - (q11EdgeS003G016082P06LogY ^ 2))))) + ((q11EdgeS003G016082P06LogK : Rat) * L2.lo))) = q11EdgeS003G016082P06LogPositive.lo := by simpa only [hBridge116, hBridge121] using N3.eq hInt123 hInt124 hInt125
  have hInt127 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt128 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt129 : (733360748642 : Int) * 549755813888 = (366680374321 : Int) * 1099511627776 := rfl
  have hBridge130 : (rup (((((2 : Rat) * (q11EdgeS003G016082P06LogY * q11EdgeS003G016082P06LogH0)) + ((2 : Rat) * (((-q11EdgeS003G016082P06LogY) * q11EdgeS003G016082P06LogP6) / ((1 : Rat) - (q11EdgeS003G016082P06LogY ^ 2))))) + ((q11EdgeS003G016082P06LogUp - q11EdgeS003G016082P06LogDown) / q11EdgeS003G016082P06LogDown)) + ((q11EdgeS003G016082P06LogK : Rat) * L2.hi))) = q11EdgeS003G016082P06LogPositive.hi := by simpa only [hBridge120, hBridge122] using N3.eq hInt127 hInt128 hInt129
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge66, abs_of_neg hBridge16]
  exact ⟨hBridge126, hBridge130⟩
def q11EdgeS003G016082P06LogValue : QI := ⟨((22917523395 : Rat) / 34359738368), ((366680374321 : Rat) / 549755813888)⟩
theorem q11EdgeS003G016082P06LogValue_exact : logI q11EdgeS003G016082P06LogArgument = q11EdgeS003G016082P06LogValue := by
  refine q11LogI082_exact q11EdgeS003G016082P06LogArgument q11EdgeS003G016082P06LogK q11EdgeS003G016082P06LogPositive q11EdgeS003G016082P06LogValue q11EdgeS003G016082P06LogK_exact q11EdgeS003G016082P06LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G016082P06LogArgument = N3.frac (12265737071911928622136405094934642052321) (6295417929987668396101649332458025000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (6295417929987668396101649332458025000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 6295417929987668396101649332458024999999 rfl
  have hInt7 : (0 : Int) * 6295417929987668396101649332458025000000 < (12265737071911928622136405094934642052321 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 12265737071911928622136405094934642052320 rfl
  have hBridge8 : (0 : Rat) < q11EdgeS003G016082P06LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS003G016082P06LogPositive.lo = N3.frac (22917523395) (34359738368) := rfl
  have hBridge10 : q11EdgeS003G016082P06LogPositive.hi = N3.frac (366680374321) (549755813888) := rfl
  have hBridge11 : q11EdgeS003G016082P06LogValue.lo = N3.frac (22917523395) (34359738368) := rfl
  have hBridge12 : q11EdgeS003G016082P06LogValue.hi = N3.frac (366680374321) (549755813888) := rfl
  have hInt13 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (22917523395 : Int) * 34359738368 = (22917523395 : Int) * 34359738368 := rfl
  have hBridge16 : q11EdgeS003G016082P06LogPositive.lo = q11EdgeS003G016082P06LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (366680374321 : Int) * 549755813888 = (366680374321 : Int) * 549755813888 := rfl
  have hBridge20 : q11EdgeS003G016082P06LogPositive.hi = q11EdgeS003G016082P06LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS003G016082P06AtanMagnitude : Rat := ((108473286049269179889 : Rat) / 22344647806250000000)
def q11EdgeS003G016082P06AtanReduced : Rat := ((22344647806250000000 : Rat) / 108473286049269179889)
def q11EdgeS003G016082P06AtanRatio : Rat := ((-19094694824269179889 : Rat) / 456237792003326719556)
def q11EdgeS003G016082P06AtanDown : Rat := ((-46017316751 : Rat) / 1099511627776)
def q11EdgeS003G016082P06AtanUp : Rat := ((-23008658375 : Rat) / 549755813888)
def q11EdgeS003G016082P06AtanIndex : Nat := 1
theorem q11EdgeS003G016082P06AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS003G016082P06AtanArgument = q11EdgeS003G016082P06AtanMagnitude := by
  have hBridge1 : q11EdgeS003G016082P06AtanArgument = N3.frac (108473286049269179889) (22344647806250000000) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (22344647806250000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 22344647806249999999 rfl
  have hInt5 : (0 : Int) * 22344647806250000000 ≤ (108473286049269179889 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 108473286049269179889 rfl
  have hBridge6 : (0 : Rat) ≤ q11EdgeS003G016082P06AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS003G016082P06AtanMagnitude = N3.frac (108473286049269179889) (22344647806250000000) := rfl
  have hInt8 : (22344647806250000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (22344647806250000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (108473286049269179889 : Int) * 22344647806250000000 = (108473286049269179889 : Int) * 22344647806250000000 := rfl
  have hBridge11 : q11EdgeS003G016082P06AtanArgument = q11EdgeS003G016082P06AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS003G016082P06AtanReduced_exact : q11AtanPArg082 q11EdgeS003G016082P06AtanMagnitude = q11EdgeS003G016082P06AtanReduced := by
  have hBridge1 : q11EdgeS003G016082P06AtanMagnitude = N3.frac (108473286049269179889) (22344647806250000000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (22344647806250000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 22344647806249999999 rfl
  have hInt5 : (1 : Int) * 22344647806250000000 < (108473286049269179889 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 86128638243019179888 rfl
  have hBridge6 : (1 : Rat) < q11EdgeS003G016082P06AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (22344647806250000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (108473286049269179889 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (108473286049269179889 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) * 22344647806250000000 * (108473286049269179889 : Int) = (22344647806250000000 : Int) * 1 * (108473286049269179889 : Int) := rfl
  have hBridge12 : ((1 : Rat) / q11EdgeS003G016082P06AtanMagnitude) = N3.frac (22344647806250000000) (108473286049269179889) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS003G016082P06AtanReduced = N3.frac (22344647806250000000) (108473286049269179889) := rfl
  have hInt14 : (108473286049269179889 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (108473286049269179889 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (22344647806250000000 : Int) * 108473286049269179889 = (22344647806250000000 : Int) * 108473286049269179889 := rfl
  have hBridge17 : ((1 : Rat) / q11EdgeS003G016082P06AtanMagnitude) = q11EdgeS003G016082P06AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS003G016082P06AtanIndex_exact : atIdx q11EdgeS003G016082P06AtanReduced = q11EdgeS003G016082P06AtanIndex := by
  have hBridge1 : q11EdgeS003G016082P06AtanReduced = N3.frac (22344647806250000000) (108473286049269179889) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt11 : 0 < (108473286049269179889 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 108473286049269179888 rfl
  have hInt12 : (1 : Int) * 108473286049269179889 ≤ (22344647806250000000 : Int) * 8 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 70283896400730820111 rfl
  have hBridge13 : ((1 : Rat) / (8 : Rat)) ≤ q11EdgeS003G016082P06AtanReduced := by simpa only [hBridge9, hBridge1] using N3.le hInt10 hInt11 hInt12
  have hBridge14 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hBridge15 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (3 : Int) * 1 * (8 : Int) = (3 : Int) * 1 * (8 : Int) := rfl
  have hBridge21 : ((3 : Rat) / (8 : Rat)) = N3.frac (3) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge14 hBridge15).trans (N3.div hInt16 hInt19 hInt17 hInt18 hInt20)
  have hInt22 : 0 < (108473286049269179889 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 108473286049269179888 rfl
  have hInt23 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt24 : (22344647806250000000 : Int) * 8 < (3 : Int) * 108473286049269179889 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 146662675697807539666 rfl
  have hBridge25 : q11EdgeS003G016082P06AtanReduced < ((3 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge21] using N3.lt hInt22 hInt23 hInt24
  simp only [atIdx, if_neg (not_lt_of_ge hBridge13), if_pos hBridge25, q11EdgeS003G016082P06AtanIndex]
theorem q11EdgeS003G016082P06AtanRatio_exact : (q11EdgeS003G016082P06AtanReduced - (q11EdgeS003G016082P06AtanIndex : Rat) / 4) / (1 + q11EdgeS003G016082P06AtanReduced * ((q11EdgeS003G016082P06AtanIndex : Rat) / 4)) = q11EdgeS003G016082P06AtanRatio := by
  have hBridge1 : q11EdgeS003G016082P06AtanReduced = N3.frac (22344647806250000000) (108473286049269179889) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (q11EdgeS003G016082P06AtanIndex : Rat) = (1 : Rat) := by simp only [q11EdgeS003G016082P06AtanIndex, Nat.cast_one]
  have hBridge4 : (q11EdgeS003G016082P06AtanIndex : Rat) = N3.frac (1) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) * 1 * (4 : Int) = (1 : Int) * 1 * (4 : Int) := rfl
  have hBridge11 : ((q11EdgeS003G016082P06AtanIndex : Rat) / (4 : Rat)) = N3.frac (1) (4) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (108473286049269179889 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (433893144197076719556 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : ((22344647806250000000 : Int) * 4 - (1 : Int) * 108473286049269179889) * (433893144197076719556 : Int) = (-19094694824269179889 : Int) * 108473286049269179889 * 4 := rfl
  have hBridge16 : (q11EdgeS003G016082P06AtanReduced - ((q11EdgeS003G016082P06AtanIndex : Rat) / (4 : Rat))) = N3.frac (-19094694824269179889) (433893144197076719556) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (108473286049269179889 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (108473286049269179889 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (22344647806250000000 : Int) * (1 : Int) * (108473286049269179889 : Int) = (5586161951562500000 : Int) * 108473286049269179889 * 4 := rfl
  have hBridge22 : (q11EdgeS003G016082P06AtanReduced * ((q11EdgeS003G016082P06AtanIndex : Rat) / (4 : Rat))) = N3.frac (5586161951562500000) (108473286049269179889) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (108473286049269179889 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (108473286049269179889 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : ((1 : Int) * 108473286049269179889 + (5586161951562500000 : Int) * 1) * (108473286049269179889 : Int) = (114059448000831679889 : Int) * 1 * 108473286049269179889 := rfl
  have hBridge27 : ((1 : Rat) + (q11EdgeS003G016082P06AtanReduced * ((q11EdgeS003G016082P06AtanIndex : Rat) / (4 : Rat)))) = N3.frac (114059448000831679889) (108473286049269179889) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (433893144197076719556 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (108473286049269179889 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (456237792003326719556 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (114059448000831679889 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (-19094694824269179889 : Int) * 108473286049269179889 * (456237792003326719556 : Int) = (-19094694824269179889 : Int) * 433893144197076719556 * (114059448000831679889 : Int) := rfl
  have hBridge33 : ((q11EdgeS003G016082P06AtanReduced - ((q11EdgeS003G016082P06AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS003G016082P06AtanReduced * ((q11EdgeS003G016082P06AtanIndex : Rat) / (4 : Rat))))) = N3.frac (-19094694824269179889) (456237792003326719556) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS003G016082P06AtanRatio = N3.frac (-19094694824269179889) (456237792003326719556) := rfl
  have hInt35 : (456237792003326719556 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (456237792003326719556 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (-19094694824269179889 : Int) * 456237792003326719556 = (-19094694824269179889 : Int) * 456237792003326719556 := rfl
  have hBridge38 : ((q11EdgeS003G016082P06AtanReduced - ((q11EdgeS003G016082P06AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS003G016082P06AtanReduced * ((q11EdgeS003G016082P06AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS003G016082P06AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS003G016082P06AtanDown_exact : rdn q11EdgeS003G016082P06AtanRatio = q11EdgeS003G016082P06AtanDown := by
  have hBridge1 : q11EdgeS003G016082P06AtanRatio = N3.frac (-19094694824269179889) (456237792003326719556) := rfl
  have hInt2 : 0 < (456237792003326719556 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : (-46017316751 : Int) * 456237792003326719556 ≤ (-19094694824269179889 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 275772250207245085692 rfl
  have hInt4 : (-19094694824269179889 : Int) * 1099511627776 < ((-46017316751 : Int)+1) * 456237792003326719556 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 180465541796081633863 rfl
  have hBridge5 : (rdn q11EdgeS003G016082P06AtanRatio) = N3.frac (-46017316751) 1099511627776 := root129_rdn_cert (-46017316751 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS003G016082P06AtanDown = N3.frac (-46017316751) (1099511627776) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (-46017316751 : Int) * 1099511627776 = (-46017316751 : Int) * 1099511627776 := rfl
  have hBridge10 : (rdn q11EdgeS003G016082P06AtanRatio) = q11EdgeS003G016082P06AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS003G016082P06AtanUp_exact : rup q11EdgeS003G016082P06AtanRatio = q11EdgeS003G016082P06AtanUp := by
  have hBridge1 : q11EdgeS003G016082P06AtanRatio = N3.frac (-19094694824269179889) (456237792003326719556) := rfl
  have hInt2 : 0 < (456237792003326719556 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : ((-46017316750 : Int)-1) * 456237792003326719556 < (-19094694824269179889 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 275772250207245085691 rfl
  have hInt4 : (-19094694824269179889 : Int) * 1099511627776 ≤ (-46017316750 : Int) * 456237792003326719556 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 180465541796081633864 rfl
  have hBridge5 : (rup q11EdgeS003G016082P06AtanRatio) = N3.frac (-46017316750) 1099511627776 := root129_rup_cert (-46017316750 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS003G016082P06AtanUp = N3.frac (-23008658375) (549755813888) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (-46017316750 : Int) * 549755813888 = (-23008658375 : Int) * 1099511627776 := rfl
  have hBridge10 : (rup q11EdgeS003G016082P06AtanRatio) = q11EdgeS003G016082P06AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS003G016082P06AtanH0 : Rat := ((1277468152937347781335713971979429877384002493445217417182394774087995609001185060711870527957961215611454913676409385595379 : Rat) / (495 * 2 ^ 400))
def q11EdgeS003G016082P06AtanH1 : Rat := ((352067918822665348935908584532416969403523596122701921921809670816671513458520911725486073269389741 : Rat) / (495 * 2 ^ 320))
def q11EdgeS003G016082P06AtanH2 : Rat := ((174699305886014398105005035131366290418299812276365420852364721382345541299 : Rat) / (495 * 2 ^ 240))
def q11EdgeS003G016082P06AtanH3 : Rat := ((144491823569744850097160235499895727981156003883135 : Rat) / (693 * 2 ^ 160))
def q11EdgeS003G016082P06AtanH4 : Rat := ((13279125674792264135003927 : Rat) / (99 * 2 ^ 80))
def q11EdgeS003G016082P06AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS003G016082P06AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS003G016082P06AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS003G016082P06AtanP1 : Rat := ((2117593440961865196001 : Rat) / (1 * 2 ^ 80))
def q11EdgeS003G016082P06AtanP2 : Rat := ((4484201981204712459357248322158042146392001 : Rat) / (1 * 2 ^ 160))
def q11EdgeS003G016082P06AtanP3 : Rat := ((9495716703347300218580718931277383096315794586511200776843588001 : Rat) / (1 * 2 ^ 240))
def q11EdgeS003G016082P06AtanP4 : Rat := ((20108067408240268392612217016876130621997826126019787272513536742980834674701956784001 : Rat) / (1 * 2 ^ 320))
def q11EdgeS003G016082P06AtanP5 : Rat := ((42580711654108644490863321058754058839050423204186531907370098929015739772086373346332789291741353485980001 : Rat) / (1 * 2 ^ 400))
def q11EdgeS003G016082P06AtanP6 : Rat := ((90168635710228919182185584860784126734827455648486702331414486101081736780921684033477033228565386945306213030182618267431176001 : Rat) / (1 * 2 ^ 480))
theorem q11EdgeS003G016082P06AtanH6_exact : hsum (-q11EdgeS003G016082P06AtanDown ^ 2) 6 0 = q11EdgeS003G016082P06AtanH6 := by
  have hBridge1 : q11EdgeS003G016082P06AtanDown = N3.frac (-46017316751) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-46017316751 : Int) * (-46017316751 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (2117593440961865196001 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS003G016082P06AtanDown * q11EdgeS003G016082P06AtanDown) = N3.frac (2117593440961865196001) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G016082P06AtanDown ^ 2) = (q11EdgeS003G016082P06AtanDown * q11EdgeS003G016082P06AtanDown) := pow_two q11EdgeS003G016082P06AtanDown
  have hBridge8 : (q11EdgeS003G016082P06AtanDown ^ 2) = N3.frac (2117593440961865196001) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G016082P06AtanDown ^ 2)) = N3.frac (-2117593440961865196001) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (2117593440961865196001) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G016082P06AtanH6 = N3.frac (0) (1) := rfl
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge15 : (0 : Rat) = q11EdgeS003G016082P06AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS003G016082P06AtanH5_exact : hsum (-q11EdgeS003G016082P06AtanDown ^ 2) 5 1 = q11EdgeS003G016082P06AtanH5 := by
  have hBridge1 : q11EdgeS003G016082P06AtanDown = N3.frac (-46017316751) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-46017316751 : Int) * (-46017316751 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (2117593440961865196001 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS003G016082P06AtanDown * q11EdgeS003G016082P06AtanDown) = N3.frac (2117593440961865196001) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G016082P06AtanDown ^ 2) = (q11EdgeS003G016082P06AtanDown * q11EdgeS003G016082P06AtanDown) := pow_two q11EdgeS003G016082P06AtanDown
  have hBridge8 : (q11EdgeS003G016082P06AtanDown ^ 2) = N3.frac (2117593440961865196001) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G016082P06AtanDown ^ 2)) = N3.frac (-2117593440961865196001) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (2117593440961865196001) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G016082P06AtanH5 = N3.frac (1) (11) := rfl
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G016082P06AtanH6 = N3.frac (0) (1) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (-2117593440961865196001 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS003G016082P06AtanDown ^ 2)) * q11EdgeS003G016082P06AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS003G016082P06AtanDown ^ 2)) * q11EdgeS003G016082P06AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS003G016082P06AtanDown ^ 2)) * q11EdgeS003G016082P06AtanH6)) = q11EdgeS003G016082P06AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G016082P06AtanDown ^ 2) 5 0 q11EdgeS003G016082P06AtanH6 q11EdgeS003G016082P06AtanH5 q11EdgeS003G016082P06AtanH6_exact hBridge33
private theorem root158SharedFracBridge_05226e176a17c0d2 : q11EdgeS003G016082P06AtanH4 = N3.frac (13279125674792264135003927) (((99 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS003G016082P06AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G016082P06AtanH4_exact : hsum (-q11EdgeS003G016082P06AtanDown ^ 2) 4 2 = q11EdgeS003G016082P06AtanH4 := by
  have hBridge1 : q11EdgeS003G016082P06AtanDown = N3.frac (-46017316751) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-46017316751 : Int) * (-46017316751 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (2117593440961865196001 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS003G016082P06AtanDown * q11EdgeS003G016082P06AtanDown) = N3.frac (2117593440961865196001) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G016082P06AtanDown ^ 2) = (q11EdgeS003G016082P06AtanDown * q11EdgeS003G016082P06AtanDown) := pow_two q11EdgeS003G016082P06AtanDown
  have hBridge8 : (q11EdgeS003G016082P06AtanDown ^ 2) = N3.frac (2117593440961865196001) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G016082P06AtanDown ^ 2)) = N3.frac (-2117593440961865196001) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (2117593440961865196001) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G016082P06AtanH4 = N3.frac (13279125674792264135003927) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_05226e176a17c0d2
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G016082P06AtanH5 = N3.frac (1) (11) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-2117593440961865196001 : Int) * (1 : Int) * (((11 * 2 ^ 80 : Nat) : Int) : Int) = (-2117593440961865196001 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS003G016082P06AtanDown ^ 2)) * q11EdgeS003G016082P06AtanH5) = N3.frac (-2117593440961865196001) (((11 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 80 : Nat) : Int) + (-2117593440961865196001 : Int) * 9) * (((99 * 2 ^ 80 : Nat) : Int) : Int) = (13279125674792264135003927 : Int) * 9 * ((11 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS003G016082P06AtanDown ^ 2)) * q11EdgeS003G016082P06AtanH5)) = N3.frac (13279125674792264135003927) (((99 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (13279125674792264135003927 : Int) * ((99 * 2 ^ 80 : Nat) : Int) = (13279125674792264135003927 : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS003G016082P06AtanDown ^ 2)) * q11EdgeS003G016082P06AtanH5)) = q11EdgeS003G016082P06AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G016082P06AtanDown ^ 2) 4 1 q11EdgeS003G016082P06AtanH5 q11EdgeS003G016082P06AtanH4 q11EdgeS003G016082P06AtanH5_exact hBridge33
private theorem root158SharedFracBridge_80da69ad4118fda3 : q11EdgeS003G016082P06AtanH3 = N3.frac (144491823569744850097160235499895727981156003883135) (((693 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS003G016082P06AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G016082P06AtanH3_exact : hsum (-q11EdgeS003G016082P06AtanDown ^ 2) 3 3 = q11EdgeS003G016082P06AtanH3 := by
  have hBridge1 : q11EdgeS003G016082P06AtanDown = N3.frac (-46017316751) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-46017316751 : Int) * (-46017316751 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (2117593440961865196001 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS003G016082P06AtanDown * q11EdgeS003G016082P06AtanDown) = N3.frac (2117593440961865196001) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G016082P06AtanDown ^ 2) = (q11EdgeS003G016082P06AtanDown * q11EdgeS003G016082P06AtanDown) := pow_two q11EdgeS003G016082P06AtanDown
  have hBridge8 : (q11EdgeS003G016082P06AtanDown ^ 2) = N3.frac (2117593440961865196001) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G016082P06AtanDown ^ 2)) = N3.frac (-2117593440961865196001) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (2117593440961865196001) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G016082P06AtanH3 = N3.frac (144491823569744850097160235499895727981156003883135) (((693 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_80da69ad4118fda3
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G016082P06AtanH4 = N3.frac (13279125674792264135003927) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_05226e176a17c0d2
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((99 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt23 : (-2117593440961865196001 : Int) * (13279125674792264135003927 : Int) * (((99 * 2 ^ 160 : Nat) : Int) : Int) = (-28119789430648400714937562716612994968759695927 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS003G016082P06AtanDown ^ 2)) * q11EdgeS003G016082P06AtanH4) = N3.frac (-28119789430648400714937562716612994968759695927) (((99 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((99 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt27 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt28 : ((1 : Int) * ((99 * 2 ^ 160 : Nat) : Int) + (-28119789430648400714937562716612994968759695927 : Int) * 7) * (((693 * 2 ^ 160 : Nat) : Int) : Int) = (144491823569744850097160235499895727981156003883135 : Int) * 7 * ((99 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS003G016082P06AtanDown ^ 2)) * q11EdgeS003G016082P06AtanH4)) = N3.frac (144491823569744850097160235499895727981156003883135) (((693 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt31 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt32 : (144491823569744850097160235499895727981156003883135 : Int) * ((693 * 2 ^ 160 : Nat) : Int) = (144491823569744850097160235499895727981156003883135 : Int) * ((693 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS003G016082P06AtanDown ^ 2)) * q11EdgeS003G016082P06AtanH4)) = q11EdgeS003G016082P06AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G016082P06AtanDown ^ 2) 3 2 q11EdgeS003G016082P06AtanH4 q11EdgeS003G016082P06AtanH3 q11EdgeS003G016082P06AtanH4_exact hBridge33
private theorem root158SharedFracBridge_3eb320aa90f3f628 : q11EdgeS003G016082P06AtanH2 = N3.frac (174699305886014398105005035131366290418299812276365420852364721382345541299) (((495 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS003G016082P06AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G016082P06AtanH2_exact : hsum (-q11EdgeS003G016082P06AtanDown ^ 2) 2 4 = q11EdgeS003G016082P06AtanH2 := by
  have hBridge1 : q11EdgeS003G016082P06AtanDown = N3.frac (-46017316751) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-46017316751 : Int) * (-46017316751 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (2117593440961865196001 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS003G016082P06AtanDown * q11EdgeS003G016082P06AtanDown) = N3.frac (2117593440961865196001) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G016082P06AtanDown ^ 2) = (q11EdgeS003G016082P06AtanDown * q11EdgeS003G016082P06AtanDown) := pow_two q11EdgeS003G016082P06AtanDown
  have hBridge8 : (q11EdgeS003G016082P06AtanDown ^ 2) = N3.frac (2117593440961865196001) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G016082P06AtanDown ^ 2)) = N3.frac (-2117593440961865196001) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (2117593440961865196001) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G016082P06AtanH2 = N3.frac (174699305886014398105005035131366290418299812276365420852364721382345541299) (((495 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_3eb320aa90f3f628
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G016082P06AtanH3 = N3.frac (144491823569744850097160235499895727981156003883135) (((693 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_80da69ad4118fda3
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt22 : (((99 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt23 : (-2117593440961865196001 : Int) * (144491823569744850097160235499895727981156003883135 : Int) * (((99 * 2 ^ 240 : Nat) : Int) : Int) = (-43710705409130104748283488436528529724218702864171200334858509124763305 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((693 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS003G016082P06AtanDown ^ 2)) * q11EdgeS003G016082P06AtanH3) = N3.frac (-43710705409130104748283488436528529724218702864171200334858509124763305) (((99 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((99 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt27 : (((495 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt28 : ((1 : Int) * ((99 * 2 ^ 240 : Nat) : Int) + (-43710705409130104748283488436528529724218702864171200334858509124763305 : Int) * 5) * (((495 * 2 ^ 240 : Nat) : Int) : Int) = (174699305886014398105005035131366290418299812276365420852364721382345541299 : Int) * 5 * ((99 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS003G016082P06AtanDown ^ 2)) * q11EdgeS003G016082P06AtanH3)) = N3.frac (174699305886014398105005035131366290418299812276365420852364721382345541299) (((495 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((495 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt31 : (((495 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt32 : (174699305886014398105005035131366290418299812276365420852364721382345541299 : Int) * ((495 * 2 ^ 240 : Nat) : Int) = (174699305886014398105005035131366290418299812276365420852364721382345541299 : Int) * ((495 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS003G016082P06AtanDown ^ 2)) * q11EdgeS003G016082P06AtanH3)) = q11EdgeS003G016082P06AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G016082P06AtanDown ^ 2) 2 3 q11EdgeS003G016082P06AtanH3 q11EdgeS003G016082P06AtanH2 q11EdgeS003G016082P06AtanH3_exact hBridge33
private theorem root158SharedFracBridge_4a456e37678377d2 : q11EdgeS003G016082P06AtanH1 = N3.frac (352067918822665348935908584532416969403523596122701921921809670816671513458520911725486073269389741) (((495 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS003G016082P06AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G016082P06AtanH1_exact : hsum (-q11EdgeS003G016082P06AtanDown ^ 2) 1 5 = q11EdgeS003G016082P06AtanH1 := by
  have hBridge1 : q11EdgeS003G016082P06AtanDown = N3.frac (-46017316751) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-46017316751 : Int) * (-46017316751 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (2117593440961865196001 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS003G016082P06AtanDown * q11EdgeS003G016082P06AtanDown) = N3.frac (2117593440961865196001) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G016082P06AtanDown ^ 2) = (q11EdgeS003G016082P06AtanDown * q11EdgeS003G016082P06AtanDown) := pow_two q11EdgeS003G016082P06AtanDown
  have hBridge8 : (q11EdgeS003G016082P06AtanDown ^ 2) = N3.frac (2117593440961865196001) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G016082P06AtanDown ^ 2)) = N3.frac (-2117593440961865196001) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (2117593440961865196001) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G016082P06AtanH1 = N3.frac (352067918822665348935908584532416969403523596122701921921809670816671513458520911725486073269389741) (((495 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_4a456e37678377d2
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G016082P06AtanH2 = N3.frac (174699305886014398105005035131366290418299812276365420852364721382345541299) (((495 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_3eb320aa90f3f628
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((495 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt22 : (((495 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt23 : (-2117593440961865196001 : Int) * (174699305886014398105005035131366290418299812276365420852364721382345541299 : Int) * (((495 * 2 ^ 320 : Nat) : Int) : Int) = (-369942104284814659269996985559129505922650066145785119452194473994741295284779028302671075145299 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((495 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS003G016082P06AtanDown ^ 2)) * q11EdgeS003G016082P06AtanH2) = N3.frac (-369942104284814659269996985559129505922650066145785119452194473994741295284779028302671075145299) (((495 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((495 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt27 : (((495 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt28 : ((1 : Int) * ((495 * 2 ^ 320 : Nat) : Int) + (-369942104284814659269996985559129505922650066145785119452194473994741295284779028302671075145299 : Int) * 3) * (((495 * 2 ^ 320 : Nat) : Int) : Int) = (352067918822665348935908584532416969403523596122701921921809670816671513458520911725486073269389741 : Int) * 3 * ((495 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS003G016082P06AtanDown ^ 2)) * q11EdgeS003G016082P06AtanH2)) = N3.frac (352067918822665348935908584532416969403523596122701921921809670816671513458520911725486073269389741) (((495 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((495 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt31 : (((495 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt32 : (352067918822665348935908584532416969403523596122701921921809670816671513458520911725486073269389741 : Int) * ((495 * 2 ^ 320 : Nat) : Int) = (352067918822665348935908584532416969403523596122701921921809670816671513458520911725486073269389741 : Int) * ((495 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS003G016082P06AtanDown ^ 2)) * q11EdgeS003G016082P06AtanH2)) = q11EdgeS003G016082P06AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G016082P06AtanDown ^ 2) 1 4 q11EdgeS003G016082P06AtanH2 q11EdgeS003G016082P06AtanH1 q11EdgeS003G016082P06AtanH2_exact hBridge33
private theorem root158SharedFracBridge_771b0a6c3be1d0e0 : q11EdgeS003G016082P06AtanH0 = N3.frac (1277468152937347781335713971979429877384002493445217417182394774087995609001185060711870527957961215611454913676409385595379) (((495 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS003G016082P06AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G016082P06AtanH0_exact : hsum (-q11EdgeS003G016082P06AtanDown ^ 2) 0 6 = q11EdgeS003G016082P06AtanH0 := by
  have hBridge1 : q11EdgeS003G016082P06AtanDown = N3.frac (-46017316751) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-46017316751 : Int) * (-46017316751 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (2117593440961865196001 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS003G016082P06AtanDown * q11EdgeS003G016082P06AtanDown) = N3.frac (2117593440961865196001) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G016082P06AtanDown ^ 2) = (q11EdgeS003G016082P06AtanDown * q11EdgeS003G016082P06AtanDown) := pow_two q11EdgeS003G016082P06AtanDown
  have hBridge8 : (q11EdgeS003G016082P06AtanDown ^ 2) = N3.frac (2117593440961865196001) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G016082P06AtanDown ^ 2)) = N3.frac (-2117593440961865196001) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (2117593440961865196001) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G016082P06AtanH0 = N3.frac (1277468152937347781335713971979429877384002493445217417182394774087995609001185060711870527957961215611454913676409385595379) (((495 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_771b0a6c3be1d0e0
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G016082P06AtanH1 = N3.frac (352067918822665348935908584532416969403523596122701921921809670816671513458520911725486073269389741) (((495 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_4a456e37678377d2
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((495 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt22 : (((495 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt23 : (-2117593440961865196001 : Int) * (352067918822665348935908584532416969403523596122701921921809670816671513458520911725486073269389741 : Int) * (((495 * 2 ^ 400 : Nat) : Int) : Int) = (-745536715671970543966018162061000409201874005248221668781607399624963897151330629803921915707010949317156450100623625741 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((495 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS003G016082P06AtanDown ^ 2)) * q11EdgeS003G016082P06AtanH1) = N3.frac (-745536715671970543966018162061000409201874005248221668781607399624963897151330629803921915707010949317156450100623625741) (((495 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((495 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt27 : (((495 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt28 : ((1 : Int) * ((495 * 2 ^ 400 : Nat) : Int) + (-745536715671970543966018162061000409201874005248221668781607399624963897151330629803921915707010949317156450100623625741 : Int) * 1) * (((495 * 2 ^ 400 : Nat) : Int) : Int) = (1277468152937347781335713971979429877384002493445217417182394774087995609001185060711870527957961215611454913676409385595379 : Int) * 1 * ((495 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS003G016082P06AtanDown ^ 2)) * q11EdgeS003G016082P06AtanH1)) = N3.frac (1277468152937347781335713971979429877384002493445217417182394774087995609001185060711870527957961215611454913676409385595379) (((495 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((495 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt31 : (((495 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt32 : (1277468152937347781335713971979429877384002493445217417182394774087995609001185060711870527957961215611454913676409385595379 : Int) * ((495 * 2 ^ 400 : Nat) : Int) = (1277468152937347781335713971979429877384002493445217417182394774087995609001185060711870527957961215611454913676409385595379 : Int) * ((495 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS003G016082P06AtanDown ^ 2)) * q11EdgeS003G016082P06AtanH1)) = q11EdgeS003G016082P06AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G016082P06AtanDown ^ 2) 0 5 q11EdgeS003G016082P06AtanH1 q11EdgeS003G016082P06AtanH0 q11EdgeS003G016082P06AtanH1_exact hBridge33
theorem q11EdgeS003G016082P06AtanP0_exact : (q11EdgeS003G016082P06AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS003G016082P06AtanP0 := by
  have hBridge1 : q11EdgeS003G016082P06AtanP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS003G016082P06AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_38fdf8a3bc001c30 : q11EdgeS003G016082P06AtanP1 = N3.frac (2117593440961865196001) (((1 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS003G016082P06AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G016082P06AtanP1_exact : (q11EdgeS003G016082P06AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS003G016082P06AtanP1 := by
  have hBridge1 : q11EdgeS003G016082P06AtanP1 = N3.frac (2117593440961865196001) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_38fdf8a3bc001c30
  have hBridge2 : q11EdgeS003G016082P06AtanP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS003G016082P06AtanDown = N3.frac (-46017316751) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-46017316751 : Int) * (-46017316751 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (2117593440961865196001 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS003G016082P06AtanDown * q11EdgeS003G016082P06AtanDown) = N3.frac (2117593440961865196001) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G016082P06AtanDown ^ 2) = (q11EdgeS003G016082P06AtanDown * q11EdgeS003G016082P06AtanDown) := pow_two q11EdgeS003G016082P06AtanDown
  have hBridge10 : (q11EdgeS003G016082P06AtanDown ^ 2) = N3.frac (2117593440961865196001) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (2117593440961865196001 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (2117593440961865196001 : Int) * 1 * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G016082P06AtanP0 * (q11EdgeS003G016082P06AtanDown ^ 2)) = N3.frac (2117593440961865196001) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (2117593440961865196001 : Int) * ((1 * 2 ^ 80 : Nat) : Int) = (2117593440961865196001 : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G016082P06AtanP0 * (q11EdgeS003G016082P06AtanDown ^ 2)) = q11EdgeS003G016082P06AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G016082P06AtanDown ^ 2) 0 q11EdgeS003G016082P06AtanP0 q11EdgeS003G016082P06AtanP1 q11EdgeS003G016082P06AtanP0_exact hBridge19
private theorem root158SharedFracBridge_184ed46db0f5f8fe : q11EdgeS003G016082P06AtanP2 = N3.frac (4484201981204712459357248322158042146392001) (((1 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS003G016082P06AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G016082P06AtanP2_exact : (q11EdgeS003G016082P06AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS003G016082P06AtanP2 := by
  have hBridge1 : q11EdgeS003G016082P06AtanP2 = N3.frac (4484201981204712459357248322158042146392001) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_184ed46db0f5f8fe
  have hBridge2 : q11EdgeS003G016082P06AtanP1 = N3.frac (2117593440961865196001) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_38fdf8a3bc001c30
  have hBridge3 : q11EdgeS003G016082P06AtanDown = N3.frac (-46017316751) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-46017316751 : Int) * (-46017316751 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (2117593440961865196001 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS003G016082P06AtanDown * q11EdgeS003G016082P06AtanDown) = N3.frac (2117593440961865196001) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G016082P06AtanDown ^ 2) = (q11EdgeS003G016082P06AtanDown * q11EdgeS003G016082P06AtanDown) := pow_two q11EdgeS003G016082P06AtanDown
  have hBridge10 : (q11EdgeS003G016082P06AtanDown ^ 2) = N3.frac (2117593440961865196001) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (2117593440961865196001 : Int) * (2117593440961865196001 : Int) * (((1 * 2 ^ 160 : Nat) : Int) : Int) = (4484201981204712459357248322158042146392001 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G016082P06AtanP1 * (q11EdgeS003G016082P06AtanDown ^ 2)) = N3.frac (4484201981204712459357248322158042146392001) (((1 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (4484201981204712459357248322158042146392001 : Int) * ((1 * 2 ^ 160 : Nat) : Int) = (4484201981204712459357248322158042146392001 : Int) * ((1 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G016082P06AtanP1 * (q11EdgeS003G016082P06AtanDown ^ 2)) = q11EdgeS003G016082P06AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G016082P06AtanDown ^ 2) 1 q11EdgeS003G016082P06AtanP1 q11EdgeS003G016082P06AtanP2 q11EdgeS003G016082P06AtanP1_exact hBridge19
private theorem root158SharedFracBridge_a491ec0e4a3f6962 : q11EdgeS003G016082P06AtanP3 = N3.frac (9495716703347300218580718931277383096315794586511200776843588001) (((1 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS003G016082P06AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G016082P06AtanP3_exact : (q11EdgeS003G016082P06AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS003G016082P06AtanP3 := by
  have hBridge1 : q11EdgeS003G016082P06AtanP3 = N3.frac (9495716703347300218580718931277383096315794586511200776843588001) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_a491ec0e4a3f6962
  have hBridge2 : q11EdgeS003G016082P06AtanP2 = N3.frac (4484201981204712459357248322158042146392001) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_184ed46db0f5f8fe
  have hBridge3 : q11EdgeS003G016082P06AtanDown = N3.frac (-46017316751) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-46017316751 : Int) * (-46017316751 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (2117593440961865196001 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS003G016082P06AtanDown * q11EdgeS003G016082P06AtanDown) = N3.frac (2117593440961865196001) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G016082P06AtanDown ^ 2) = (q11EdgeS003G016082P06AtanDown * q11EdgeS003G016082P06AtanDown) := pow_two q11EdgeS003G016082P06AtanDown
  have hBridge10 : (q11EdgeS003G016082P06AtanDown ^ 2) = N3.frac (2117593440961865196001) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (4484201981204712459357248322158042146392001 : Int) * (2117593440961865196001 : Int) * (((1 * 2 ^ 240 : Nat) : Int) : Int) = (9495716703347300218580718931277383096315794586511200776843588001 : Int) * ((1 * 2 ^ 160 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G016082P06AtanP2 * (q11EdgeS003G016082P06AtanDown ^ 2)) = N3.frac (9495716703347300218580718931277383096315794586511200776843588001) (((1 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (9495716703347300218580718931277383096315794586511200776843588001 : Int) * ((1 * 2 ^ 240 : Nat) : Int) = (9495716703347300218580718931277383096315794586511200776843588001 : Int) * ((1 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G016082P06AtanP2 * (q11EdgeS003G016082P06AtanDown ^ 2)) = q11EdgeS003G016082P06AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G016082P06AtanDown ^ 2) 2 q11EdgeS003G016082P06AtanP2 q11EdgeS003G016082P06AtanP3 q11EdgeS003G016082P06AtanP2_exact hBridge19
private theorem root158SharedFracBridge_efe3e5eef9d2ed9f : q11EdgeS003G016082P06AtanP4 = N3.frac (20108067408240268392612217016876130621997826126019787272513536742980834674701956784001) (((1 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS003G016082P06AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G016082P06AtanP4_exact : (q11EdgeS003G016082P06AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS003G016082P06AtanP4 := by
  have hBridge1 : q11EdgeS003G016082P06AtanP4 = N3.frac (20108067408240268392612217016876130621997826126019787272513536742980834674701956784001) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_efe3e5eef9d2ed9f
  have hBridge2 : q11EdgeS003G016082P06AtanP3 = N3.frac (9495716703347300218580718931277383096315794586511200776843588001) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_a491ec0e4a3f6962
  have hBridge3 : q11EdgeS003G016082P06AtanDown = N3.frac (-46017316751) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-46017316751 : Int) * (-46017316751 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (2117593440961865196001 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS003G016082P06AtanDown * q11EdgeS003G016082P06AtanDown) = N3.frac (2117593440961865196001) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G016082P06AtanDown ^ 2) = (q11EdgeS003G016082P06AtanDown * q11EdgeS003G016082P06AtanDown) := pow_two q11EdgeS003G016082P06AtanDown
  have hBridge10 : (q11EdgeS003G016082P06AtanDown ^ 2) = N3.frac (2117593440961865196001) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (9495716703347300218580718931277383096315794586511200776843588001 : Int) * (2117593440961865196001 : Int) * (((1 * 2 ^ 320 : Nat) : Int) : Int) = (20108067408240268392612217016876130621997826126019787272513536742980834674701956784001 : Int) * ((1 * 2 ^ 240 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G016082P06AtanP3 * (q11EdgeS003G016082P06AtanDown ^ 2)) = N3.frac (20108067408240268392612217016876130621997826126019787272513536742980834674701956784001) (((1 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (20108067408240268392612217016876130621997826126019787272513536742980834674701956784001 : Int) * ((1 * 2 ^ 320 : Nat) : Int) = (20108067408240268392612217016876130621997826126019787272513536742980834674701956784001 : Int) * ((1 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G016082P06AtanP3 * (q11EdgeS003G016082P06AtanDown ^ 2)) = q11EdgeS003G016082P06AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G016082P06AtanDown ^ 2) 3 q11EdgeS003G016082P06AtanP3 q11EdgeS003G016082P06AtanP4 q11EdgeS003G016082P06AtanP3_exact hBridge19
private theorem root158SharedFracBridge_d9c28b386216e1d9 : q11EdgeS003G016082P06AtanP5 = N3.frac (42580711654108644490863321058754058839050423204186531907370098929015739772086373346332789291741353485980001) (((1 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS003G016082P06AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G016082P06AtanP5_exact : (q11EdgeS003G016082P06AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS003G016082P06AtanP5 := by
  have hBridge1 : q11EdgeS003G016082P06AtanP5 = N3.frac (42580711654108644490863321058754058839050423204186531907370098929015739772086373346332789291741353485980001) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_d9c28b386216e1d9
  have hBridge2 : q11EdgeS003G016082P06AtanP4 = N3.frac (20108067408240268392612217016876130621997826126019787272513536742980834674701956784001) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_efe3e5eef9d2ed9f
  have hBridge3 : q11EdgeS003G016082P06AtanDown = N3.frac (-46017316751) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-46017316751 : Int) * (-46017316751 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (2117593440961865196001 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS003G016082P06AtanDown * q11EdgeS003G016082P06AtanDown) = N3.frac (2117593440961865196001) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G016082P06AtanDown ^ 2) = (q11EdgeS003G016082P06AtanDown * q11EdgeS003G016082P06AtanDown) := pow_two q11EdgeS003G016082P06AtanDown
  have hBridge10 : (q11EdgeS003G016082P06AtanDown ^ 2) = N3.frac (2117593440961865196001) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (20108067408240268392612217016876130621997826126019787272513536742980834674701956784001 : Int) * (2117593440961865196001 : Int) * (((1 * 2 ^ 400 : Nat) : Int) : Int) = (42580711654108644490863321058754058839050423204186531907370098929015739772086373346332789291741353485980001 : Int) * ((1 * 2 ^ 320 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G016082P06AtanP4 * (q11EdgeS003G016082P06AtanDown ^ 2)) = N3.frac (42580711654108644490863321058754058839050423204186531907370098929015739772086373346332789291741353485980001) (((1 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (42580711654108644490863321058754058839050423204186531907370098929015739772086373346332789291741353485980001 : Int) * ((1 * 2 ^ 400 : Nat) : Int) = (42580711654108644490863321058754058839050423204186531907370098929015739772086373346332789291741353485980001 : Int) * ((1 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G016082P06AtanP4 * (q11EdgeS003G016082P06AtanDown ^ 2)) = q11EdgeS003G016082P06AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G016082P06AtanDown ^ 2) 4 q11EdgeS003G016082P06AtanP4 q11EdgeS003G016082P06AtanP5 q11EdgeS003G016082P06AtanP4_exact hBridge19
private theorem root158SharedFracBridge_b685b9a0918b3414 : q11EdgeS003G016082P06AtanP6 = N3.frac (90168635710228919182185584860784126734827455648486702331414486101081736780921684033477033228565386945306213030182618267431176001) (((1 * 2 ^ 480 : Nat) : Int)) := by simp only [q11EdgeS003G016082P06AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G016082P06AtanP6_exact : (q11EdgeS003G016082P06AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS003G016082P06AtanP6 := by
  have hBridge1 : q11EdgeS003G016082P06AtanP6 = N3.frac (90168635710228919182185584860784126734827455648486702331414486101081736780921684033477033228565386945306213030182618267431176001) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_b685b9a0918b3414
  have hBridge2 : q11EdgeS003G016082P06AtanP5 = N3.frac (42580711654108644490863321058754058839050423204186531907370098929015739772086373346332789291741353485980001) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_d9c28b386216e1d9
  have hBridge3 : q11EdgeS003G016082P06AtanDown = N3.frac (-46017316751) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-46017316751 : Int) * (-46017316751 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (2117593440961865196001 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS003G016082P06AtanDown * q11EdgeS003G016082P06AtanDown) = N3.frac (2117593440961865196001) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G016082P06AtanDown ^ 2) = (q11EdgeS003G016082P06AtanDown * q11EdgeS003G016082P06AtanDown) := pow_two q11EdgeS003G016082P06AtanDown
  have hBridge10 : (q11EdgeS003G016082P06AtanDown ^ 2) = N3.frac (2117593440961865196001) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (42580711654108644490863321058754058839050423204186531907370098929015739772086373346332789291741353485980001 : Int) * (2117593440961865196001 : Int) * (((1 * 2 ^ 480 : Nat) : Int) : Int) = (90168635710228919182185584860784126734827455648486702331414486101081736780921684033477033228565386945306213030182618267431176001 : Int) * ((1 * 2 ^ 400 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G016082P06AtanP5 * (q11EdgeS003G016082P06AtanDown ^ 2)) = N3.frac (90168635710228919182185584860784126734827455648486702331414486101081736780921684033477033228565386945306213030182618267431176001) (((1 * 2 ^ 480 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (90168635710228919182185584860784126734827455648486702331414486101081736780921684033477033228565386945306213030182618267431176001 : Int) * ((1 * 2 ^ 480 : Nat) : Int) = (90168635710228919182185584860784126734827455648486702331414486101081736780921684033477033228565386945306213030182618267431176001 : Int) * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G016082P06AtanP5 * (q11EdgeS003G016082P06AtanDown ^ 2)) = q11EdgeS003G016082P06AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G016082P06AtanDown ^ 2) 5 q11EdgeS003G016082P06AtanP5 q11EdgeS003G016082P06AtanP6 q11EdgeS003G016082P06AtanP5_exact hBridge19
def q11EdgeS003G016082P06AtanSeries : QI := ⟨((-923877475646754109761956232399682314862385718908227278405006033301992986222224754584296401797200357550279689725705171870472096307576906566702803098439815496897 : Rat) / (6435 * 2 ^ 520)), ((-923877475626665653732847338612439052208922898075890585149369358137475783140846408509459577694734762163142712188272549115439890168029601338176322383351810390847 : Rat) / (6435 * 2 ^ 520))⟩
def q11EdgeS003G016082P06AtanShifted : QI := ⟨((427921813198730699966783410945588993391873276845222174863927747583997394617847143260794595537178884163253925063110659651701229037277979256401221022012155791437976587896897807 : Rat) / (613689422607421875 * 2 ^ 520)), ((427921813200646484428118008221340463592351959599207146731371355993968572042357309279728444346195065353987419709668380104611757973983710128555014424480472986279734731517705969 : Rat) / (613689422607421875 * 2 ^ 520))⟩
def q11EdgeS003G016082P06AtanPositive : QI := ⟨((2880845755150853076996591795759430744540424156676782361538311833530691021412600069664358119610931699144109269718596347668278129948835160643888381572464519034218110944503152911 : Rat) / (613689422607421875 * 2 ^ 520)), ((2880845755152768861468458527316088051207670277280310133678012487723805759797272725660141278909879920715179685887212664746821636791721316044514331497869222481208953625642778353 : Rat) / (613689422607421875 * 2 ^ 520))⟩
def q11EdgeS003G016082P06AtanValue : QI := ⟨((751871206997 : Rat) / 549755813888), ((375935603499 : Rat) / 274877906944)⟩
private theorem root158SharedFracBridge_a14fb5f22aa558c6 : q11EdgeS003G016082P06AtanSeries.lo = N3.frac (-923877475646754109761956232399682314862385718908227278405006033301992986222224754584296401797200357550279689725705171870472096307576906566702803098439815496897) (((6435 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS003G016082P06AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_8e2520fb5472fedb : q11EdgeS003G016082P06AtanSeries.hi = N3.frac (-923877475626665653732847338612439052208922898075890585149369358137475783140846408509459577694734762163142712188272549115439890168029601338176322383351810390847) (((6435 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS003G016082P06AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G016082P06AtanSeries_exact : atser q11EdgeS003G016082P06AtanRatio = q11EdgeS003G016082P06AtanSeries := by
  refine q11Atser082_exact q11EdgeS003G016082P06AtanRatio q11EdgeS003G016082P06AtanDown q11EdgeS003G016082P06AtanUp q11EdgeS003G016082P06AtanH0 q11EdgeS003G016082P06AtanP6 q11EdgeS003G016082P06AtanSeries
    q11EdgeS003G016082P06AtanDown_exact q11EdgeS003G016082P06AtanUp_exact q11EdgeS003G016082P06AtanH0_exact q11EdgeS003G016082P06AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G016082P06AtanDown = N3.frac (-46017316751) (1099511627776) := rfl
  have hBridge5 : q11EdgeS003G016082P06AtanUp = N3.frac (-23008658375) (549755813888) := rfl
  have hBridge6 : q11EdgeS003G016082P06AtanH0 = N3.frac (1277468152937347781335713971979429877384002493445217417182394774087995609001185060711870527957961215611454913676409385595379) (((495 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_771b0a6c3be1d0e0
  have hBridge7 : q11EdgeS003G016082P06AtanP6 = N3.frac (90168635710228919182185584860784126734827455648486702331414486101081736780921684033477033228565386945306213030182618267431176001) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_b685b9a0918b3414
  have hInt8 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : (-46017316751 : Int) * 1 < (0 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 46017316750 rfl
  have hBridge11 : q11EdgeS003G016082P06AtanDown < (0 : Rat) := by simpa only [hBridge4, hBridge1] using N3.lt hInt8 hInt9 hInt10
  have hInt12 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((495 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt14 : (((495 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt15 : (-46017316751 : Int) * (1277468152937347781335713971979429877384002493445217417182394774087995609001185060711870527957961215611454913676409385595379 : Int) * (((495 * 2 ^ 440 : Nat) : Int) : Int) = (-58785656633032843911572635717313763123972734001042371152544370259934381086104679673147311630743102470965326906602692613291852164893629 : Int) * 1099511627776 * ((495 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS003G016082P06AtanDown * q11EdgeS003G016082P06AtanH0) = N3.frac (-58785656633032843911572635717313763123972734001042371152544370259934381086104679673147311630743102470965326906602692613291852164893629) (((495 * 2 ^ 440 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (-q11EdgeS003G016082P06AtanDown) = N3.frac (46017316751) (1099511627776) := (congrArg (fun a : Rat => -a) hBridge4).trans (N3.neg (-46017316751) (1099511627776))
  have hInt18 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (46017316751 : Int) * (90168635710228919182185584860784126734827455648486702331414486101081736780921684033477033228565386945306213030182618267431176001 : Int) * (((1 * 2 ^ 520 : Nat) : Int) : Int) = (4149318670483134024727013935004893398189482409907816694996150584783365285188880227892851925962645592377036317698197068186899253130446492751 : Int) * 1099511627776 * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge22 : ((-q11EdgeS003G016082P06AtanDown) * q11EdgeS003G016082P06AtanP6) = N3.frac (4149318670483134024727013935004893398189482409907816694996150584783365285188880227892851925962645592377036317698197068186899253130446492751) (((1 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hBridge23 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt24 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt27 : (13 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (4149318670483134024727013935004893398189482409907816694996150584783365285188880227892851925962645592377036317698197068186899253130446492751 : Int) * 1 * (((13 * 2 ^ 520 : Nat) : Int) : Int) = (4149318670483134024727013935004893398189482409907816694996150584783365285188880227892851925962645592377036317698197068186899253130446492751 : Int) * ((1 * 2 ^ 520 : Nat) : Int) * (13 : Int) := rfl
  have hBridge29 : (((-q11EdgeS003G016082P06AtanDown) * q11EdgeS003G016082P06AtanP6) / (13 : Rat)) = N3.frac (4149318670483134024727013935004893398189482409907816694996150584783365285188880227892851925962645592377036317698197068186899253130446492751) (((13 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge22 hBridge23).trans (N3.div hInt24 hInt27 hInt25 hInt26 hInt28)
  have hInt30 : (((495 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt31 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt32 : (((6435 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt33 : ((-58785656633032843911572635717313763123972734001042371152544370259934381086104679673147311630743102470965326906602692613291852164893629 : Int) * ((13 * 2 ^ 520 : Nat) : Int) - (4149318670483134024727013935004893398189482409907816694996150584783365285188880227892851925962645592377036317698197068186899253130446492751 : Int) * ((495 * 2 ^ 440 : Nat) : Int)) * (((6435 * 2 ^ 520 : Nat) : Int) : Int) = (-923877475646754109761956232399682314862385718908227278405006033301992986222224754584296401797200357550279689725705171870472096307576906566702803098439815496897 : Int) * ((495 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge34 : ((q11EdgeS003G016082P06AtanDown * q11EdgeS003G016082P06AtanH0) - (((-q11EdgeS003G016082P06AtanDown) * q11EdgeS003G016082P06AtanP6) / (13 : Rat))) = N3.frac (-923877475646754109761956232399682314862385718908227278405006033301992986222224754584296401797200357550279689725705171870472096307576906566702803098439815496897) (((6435 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge29).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (((495 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt36 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt37 : (((6435 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt38 : ((-58785656633032843911572635717313763123972734001042371152544370259934381086104679673147311630743102470965326906602692613291852164893629 : Int) * ((13 * 2 ^ 520 : Nat) : Int) + (4149318670483134024727013935004893398189482409907816694996150584783365285188880227892851925962645592377036317698197068186899253130446492751 : Int) * ((495 * 2 ^ 440 : Nat) : Int)) * (((6435 * 2 ^ 520 : Nat) : Int) : Int) = (-923877475646754105654130748621379630382641923253382814197418447493254458176035675648764769460208931936356283022686035417206141786361809061672542499297787673407 : Int) * ((495 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge39 : ((q11EdgeS003G016082P06AtanDown * q11EdgeS003G016082P06AtanH0) + (((-q11EdgeS003G016082P06AtanDown) * q11EdgeS003G016082P06AtanP6) / (13 : Rat))) = N3.frac (-923877475646754105654130748621379630382641923253382814197418447493254458176035675648764769460208931936356283022686035417206141786361809061672542499297787673407) (((6435 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge29).trans (N3.add hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt43 : ((-23008658375 : Int) * 1099511627776 - (-46017316751 : Int) * 549755813888) * (1099511627776 : Int) = (1 : Int) * 549755813888 * 1099511627776 := rfl
  have hBridge44 : (q11EdgeS003G016082P06AtanUp - q11EdgeS003G016082P06AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (((6435 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt46 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (((6435 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt48 : ((-923877475646754105654130748621379630382641923253382814197418447493254458176035675648764769460208931936356283022686035417206141786361809061672542499297787673407 : Int) * 1099511627776 + (1 : Int) * ((6435 * 2 ^ 520 : Nat) : Int)) * (((6435 * 2 ^ 520 : Nat) : Int) : Int) = (-923877475626665653732847338612439052208922898075890585149369358137475783140846408509459577694734762163142712188272549115439890168029601338176322383351810390847 : Int) * ((6435 * 2 ^ 520 : Nat) : Int) * 1099511627776 := rfl
  have hBridge49 : (((q11EdgeS003G016082P06AtanDown * q11EdgeS003G016082P06AtanH0) + (((-q11EdgeS003G016082P06AtanDown) * q11EdgeS003G016082P06AtanP6) / (13 : Rat))) + (q11EdgeS003G016082P06AtanUp - q11EdgeS003G016082P06AtanDown)) = N3.frac (-923877475626665653732847338612439052208922898075890585149369358137475783140846408509459577694734762163142712188272549115439890168029601338176322383351810390847) (((6435 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge39 hBridge44).trans (N3.add hInt45 hInt46 hInt47 hInt48)
  have hInt50 : (2 : Nat) * 6 + 1 = 13 := rfl
  have hBridge51 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt50
  have hBridge52 : q11EdgeS003G016082P06AtanSeries.lo = N3.frac (-923877475646754109761956232399682314862385718908227278405006033301992986222224754584296401797200357550279689725705171870472096307576906566702803098439815496897) (((6435 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_a14fb5f22aa558c6
  have hBridge53 : q11EdgeS003G016082P06AtanSeries.hi = N3.frac (-923877475626665653732847338612439052208922898075890585149369358137475783140846408509459577694734762163142712188272549115439890168029601338176322383351810390847) (((6435 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_8e2520fb5472fedb
  have hInt54 : (((6435 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt55 : (((6435 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt56 : (-923877475646754109761956232399682314862385718908227278405006033301992986222224754584296401797200357550279689725705171870472096307576906566702803098439815496897 : Int) * ((6435 * 2 ^ 520 : Nat) : Int) = (-923877475646754109761956232399682314862385718908227278405006033301992986222224754584296401797200357550279689725705171870472096307576906566702803098439815496897 : Int) * ((6435 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge57 : ((q11EdgeS003G016082P06AtanDown * q11EdgeS003G016082P06AtanH0) - (((-q11EdgeS003G016082P06AtanDown) * q11EdgeS003G016082P06AtanP6) / (13 : Rat))) = q11EdgeS003G016082P06AtanSeries.lo := by simpa only [hBridge34, hBridge52] using N3.eq hInt54 hInt55 hInt56
  have hInt58 : (((6435 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt59 : (((6435 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt60 : (-923877475626665653732847338612439052208922898075890585149369358137475783140846408509459577694734762163142712188272549115439890168029601338176322383351810390847 : Int) * ((6435 * 2 ^ 520 : Nat) : Int) = (-923877475626665653732847338612439052208922898075890585149369358137475783140846408509459577694734762163142712188272549115439890168029601338176322383351810390847 : Int) * ((6435 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge61 : (((q11EdgeS003G016082P06AtanDown * q11EdgeS003G016082P06AtanH0) + (((-q11EdgeS003G016082P06AtanDown) * q11EdgeS003G016082P06AtanP6) / (13 : Rat))) + (q11EdgeS003G016082P06AtanUp - q11EdgeS003G016082P06AtanDown)) = q11EdgeS003G016082P06AtanSeries.hi := by simpa only [hBridge49, hBridge53] using N3.eq hInt58 hInt59 hInt60
  simp only [q11QIFields082, q11AtserFinish082, abs_of_neg hBridge11, nAtan, hBridge51]
  exact ⟨hBridge57, hBridge61⟩
private theorem root158SharedFracBridge_3df5481de3b0b9e6 : q11EdgeS003G016082P06AtanShifted.lo = N3.frac (427921813198730699966783410945588993391873276845222174863927747583997394617847143260794595537178884163253925063110659651701229037277979256401221022012155791437976587896897807) (((613689422607421875 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS003G016082P06AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_7c2619078dab6842 : q11EdgeS003G016082P06AtanShifted.hi = N3.frac (427921813200646484428118008221340463592351959599207146731371355993968572042357309279728444346195065353987419709668380104611757973983710128555014424480472986279734731517705969) (((613689422607421875 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS003G016082P06AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G016082P06AtanShifted_exact : atanS q11EdgeS003G016082P06AtanReduced = q11EdgeS003G016082P06AtanShifted := by
  refine q11AtanS082_exact q11EdgeS003G016082P06AtanReduced q11EdgeS003G016082P06AtanRatio q11EdgeS003G016082P06AtanIndex q11EdgeS003G016082P06AtanSeries q11EdgeS003G016082P06AtanShifted
    q11EdgeS003G016082P06AtanIndex_exact q11EdgeS003G016082P06AtanRatio_exact q11EdgeS003G016082P06AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt4 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge5 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt4
  have hBridge6 : (atTab 1).lo = N3.frac (244978663126864154172) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge7 : (atTab 1).hi = N3.frac (244978663126864154174) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge8 : q11EdgeS003G016082P06AtanSeries.lo = N3.frac (-923877475646754109761956232399682314862385718908227278405006033301992986222224754584296401797200357550279689725705171870472096307576906566702803098439815496897) (((6435 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_a14fb5f22aa558c6
  have hBridge9 : q11EdgeS003G016082P06AtanSeries.hi = N3.frac (-923877475626665653732847338612439052208922898075890585149369358137475783140846408509459577694734762163142712188272549115439890168029601338176322383351810390847) (((6435 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_8e2520fb5472fedb
  have hInt10 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (((6435 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt12 : (((613689422607421875 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 613689422607421875 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 613689422607421874)
  have hInt13 : ((244978663126864154172 : Int) * ((6435 * 2 ^ 520 : Nat) : Int) + (-923877475646754109761956232399682314862385718908227278405006033301992986222224754584296401797200357550279689725705171870472096307576906566702803098439815496897 : Int) * 1000000000000000000000) * (((613689422607421875 * 2 ^ 520 : Nat) : Int) : Int) = (427921813198730699966783410945588993391873276845222174863927747583997394617847143260794595537178884163253925063110659651701229037277979256401221022012155791437976587896897807 : Int) * 1000000000000000000000 * ((6435 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge14 : ((atTab 1).lo + q11EdgeS003G016082P06AtanSeries.lo) = N3.frac (427921813198730699966783410945588993391873276845222174863927747583997394617847143260794595537178884163253925063110659651701229037277979256401221022012155791437976587896897807) (((613689422607421875 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge6 hBridge8).trans (N3.add hInt10 hInt11 hInt12 hInt13)
  have hInt15 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (((6435 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt17 : (((613689422607421875 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 613689422607421875 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 613689422607421874)
  have hInt18 : ((244978663126864154174 : Int) * ((6435 * 2 ^ 520 : Nat) : Int) + (-923877475626665653732847338612439052208922898075890585149369358137475783140846408509459577694734762163142712188272549115439890168029601338176322383351810390847 : Int) * 1000000000000000000000) * (((613689422607421875 * 2 ^ 520 : Nat) : Int) : Int) = (427921813200646484428118008221340463592351959599207146731371355993968572042357309279728444346195065353987419709668380104611757973983710128555014424480472986279734731517705969 : Int) * 1000000000000000000000 * ((6435 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge19 : ((atTab 1).hi + q11EdgeS003G016082P06AtanSeries.hi) = N3.frac (427921813200646484428118008221340463592351959599207146731371355993968572042357309279728444346195065353987419709668380104611757973983710128555014424480472986279734731517705969) (((613689422607421875 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge7 hBridge9).trans (N3.add hInt15 hInt16 hInt17 hInt18)
  have hBridge20 : q11EdgeS003G016082P06AtanShifted.lo = N3.frac (427921813198730699966783410945588993391873276845222174863927747583997394617847143260794595537178884163253925063110659651701229037277979256401221022012155791437976587896897807) (((613689422607421875 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_3df5481de3b0b9e6
  have hBridge21 : q11EdgeS003G016082P06AtanShifted.hi = N3.frac (427921813200646484428118008221340463592351959599207146731371355993968572042357309279728444346195065353987419709668380104611757973983710128555014424480472986279734731517705969) (((613689422607421875 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_7c2619078dab6842
  have hInt22 : (((613689422607421875 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 613689422607421875 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 613689422607421874)
  have hInt23 : (((613689422607421875 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 613689422607421875 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 613689422607421874)
  have hInt24 : (427921813198730699966783410945588993391873276845222174863927747583997394617847143260794595537178884163253925063110659651701229037277979256401221022012155791437976587896897807 : Int) * ((613689422607421875 * 2 ^ 520 : Nat) : Int) = (427921813198730699966783410945588993391873276845222174863927747583997394617847143260794595537178884163253925063110659651701229037277979256401221022012155791437976587896897807 : Int) * ((613689422607421875 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge25 : ((atTab 1).lo + q11EdgeS003G016082P06AtanSeries.lo) = q11EdgeS003G016082P06AtanShifted.lo := by simpa only [hBridge14, hBridge20] using N3.eq hInt22 hInt23 hInt24
  have hInt26 : (((613689422607421875 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 613689422607421875 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 613689422607421874)
  have hInt27 : (((613689422607421875 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 613689422607421875 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 613689422607421874)
  have hInt28 : (427921813200646484428118008221340463592351959599207146731371355993968572042357309279728444346195065353987419709668380104611757973983710128555014424480472986279734731517705969 : Int) * ((613689422607421875 * 2 ^ 520 : Nat) : Int) = (427921813200646484428118008221340463592351959599207146731371355993968572042357309279728444346195065353987419709668380104611757973983710128555014424480472986279734731517705969 : Int) * ((613689422607421875 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge29 : ((atTab 1).hi + q11EdgeS003G016082P06AtanSeries.hi) = q11EdgeS003G016082P06AtanShifted.hi := by simpa only [hBridge19, hBridge21] using N3.eq hInt26 hInt27 hInt28
  simp only [q11QIFields082, q11EdgeS003G016082P06AtanIndex, add]
  exact ⟨hBridge25, hBridge29⟩
private theorem root158SharedFracBridge_87696a390a78fb3e : q11EdgeS003G016082P06AtanPositive.lo = N3.frac (2880845755150853076996591795759430744540424156676782361538311833530691021412600069664358119610931699144109269718596347668278129948835160643888381572464519034218110944503152911) (((613689422607421875 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS003G016082P06AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_a61c88b97ab67955 : q11EdgeS003G016082P06AtanPositive.hi = N3.frac (2880845755152768861468458527316088051207670277280310133678012487723805759797272725660141278909879920715179685887212664746821636791721316044514331497869222481208953625642778353) (((613689422607421875 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS003G016082P06AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G016082P06AtanPositive_exact : atanP q11EdgeS003G016082P06AtanMagnitude = q11EdgeS003G016082P06AtanPositive := by
  refine q11AtanP082_exact q11EdgeS003G016082P06AtanMagnitude q11EdgeS003G016082P06AtanReduced q11EdgeS003G016082P06AtanShifted q11EdgeS003G016082P06AtanPositive
    q11EdgeS003G016082P06AtanReduced_exact q11EdgeS003G016082P06AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G016082P06AtanMagnitude = N3.frac (108473286049269179889) (22344647806250000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (22344647806250000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 22344647806249999999 rfl
  have hInt7 : (1 : Int) * 22344647806250000000 < (108473286049269179889 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 86128638243019179888 rfl
  have hBridge8 : (1 : Rat) < q11EdgeS003G016082P06AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS003G016082P06AtanShifted.lo = N3.frac (427921813198730699966783410945588993391873276845222174863927747583997394617847143260794595537178884163253925063110659651701229037277979256401221022012155791437976587896897807) (((613689422607421875 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_3df5481de3b0b9e6
  have hBridge24 : q11EdgeS003G016082P06AtanShifted.hi = N3.frac (427921813200646484428118008221340463592351959599207146731371355993968572042357309279728444346195065353987419709668380104611757973983710128555014424480472986279734731517705969) (((613689422607421875 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_7c2619078dab6842
  have hInt25 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (((613689422607421875 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 613689422607421875 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 613689422607421874)
  have hInt32 : (((613689422607421875 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 613689422607421875 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 613689422607421874)
  have hInt33 : ((157079632679489661923 : Int) * ((613689422607421875 * 2 ^ 520 : Nat) : Int) - (427921813200646484428118008221340463592351959599207146731371355993968572042357309279728444346195065353987419709668380104611757973983710128555014424480472986279734731517705969 : Int) * 100000000000000000000) * (((613689422607421875 * 2 ^ 520 : Nat) : Int) : Int) = (2880845755150853076996591795759430744540424156676782361538311833530691021412600069664358119610931699144109269718596347668278129948835160643888381572464519034218110944503152911 : Int) * 100000000000000000000 * ((613689422607421875 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS003G016082P06AtanShifted.hi) = N3.frac (2880845755150853076996591795759430744540424156676782361538311833530691021412600069664358119610931699144109269718596347668278129948835160643888381572464519034218110944503152911) (((613689422607421875 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (((613689422607421875 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 613689422607421875 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 613689422607421874)
  have hInt42 : (((613689422607421875 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 613689422607421875 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 613689422607421874)
  have hInt43 : ((314159265358979323847 : Int) * ((613689422607421875 * 2 ^ 520 : Nat) : Int) - (427921813198730699966783410945588993391873276845222174863927747583997394617847143260794595537178884163253925063110659651701229037277979256401221022012155791437976587896897807 : Int) * 200000000000000000000) * (((613689422607421875 * 2 ^ 520 : Nat) : Int) : Int) = (2880845755152768861468458527316088051207670277280310133678012487723805759797272725660141278909879920715179685887212664746821636791721316044514331497869222481208953625642778353 : Int) * 200000000000000000000 * ((613689422607421875 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS003G016082P06AtanShifted.lo) = N3.frac (2880845755152768861468458527316088051207670277280310133678012487723805759797272725660141278909879920715179685887212664746821636791721316044514331497869222481208953625642778353) (((613689422607421875 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS003G016082P06AtanPositive.lo = N3.frac (2880845755150853076996591795759430744540424156676782361538311833530691021412600069664358119610931699144109269718596347668278129948835160643888381572464519034218110944503152911) (((613689422607421875 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_87696a390a78fb3e
  have hBridge46 : q11EdgeS003G016082P06AtanPositive.hi = N3.frac (2880845755152768861468458527316088051207670277280310133678012487723805759797272725660141278909879920715179685887212664746821636791721316044514331497869222481208953625642778353) (((613689422607421875 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_a61c88b97ab67955
  have hInt47 : (((613689422607421875 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 613689422607421875 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 613689422607421874)
  have hInt48 : (((613689422607421875 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 613689422607421875 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 613689422607421874)
  have hInt49 : (2880845755150853076996591795759430744540424156676782361538311833530691021412600069664358119610931699144109269718596347668278129948835160643888381572464519034218110944503152911 : Int) * ((613689422607421875 * 2 ^ 520 : Nat) : Int) = (2880845755150853076996591795759430744540424156676782361538311833530691021412600069664358119610931699144109269718596347668278129948835160643888381572464519034218110944503152911 : Int) * ((613689422607421875 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS003G016082P06AtanShifted.hi) = q11EdgeS003G016082P06AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((613689422607421875 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 613689422607421875 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 613689422607421874)
  have hInt52 : (((613689422607421875 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 613689422607421875 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 613689422607421874)
  have hInt53 : (2880845755152768861468458527316088051207670277280310133678012487723805759797272725660141278909879920715179685887212664746821636791721316044514331497869222481208953625642778353 : Int) * ((613689422607421875 * 2 ^ 520 : Nat) : Int) = (2880845755152768861468458527316088051207670277280310133678012487723805759797272725660141278909879920715179685887212664746821636791721316044514331497869222481208953625642778353 : Int) * ((613689422607421875 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS003G016082P06AtanShifted.lo) = q11EdgeS003G016082P06AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS003G016082P06AtanValue_exact : atanI q11EdgeS003G016082P06AtanArgument = q11EdgeS003G016082P06AtanValue := by
  refine q11AtanI082_exact q11EdgeS003G016082P06AtanArgument q11EdgeS003G016082P06AtanMagnitude q11EdgeS003G016082P06AtanPositive q11EdgeS003G016082P06AtanValue
    q11EdgeS003G016082P06AtanMagnitude_exact q11EdgeS003G016082P06AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G016082P06AtanArgument = N3.frac (108473286049269179889) (22344647806250000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (22344647806250000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 22344647806249999999 rfl
  have hInt7 : (0 : Int) * 22344647806250000000 ≤ (108473286049269179889 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 108473286049269179889 rfl
  have hBridge8 : (0 : Rat) ≤ q11EdgeS003G016082P06AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS003G016082P06AtanPositive.lo = N3.frac (2880845755150853076996591795759430744540424156676782361538311833530691021412600069664358119610931699144109269718596347668278129948835160643888381572464519034218110944503152911) (((613689422607421875 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_87696a390a78fb3e
  have hBridge10 : q11EdgeS003G016082P06AtanPositive.hi = N3.frac (2880845755152768861468458527316088051207670277280310133678012487723805759797272725660141278909879920715179685887212664746821636791721316044514331497869222481208953625642778353) (((613689422607421875 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_a61c88b97ab67955
  have hInt11 : 0 < ((613689422607421875 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 613689422607421875 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 613689422607421874)
  have hInt12 : (1503742413994 : Int) * ((613689422607421875 * 2 ^ 520 : Nat) : Int) ≤ (2880845755150853076996591795759430744540424156676782361538311833530691021412600069664358119610931699144109269718596347668278129948835160643888381572464519034218110944503152911 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 1833637215408356626487701907499298977305714622666750616970956106509326606403741938232658300049710170980649172146941856070024653572416123649593857917887344010422456737842855936 rfl
  have hInt13 : (2880845755150853076996591795759430744540424156676782361538311833530691021412600069664358119610931699144109269718596347668278129948835160643888381572464519034218110944503152911 : Int) * 1099511627776 < ((1503742413994 : Int)+1) * ((613689422607421875 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 272789640772810666865785662409261077145694533961961575061541888860535491582666137834726004362009154145946409089143049624406651014861126780223049585876111989577543262157144063 rfl
  have hBridge14 : (rdn q11EdgeS003G016082P06AtanPositive.lo) = N3.frac (1503742413994) 1099511627776 := root129_rdn_cert (1503742413994 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((613689422607421875 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 613689422607421875 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 613689422607421874)
  have hInt16 : ((1503742413996 : Int)-1) * ((613689422607421875 * 2 ^ 520 : Nat) : Int) < (2880845755152768861468458527316088051207670277280310133678012487723805759797272725660141278909879920715179685887212664746821636791721316044514331497869222481208953625642778353 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 1833637662357363824335315960698538570860337739383127190182123964007285351258161534879744099985940198127129667534377002432744759381870485007768212981583453316188161206206332927 rfl
  have hInt17 : (2880845755152768861468458527316088051207670277280310133678012487723805759797272725660141278909879920715179685887212664746821636791721316044514331497869222481208953625642778353 : Int) * 1099511627776 ≤ (1503742413996 : Int) * ((613689422607421875 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 272789193823803469018171609210021483591071417245585001850374031362576746728246541187640204425779126999465913701707903261686545205406765422048694522180002683811838793793667072 rfl
  have hBridge18 : (rup q11EdgeS003G016082P06AtanPositive.hi) = N3.frac (1503742413996) 1099511627776 := root129_rup_cert (1503742413996 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS003G016082P06AtanValue.lo = N3.frac (751871206997) (549755813888) := rfl
  have hBridge20 : q11EdgeS003G016082P06AtanValue.hi = N3.frac (375935603499) (274877906944) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1503742413994 : Int) * 549755813888 = (751871206997 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn q11EdgeS003G016082P06AtanPositive.lo) = q11EdgeS003G016082P06AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1503742413996 : Int) * 274877906944 = (375935603499 : Int) * 1099511627776 := rfl
  have hBridge28 : (rup q11EdgeS003G016082P06AtanPositive.hi) = q11EdgeS003G016082P06AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS003G016082P06 : EV := ⟨⟨((-578395474931 : Rat) / 1099511627776), ((-36149717183 : Rat) / 68719476736)⟩, ⟨((22917523395 : Rat) / 68719476736), ((366680374321 : Rat) / 1099511627776)⟩, ⟨((751871206997 : Rat) / 549755813888), ((375935603499 : Rat) / 274877906944)⟩⟩
theorem q11EdgeS003G016082P06AtU_exact : edge q11EdgeS003G016082P06U q11EdgeS003G016082Y = q11EdgeS003G016082P06 := by
  refine q11Edge082_exact q11EdgeS003G016082P06U q11EdgeS003G016082Y q11EdgeS003G016082P06LogArgument q11EdgeS003G016082P06AtanArgument q11EdgeS003G016082P06LogValue q11EdgeS003G016082P06AtanValue q11EdgeS003G016082P06
    q11EdgeS003G016082P06LogArgument_exact q11EdgeS003G016082P06AtanArgument_exact q11EdgeS003G016082P06LogValue_exact q11EdgeS003G016082P06AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G016082P06U = N3.frac (108473286049269179889) (79343669753721805000) := rfl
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
  have hInt18 : (0 : Int) * 79343669753721805000 ≤ (108473286049269179889 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 108473286049269179889 rfl
  have hBridge19 : (0 : Rat) ≤ q11EdgeS003G016082P06U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt21 : 0 < (15868733950744361 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 15868733950744360 rfl
  have hInt22 : (0 : Int) * 15868733950744361 ≤ (4468929561250000 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 4468929561250000 rfl
  have hBridge23 : (0 : Rat) ≤ q11EdgeS003G016082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS003G016082P06LogValue.lo = N3.frac (22917523395) (34359738368) := rfl
  have hBridge25 : q11EdgeS003G016082P06LogValue.hi = N3.frac (366680374321) (549755813888) := rfl
  have hInt26 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) * (22917523395 : Int) * (68719476736 : Int) = (22917523395 : Int) * 2 * 34359738368 := rfl
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS003G016082P06LogValue.lo) = N3.frac (22917523395) (68719476736) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1 : Int) * (366680374321 : Int) * (1099511627776 : Int) = (366680374321 : Int) * 2 * 549755813888 := rfl
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS003G016082P06LogValue.hi) = N3.frac (366680374321) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS003G016082P06AtanValue.lo = N3.frac (751871206997) (549755813888) := rfl
  have hBridge37 : q11EdgeS003G016082P06AtanValue.hi = N3.frac (375935603499) (274877906944) := rfl
  have hInt38 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : ((22917523395 : Int) * 1 - (1 : Int) * 68719476736) * (68719476736 : Int) = (-45801953341 : Int) * 68719476736 * 1 := rfl
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G016082P06LogValue.lo) - (1 : Rat)) = N3.frac (-45801953341) (68719476736) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (79343669753721805000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt44 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (5452455467789752428113428480000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (108473286049269179889 : Int) * (-45801953341 : Int) * (5452455467789752428113428480000 : Int) = (-4968288386373573204425313559149 : Int) * 79343669753721805000 * 68719476736 := rfl
  have hBridge47 : (q11EdgeS003G016082P06U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G016082P06LogValue.lo) - (1 : Rat))) = N3.frac (-4968288386373573204425313559149) (5452455467789752428113428480000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (15868733950744361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt50 : (545245546778975242811342848 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (4468929561250000 : Int) * (751871206997 : Int) * (545245546778975242811342848 : Int) = (210003716450100696254140625 : Int) * 15868733950744361 * 549755813888 := rfl
  have hBridge52 : (q11EdgeS003G016082Y * q11EdgeS003G016082P06AtanValue.lo) = N3.frac (210003716450100696254140625) (545245546778975242811342848) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (5452455467789752428113428480000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (545245546778975242811342848 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt55 : (5452455467789752428113428480000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt56 : ((-4968288386373573204425313559149 : Int) * 545245546778975242811342848 + (210003716450100696254140625 : Int) * 5452455467789752428113428480000) * (5452455467789752428113428480000 : Int) = (-2868251221872566241883907309149 : Int) * 5452455467789752428113428480000 * 545245546778975242811342848 := rfl
  have hBridge57 : ((q11EdgeS003G016082P06U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G016082P06LogValue.lo) - (1 : Rat))) + (q11EdgeS003G016082Y * q11EdgeS003G016082P06AtanValue.lo)) = N3.frac (-2868251221872566241883907309149) (5452455467789752428113428480000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt59 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt60 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt61 : ((366680374321 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (-732831253455 : Int) * 1099511627776 * 1 := rfl
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G016082P06LogValue.hi) - (1 : Rat)) = N3.frac (-732831253455) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (79343669753721805000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt64 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt65 : (17447857496927207769962971136000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt66 : (108473286049269179889 : Int) * (-732831253455 : Int) * (17447857496927207769962971136000 : Int) = (-15898522836373739596951149553299 : Int) * 79343669753721805000 * 1099511627776 := rfl
  have hBridge67 : (q11EdgeS003G016082P06U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G016082P06LogValue.hi) - (1 : Rat))) = N3.frac (-15898522836373739596951149553299) (17447857496927207769962971136000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (15868733950744361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : (272622773389487621405671424 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt71 : (4468929561250000 : Int) * (375935603499 : Int) * (272622773389487621405671424 : Int) = (105001858225190002175859375 : Int) * 15868733950744361 * 274877906944 := rfl
  have hBridge72 : (q11EdgeS003G016082Y * q11EdgeS003G016082P06AtanValue.hi) = N3.frac (105001858225190002175859375) (272622773389487621405671424) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (17447857496927207769962971136000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (272622773389487621405671424 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (17447857496927207769962971136000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : ((-15898522836373739596951149553299 : Int) * 272622773389487621405671424 + (105001858225190002175859375 : Int) * 17447857496927207769962971136000) * (17447857496927207769962971136000 : Int) = (-9178403909961579457696149553299 : Int) * 17447857496927207769962971136000 * 272622773389487621405671424 := rfl
  have hBridge77 : ((q11EdgeS003G016082P06U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G016082P06LogValue.hi) - (1 : Rat))) + (q11EdgeS003G016082Y * q11EdgeS003G016082P06AtanValue.hi)) = N3.frac (-9178403909961579457696149553299) (17447857496927207769962971136000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (5452455467789752428113428480000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt79 : (-578395474931 : Int) * 5452455467789752428113428480000 ≤ (-2868251221872566241883907309149 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 775385061415027726780387557376 rfl
  have hInt80 : (-2868251221872566241883907309149 : Int) * 1099511627776 < ((-578395474931 : Int)+1) * 5452455467789752428113428480000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 4677070406374724701333040922623 rfl
  have hBridge81 : (rdn ((q11EdgeS003G016082P06U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G016082P06LogValue.lo) - (1 : Rat))) + (q11EdgeS003G016082Y * q11EdgeS003G016082P06AtanValue.lo))) = N3.frac (-578395474931) 1099511627776 := root129_rdn_cert (-578395474931 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (17447857496927207769962971136000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt83 : ((-578395474928 : Int)-1) * 17447857496927207769962971136000 < (-9178403909961579457696149553299 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1266325098134944795319888510975 rfl
  have hInt84 : (-9178403909961579457696149553299 : Int) * 1099511627776 ≤ (-578395474928 : Int) * 17447857496927207769962971136000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 16181532398792262974643082625024 rfl
  have hBridge85 : (rup ((q11EdgeS003G016082P06U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G016082P06LogValue.hi) - (1 : Rat))) + (q11EdgeS003G016082Y * q11EdgeS003G016082P06AtanValue.hi))) = N3.frac (-578395474928) 1099511627776 := root129_rup_cert (-578395474928 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS003G016082P06.g.lo = N3.frac (-578395474931) (1099511627776) := rfl
  have hInt87 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (-578395474931 : Int) * 1099511627776 = (-578395474931 : Int) * 1099511627776 := rfl
  have hBridge90 : (rdn ((q11EdgeS003G016082P06U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G016082P06LogValue.lo) - (1 : Rat))) + (q11EdgeS003G016082Y * q11EdgeS003G016082P06AtanValue.lo))) = q11EdgeS003G016082P06.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS003G016082P06.g.hi = N3.frac (-36149717183) (68719476736) := rfl
  have hInt92 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (-578395474928 : Int) * 68719476736 = (-36149717183 : Int) * 1099511627776 := rfl
  have hBridge95 : (rup ((q11EdgeS003G016082P06U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G016082P06LogValue.hi) - (1 : Rat))) + (q11EdgeS003G016082Y * q11EdgeS003G016082P06AtanValue.hi))) = q11EdgeS003G016082P06.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS003G016082P06.l.lo = N3.frac (22917523395) (68719476736) := rfl
  have hInt97 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (22917523395 : Int) * 68719476736 = (22917523395 : Int) * 68719476736 := rfl
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS003G016082P06LogValue.lo) = q11EdgeS003G016082P06.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS003G016082P06.l.hi = N3.frac (366680374321) (1099511627776) := rfl
  have hInt102 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (366680374321 : Int) * 1099511627776 = (366680374321 : Int) * 1099511627776 := rfl
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS003G016082P06LogValue.hi) = q11EdgeS003G016082P06.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS003G016082P06.a.lo = N3.frac (751871206997) (549755813888) := rfl
  have hInt107 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (751871206997 : Int) * 549755813888 = (751871206997 : Int) * 549755813888 := rfl
  have hBridge110 : q11EdgeS003G016082P06AtanValue.lo = q11EdgeS003G016082P06.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS003G016082P06.a.hi = N3.frac (375935603499) (274877906944) := rfl
  have hInt112 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt113 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt114 : (375935603499 : Int) * 274877906944 = (375935603499 : Int) * 274877906944 := rfl
  have hBridge115 : q11EdgeS003G016082P06AtanValue.hi = q11EdgeS003G016082P06.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS003G016082P06_exact : edge (q11EdgeS003G016082X - pinnedEdge 6) q11EdgeS003G016082Y = q11EdgeS003G016082P06 := by
  rw [q11EdgeS003G016082P06U_exact]
  exact q11EdgeS003G016082P06AtU_exact

end Li2Lean.P0.Q11Data
end
