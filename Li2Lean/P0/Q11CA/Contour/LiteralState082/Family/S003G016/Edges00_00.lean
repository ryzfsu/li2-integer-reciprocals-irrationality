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
def q11EdgeS003G016082P00U : Rat := ((167981038364560533639 : Rat) / 79343669753721805000)
def q11EdgeS003G016082P00LogArgument : Rat := ((28716912535621310779469719751152450582321 : Rat) / 6295417929987668396101649332458025000000)
def q11EdgeS003G016082P00AtanArgument : Rat := ((167981038364560533639 : Rat) / 22344647806250000000)
theorem q11EdgeS003G016082P00U_exact : q11EdgeS003G016082X - pinnedEdge 0 = q11EdgeS003G016082P00U := by
  have hBridge1 : q11EdgeS003G016082X = N3.frac (187816955802990984889) (79343669753721805000) := rfl
  have hBridge2 : pinnedEdge 0 = N3.frac (8) (32) := by simp only [pinnedEdge, pinnedEdge32Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (79343669753721805000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (32 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (79343669753721805000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((187816955802990984889 : Int) * 32 - (8 : Int) * 79343669753721805000) * (79343669753721805000 : Int) = (167981038364560533639 : Int) * 79343669753721805000 * 32 := rfl
  have hBridge7 : (q11EdgeS003G016082X - pinnedEdge 0) = N3.frac (167981038364560533639) (79343669753721805000) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS003G016082P00U = N3.frac (167981038364560533639) (79343669753721805000) := rfl
  have hInt9 : (79343669753721805000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (79343669753721805000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (167981038364560533639 : Int) * 79343669753721805000 = (167981038364560533639 : Int) * 79343669753721805000 := rfl
  have hBridge12 : (q11EdgeS003G016082X - pinnedEdge 0) = q11EdgeS003G016082P00U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS003G016082P00LogArgument_exact : q11EdgeS003G016082P00U ^ 2 + q11EdgeS003G016082Y ^ 2 = q11EdgeS003G016082P00LogArgument := by
  have hBridge1 : q11EdgeS003G016082P00U = N3.frac (167981038364560533639) (79343669753721805000) := rfl
  have hInt2 : (79343669753721805000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (79343669753721805000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (6295417929987668396101649332458025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (167981038364560533639 : Int) * (167981038364560533639 : Int) * (6295417929987668396101649332458025000000 : Int) = (28217629250035957841930657251152450582321 : Int) * 79343669753721805000 * 79343669753721805000 := rfl
  have hBridge6 : (q11EdgeS003G016082P00U * q11EdgeS003G016082P00U) = N3.frac (28217629250035957841930657251152450582321) (6295417929987668396101649332458025000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G016082P00U ^ 2) = (q11EdgeS003G016082P00U * q11EdgeS003G016082P00U) := pow_two q11EdgeS003G016082P00U
  have hBridge8 : (q11EdgeS003G016082P00U ^ 2) = N3.frac (28217629250035957841930657251152450582321) (6295417929987668396101649332458025000000) := hBridge7.trans hBridge6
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
  have hInt20 : ((28217629250035957841930657251152450582321 : Int) * 251816717199506735844065973298321 + (19971331423414117501562500000000 : Int) * 6295417929987668396101649332458025000000) * (6295417929987668396101649332458025000000 : Int) = (28716912535621310779469719751152450582321 : Int) * 6295417929987668396101649332458025000000 * 251816717199506735844065973298321 := rfl
  have hBridge21 : ((q11EdgeS003G016082P00U ^ 2) + (q11EdgeS003G016082Y ^ 2)) = N3.frac (28716912535621310779469719751152450582321) (6295417929987668396101649332458025000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS003G016082P00LogArgument = N3.frac (28716912535621310779469719751152450582321) (6295417929987668396101649332458025000000) := rfl
  have hInt23 : (6295417929987668396101649332458025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (6295417929987668396101649332458025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (28716912535621310779469719751152450582321 : Int) * 6295417929987668396101649332458025000000 = (28716912535621310779469719751152450582321 : Int) * 6295417929987668396101649332458025000000 := rfl
  have hBridge26 : ((q11EdgeS003G016082P00U ^ 2) + (q11EdgeS003G016082Y ^ 2)) = q11EdgeS003G016082P00LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS003G016082P00AtanArgument_exact : q11EdgeS003G016082P00U / q11EdgeS003G016082Y = q11EdgeS003G016082P00AtanArgument := by
  have hBridge1 : q11EdgeS003G016082P00U = N3.frac (167981038364560533639) (79343669753721805000) := rfl
  have hBridge2 : q11EdgeS003G016082Y = N3.frac (4468929561250000) (15868733950744361) := rfl
  have hInt3 : (79343669753721805000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (15868733950744361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (22344647806250000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4468929561250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (167981038364560533639 : Int) * 15868733950744361 * (22344647806250000000 : Int) = (167981038364560533639 : Int) * 79343669753721805000 * (4468929561250000 : Int) := rfl
  have hBridge8 : (q11EdgeS003G016082P00U / q11EdgeS003G016082Y) = N3.frac (167981038364560533639) (22344647806250000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS003G016082P00AtanArgument = N3.frac (167981038364560533639) (22344647806250000000) := rfl
  have hInt10 : (22344647806250000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (22344647806250000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (167981038364560533639 : Int) * 22344647806250000000 = (167981038364560533639 : Int) * 22344647806250000000 := rfl
  have hBridge13 : (q11EdgeS003G016082P00U / q11EdgeS003G016082Y) = q11EdgeS003G016082P00AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS003G016082P00LogK : Int := 2
def q11EdgeS003G016082P00LogDown : Rat := ((313467862637 : Rat) / 274877906944)
def q11EdgeS003G016082P00LogUp : Rat := ((1253871450549 : Rat) / 1099511627776)
def q11EdgeS003G016082P00LogY : Rat := ((38589955693 : Rat) / 588345769581)
theorem q11EdgeS003G016082P00LogK_exact : logRed q11EdgeS003G016082P00LogArgument = q11EdgeS003G016082P00LogK := by
  have hBridge1 : q11EdgeS003G016082P00LogArgument = N3.frac (28716912535621310779469719751152450582321) (6295417929987668396101649332458025000000) := rfl
  have hInt2 : (6295417929987668396101649332458025000000 : Nat) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.natNe0 _ rfl
  have hInt3 : (1825827140477029695465054158544198392081 : Int) * 28716912535621310779469719751152450582321 + (-8328615968208663665040555427896486785053 : Int) * 6295417929987668396101649332458025000000 = 1 := rfl
  have hBridge4 : q11EdgeS003G016082P00LogArgument.num = (28716912535621310779469719751152450582321 : Int) ∧ q11EdgeS003G016082P00LogArgument.den = (6295417929987668396101649332458025000000 : Nat) := N3.canonical hInt2 (1825827140477029695465054158544198392081) (-8328615968208663665040555427896486785053) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 134 ≤ 28716912535621310779469719751152450582321 := Nat.le_of_ble_eq_true rfl
  have hInt6 : (28716912535621310779469719751152450582321 : Nat) < 2 ^ (134 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge7 : Nat.log2 28716912535621310779469719751152450582321 = 134 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 132 ≤ 6295417929987668396101649332458025000000 := Nat.le_of_ble_eq_true rfl
  have hInt9 : (6295417929987668396101649332458025000000 : Nat) < 2 ^ (132 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge10 : Nat.log2 6295417929987668396101649332458025000000 = 132 := N3.log2 hInt8 hInt9
  have hBridge11 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt12 : 0 ≤ (2 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hInt13 : ((2 : Int) ^ 2) = 4 := rfl
  have hBridge14 : pow2z (2 : Int) = (4 : Rat) := by rw [root129_pow2z_nonneg _ hInt12]; exact_mod_cast hInt13
  have hBridge15 : pow2z (2 : Int) = (4 : Rat) := hBridge14
  have hBridge16 : pow2z (2 : Int) = N3.frac (4) (1) := hBridge15.trans hBridge11
  have hInt17 : (6295417929987668396101649332458025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (25181671719950673584406597329832100000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (28716912535621310779469719751152450582321 : Int) * 1 * (25181671719950673584406597329832100000000 : Int) = (28716912535621310779469719751152450582321 : Int) * 6295417929987668396101649332458025000000 * (4 : Int) := rfl
  have hBridge22 : (q11EdgeS003G016082P00LogArgument / pow2z (2 : Int)) = N3.frac (28716912535621310779469719751152450582321) (25181671719950673584406597329832100000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt39 : 0 < (25181671719950673584406597329832100000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 25181671719950673584406597329832099999999 rfl
  have hInt40 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt41 : (28716912535621310779469719751152450582321 : Int) * 3 ≤ (4 : Int) * 25181671719950673584406597329832100000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 14575949272938761999217230065871048253037 rfl
  have hBridge42 : (q11EdgeS003G016082P00LogArgument / pow2z (2 : Int)) ≤ ((4 : Rat) / (3 : Rat)) := by simpa only [hBridge22, hBridge30] using N3.le hInt39 hInt40 hInt41
  have hInt43 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt44 : 0 < (25181671719950673584406597329832100000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 25181671719950673584406597329832099999999 rfl
  have hInt45 : (2 : Int) * 25181671719950673584406597329832100000000 ≤ (28716912535621310779469719751152450582321 : Int) * 3 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 35787394166962585169595964593793151746963 rfl
  have hBridge46 : ((2 : Rat) / (3 : Rat)) ≤ (q11EdgeS003G016082P00LogArgument / pow2z (2 : Int)) := by simpa only [hBridge38, hBridge22] using N3.le hInt43 hInt44 hInt45
  have hInt47 : (134 : Int) - 132 = 2 := rfl
  have he : (Nat.log2 q11EdgeS003G016082P00LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS003G016082P00LogArgument.den : Int) = 2 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 28716912535621310779469719751152450582321 : Int) - (Nat.log2 6295417929987668396101649332458025000000 : Int)) = 2
    rw [hBridge7, hBridge10]
    exact hInt47
  exact root129_logRed_middle q11EdgeS003G016082P00LogArgument (2) he hBridge42 hBridge46
theorem q11EdgeS003G016082P00LogDown_exact : rdn (q11EdgeS003G016082P00LogArgument / pow2z q11EdgeS003G016082P00LogK) = q11EdgeS003G016082P00LogDown := by
  have hBridge1 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt2 : 0 ≤ (2 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hInt3 : ((2 : Int) ^ 2) = 4 := rfl
  have hBridge4 : pow2z (2 : Int) = (4 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (2 : Int) = (4 : Rat) := hBridge4
  have hBridge6 : pow2z (2 : Int) = N3.frac (4) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS003G016082P00LogK = pow2z (2 : Int) := by simp only [q11EdgeS003G016082P00LogK]
  have hBridge8 : pow2z q11EdgeS003G016082P00LogK = N3.frac (4) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G016082P00LogArgument = N3.frac (28716912535621310779469719751152450582321) (6295417929987668396101649332458025000000) := rfl
  have hInt10 : (6295417929987668396101649332458025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (25181671719950673584406597329832100000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (28716912535621310779469719751152450582321 : Int) * 1 * (25181671719950673584406597329832100000000 : Int) = (28716912535621310779469719751152450582321 : Int) * 6295417929987668396101649332458025000000 * (4 : Int) := rfl
  have hBridge15 : (q11EdgeS003G016082P00LogArgument / pow2z q11EdgeS003G016082P00LogK) = N3.frac (28716912535621310779469719751152450582321) (25181671719950673584406597329832100000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (25181671719950673584406597329832100000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : (1253871450548 : Int) * 25181671719950673584406597329832100000000 ≤ (28716912535621310779469719751152450582321 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 23905880359960217914649771406170998148096 rfl
  have hInt18 : (28716912535621310779469719751152450582321 : Int) * 1099511627776 < ((1253871450548 : Int)+1) * 25181671719950673584406597329832100000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1275791359990455669756825923661101851903 rfl
  have hBridge19 : (rdn (q11EdgeS003G016082P00LogArgument / pow2z q11EdgeS003G016082P00LogK)) = N3.frac (1253871450548) 1099511627776 := root129_rdn_cert (1253871450548 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS003G016082P00LogDown = N3.frac (313467862637) (274877906944) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1253871450548 : Int) * 274877906944 = (313467862637 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn (q11EdgeS003G016082P00LogArgument / pow2z q11EdgeS003G016082P00LogK)) = q11EdgeS003G016082P00LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS003G016082P00LogUp_exact : rup (q11EdgeS003G016082P00LogArgument / pow2z q11EdgeS003G016082P00LogK) = q11EdgeS003G016082P00LogUp := by
  have hBridge1 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt2 : 0 ≤ (2 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hInt3 : ((2 : Int) ^ 2) = 4 := rfl
  have hBridge4 : pow2z (2 : Int) = (4 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (2 : Int) = (4 : Rat) := hBridge4
  have hBridge6 : pow2z (2 : Int) = N3.frac (4) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS003G016082P00LogK = pow2z (2 : Int) := by simp only [q11EdgeS003G016082P00LogK]
  have hBridge8 : pow2z q11EdgeS003G016082P00LogK = N3.frac (4) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G016082P00LogArgument = N3.frac (28716912535621310779469719751152450582321) (6295417929987668396101649332458025000000) := rfl
  have hInt10 : (6295417929987668396101649332458025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (25181671719950673584406597329832100000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (28716912535621310779469719751152450582321 : Int) * 1 * (25181671719950673584406597329832100000000 : Int) = (28716912535621310779469719751152450582321 : Int) * 6295417929987668396101649332458025000000 * (4 : Int) := rfl
  have hBridge15 : (q11EdgeS003G016082P00LogArgument / pow2z q11EdgeS003G016082P00LogK) = N3.frac (28716912535621310779469719751152450582321) (25181671719950673584406597329832100000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (25181671719950673584406597329832100000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : ((1253871450549 : Int)-1) * 25181671719950673584406597329832100000000 < (28716912535621310779469719751152450582321 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 23905880359960217914649771406170998148095 rfl
  have hInt18 : (28716912535621310779469719751152450582321 : Int) * 1099511627776 ≤ (1253871450549 : Int) * 25181671719950673584406597329832100000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1275791359990455669756825923661101851904 rfl
  have hBridge19 : (rup (q11EdgeS003G016082P00LogArgument / pow2z q11EdgeS003G016082P00LogK)) = N3.frac (1253871450549) 1099511627776 := root129_rup_cert (1253871450549 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS003G016082P00LogUp = N3.frac (1253871450549) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1253871450549 : Int) * 1099511627776 = (1253871450549 : Int) * 1099511627776 := rfl
  have hBridge24 : (rup (q11EdgeS003G016082P00LogArgument / pow2z q11EdgeS003G016082P00LogK)) = q11EdgeS003G016082P00LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS003G016082P00LogY_exact : logCoordinate q11EdgeS003G016082P00LogDown = q11EdgeS003G016082P00LogY := by
  have hBridge1 : q11EdgeS003G016082P00LogDown = N3.frac (313467862637) (274877906944) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((313467862637 : Int) * 1 - (1 : Int) * 274877906944) * (274877906944 : Int) = (38589955693 : Int) * 274877906944 * 1 := rfl
  have hBridge7 : (q11EdgeS003G016082P00LogDown - (1 : Rat)) = N3.frac (38589955693) (274877906944) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : ((313467862637 : Int) * 1 + (1 : Int) * 274877906944) * (274877906944 : Int) = (588345769581 : Int) * 274877906944 * 1 := rfl
  have hBridge13 : (q11EdgeS003G016082P00LogDown + (1 : Rat)) = N3.frac (588345769581) (274877906944) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (588345769581 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (588345769581 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (38589955693 : Int) * 274877906944 * (588345769581 : Int) = (38589955693 : Int) * 274877906944 * (588345769581 : Int) := rfl
  have hBridge19 : ((q11EdgeS003G016082P00LogDown - (1 : Rat)) / (q11EdgeS003G016082P00LogDown + (1 : Rat))) = N3.frac (38589955693) (588345769581) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS003G016082P00LogDown = ((q11EdgeS003G016082P00LogDown - (1 : Rat)) / (q11EdgeS003G016082P00LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS003G016082P00LogDown = N3.frac (38589955693) (588345769581) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS003G016082P00LogY = N3.frac (38589955693) (588345769581) := rfl
  have hInt23 : (588345769581 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (588345769581 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (38589955693 : Int) * 588345769581 = (38589955693 : Int) * 588345769581 := rfl
  have hBridge26 : logCoordinate q11EdgeS003G016082P00LogDown = q11EdgeS003G016082P00LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS003G016082P00LogH0 : Rat := ((212896504846386148095805990163736910093172417279907182688401941791212646410497106001740150550659678244616283782885609228 : Rat) / 212590851156437749849543937645854926950067661767584655055780557431742753293008313114054180502042183242670216247738379265)
def q11EdgeS003G016082P00LogH1 : Rat := ((205249015769368890145124345161069767050624876670715191951327379580018538064458660093992794536787 : Rat) / 614156850686580226341051383196178644319457158161328176649154794614402619469367879582989541179865)
def q11EdgeS003G016082P00LogH2 : Rat := ((355943455160184909684162390802807630930313447122277619802449492073795168 : Rat) / 1774246799396363588853992605005016361323053710675420489285106801621204465)
def q11EdgeS003G016082P00LogH3 : Rat := ((146938831069273248802737030187550526690069262895 : Rat) / 1025129558238769668713592801470550071608015082613)
def q11EdgeS003G016082P00LogH4 : Rat := ((47173590772172097803252 : Rat) / 423073132269161177119019)
def q11EdgeS003G016082P00LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS003G016082P00LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS003G016082P00LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS003G016082P00LogP1 : Rat := ((1489184680387703110249 : Rat) / 346150744583859144915561)
def q11EdgeS003G016082P00LogP2 : Rat := ((2217671012301425464492637272336748248842001 : Rat) / 119820337975960091148342015756298060317819944721)
def q11EdgeS003G016082P00LogP3 : Rat := ((3302521697659172292862630390840918276437876573919628000284768249 : Rat) / 41475899206668239739443982974143239615344112717087751697573925232703481)
def q11EdgeS003G016082P00LogP4 : Rat := ((4918064718802029173858771243228514320635625263962190689660928446420698227837461684001 : Rat) / 14356913392673303992388214152637942334740556944031048285304917276700320974608599782459495767841)
def q11EdgeS003G016082P00LogP5 : Rat := ((7323906636395238786508958919037938841520276487667319631752671980507076921689041724364116632804552902426249 : Rat) / 4969656260799843502976351789123881409222360924437043884420844199703077349706687839029837985762025062815667392804273801)
def q11EdgeS003G016082P00LogP6 : Rat := ((10906649563509621407914658324165222735182921522486036426136365974460125849319749082498155314262027796850423064663836955638526001 : Rat) / 1720250215001703118593691224986862383239358225378541863662820343422198169750754509145815271116962203855987639840106844883848258816760069517361)
theorem q11EdgeS003G016082P00LogH6_exact : hsum (q11EdgeS003G016082P00LogY ^ 2) 6 0 = q11EdgeS003G016082P00LogH6 := by
  have hBridge1 : q11EdgeS003G016082P00LogY = N3.frac (38589955693) (588345769581) := rfl
  have hInt2 : (588345769581 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (588345769581 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (346150744583859144915561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (38589955693 : Int) * (38589955693 : Int) * (346150744583859144915561 : Int) = (1489184680387703110249 : Int) * 588345769581 * 588345769581 := rfl
  have hBridge6 : (q11EdgeS003G016082P00LogY * q11EdgeS003G016082P00LogY) = N3.frac (1489184680387703110249) (346150744583859144915561) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G016082P00LogY ^ 2) = (q11EdgeS003G016082P00LogY * q11EdgeS003G016082P00LogY) := pow_two q11EdgeS003G016082P00LogY
  have hBridge8 : (q11EdgeS003G016082P00LogY ^ 2) = N3.frac (1489184680387703110249) (346150744583859144915561) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G016082P00LogH6 = N3.frac (0) (1) := rfl
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge14 : (0 : Rat) = q11EdgeS003G016082P00LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS003G016082P00LogH5_exact : hsum (q11EdgeS003G016082P00LogY ^ 2) 5 1 = q11EdgeS003G016082P00LogH5 := by
  have hBridge1 : q11EdgeS003G016082P00LogY = N3.frac (38589955693) (588345769581) := rfl
  have hInt2 : (588345769581 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (588345769581 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (346150744583859144915561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (38589955693 : Int) * (38589955693 : Int) * (346150744583859144915561 : Int) = (1489184680387703110249 : Int) * 588345769581 * 588345769581 := rfl
  have hBridge6 : (q11EdgeS003G016082P00LogY * q11EdgeS003G016082P00LogY) = N3.frac (1489184680387703110249) (346150744583859144915561) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G016082P00LogY ^ 2) = (q11EdgeS003G016082P00LogY * q11EdgeS003G016082P00LogY) := pow_two q11EdgeS003G016082P00LogY
  have hBridge8 : (q11EdgeS003G016082P00LogY ^ 2) = N3.frac (1489184680387703110249) (346150744583859144915561) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G016082P00LogH5 = N3.frac (1) (11) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G016082P00LogH6 = N3.frac (0) (1) := rfl
  have hInt19 : (346150744583859144915561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1489184680387703110249 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 346150744583859144915561 * 1 := rfl
  have hBridge23 : ((q11EdgeS003G016082P00LogY ^ 2) * q11EdgeS003G016082P00LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS003G016082P00LogY ^ 2) * q11EdgeS003G016082P00LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS003G016082P00LogY ^ 2) * q11EdgeS003G016082P00LogH6)) = q11EdgeS003G016082P00LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G016082P00LogY ^ 2) 5 0 q11EdgeS003G016082P00LogH6 q11EdgeS003G016082P00LogH5 q11EdgeS003G016082P00LogH6_exact hBridge32
theorem q11EdgeS003G016082P00LogH4_exact : hsum (q11EdgeS003G016082P00LogY ^ 2) 4 2 = q11EdgeS003G016082P00LogH4 := by
  have hBridge1 : q11EdgeS003G016082P00LogY = N3.frac (38589955693) (588345769581) := rfl
  have hInt2 : (588345769581 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (588345769581 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (346150744583859144915561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (38589955693 : Int) * (38589955693 : Int) * (346150744583859144915561 : Int) = (1489184680387703110249 : Int) * 588345769581 * 588345769581 := rfl
  have hBridge6 : (q11EdgeS003G016082P00LogY * q11EdgeS003G016082P00LogY) = N3.frac (1489184680387703110249) (346150744583859144915561) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G016082P00LogY ^ 2) = (q11EdgeS003G016082P00LogY * q11EdgeS003G016082P00LogY) := pow_two q11EdgeS003G016082P00LogY
  have hBridge8 : (q11EdgeS003G016082P00LogY ^ 2) = N3.frac (1489184680387703110249) (346150744583859144915561) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G016082P00LogH4 = N3.frac (47173590772172097803252) (423073132269161177119019) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G016082P00LogH5 = N3.frac (1) (11) := rfl
  have hInt19 : (346150744583859144915561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (3807658190422450594071171 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1489184680387703110249 : Int) * (1 : Int) * (3807658190422450594071171 : Int) = (1489184680387703110249 : Int) * 346150744583859144915561 * 11 := rfl
  have hBridge23 : ((q11EdgeS003G016082P00LogY ^ 2) * q11EdgeS003G016082P00LogH5) = N3.frac (1489184680387703110249) (3807658190422450594071171) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (3807658190422450594071171 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (423073132269161177119019 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 3807658190422450594071171 + (1489184680387703110249 : Int) * 9) * (423073132269161177119019 : Int) = (47173590772172097803252 : Int) * 9 * 3807658190422450594071171 := rfl
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS003G016082P00LogY ^ 2) * q11EdgeS003G016082P00LogH5)) = N3.frac (47173590772172097803252) (423073132269161177119019) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (423073132269161177119019 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (423073132269161177119019 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (47173590772172097803252 : Int) * 423073132269161177119019 = (47173590772172097803252 : Int) * 423073132269161177119019 := rfl
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS003G016082P00LogY ^ 2) * q11EdgeS003G016082P00LogH5)) = q11EdgeS003G016082P00LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G016082P00LogY ^ 2) 4 1 q11EdgeS003G016082P00LogH5 q11EdgeS003G016082P00LogH4 q11EdgeS003G016082P00LogH5_exact hBridge32
theorem q11EdgeS003G016082P00LogH3_exact : hsum (q11EdgeS003G016082P00LogY ^ 2) 3 3 = q11EdgeS003G016082P00LogH3 := by
  have hBridge1 : q11EdgeS003G016082P00LogY = N3.frac (38589955693) (588345769581) := rfl
  have hInt2 : (588345769581 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (588345769581 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (346150744583859144915561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (38589955693 : Int) * (38589955693 : Int) * (346150744583859144915561 : Int) = (1489184680387703110249 : Int) * 588345769581 * 588345769581 := rfl
  have hBridge6 : (q11EdgeS003G016082P00LogY * q11EdgeS003G016082P00LogY) = N3.frac (1489184680387703110249) (346150744583859144915561) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G016082P00LogY ^ 2) = (q11EdgeS003G016082P00LogY * q11EdgeS003G016082P00LogY) := pow_two q11EdgeS003G016082P00LogY
  have hBridge8 : (q11EdgeS003G016082P00LogY ^ 2) = N3.frac (1489184680387703110249) (346150744583859144915561) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G016082P00LogH3 = N3.frac (146938831069273248802737030187550526690069262895) (1025129558238769668713592801470550071608015082613) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G016082P00LogH4 = N3.frac (47173590772172097803252) (423073132269161177119019) := rfl
  have hInt19 : (346150744583859144915561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (423073132269161177119019 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (146447079748395666959084685924364295944002154659 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1489184680387703110249 : Int) * (47173590772172097803252 : Int) * (146447079748395666959084685924364295944002154659 : Int) = (70250188696797406236049180455175820866729748 : Int) * 346150744583859144915561 * 423073132269161177119019 := rfl
  have hBridge23 : ((q11EdgeS003G016082P00LogY ^ 2) * q11EdgeS003G016082P00LogH4) = N3.frac (70250188696797406236049180455175820866729748) (146447079748395666959084685924364295944002154659) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (146447079748395666959084685924364295944002154659 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1025129558238769668713592801470550071608015082613 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 146447079748395666959084685924364295944002154659 + (70250188696797406236049180455175820866729748 : Int) * 7) * (1025129558238769668713592801470550071608015082613 : Int) = (146938831069273248802737030187550526690069262895 : Int) * 7 * 146447079748395666959084685924364295944002154659 := rfl
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS003G016082P00LogY ^ 2) * q11EdgeS003G016082P00LogH4)) = N3.frac (146938831069273248802737030187550526690069262895) (1025129558238769668713592801470550071608015082613) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (1025129558238769668713592801470550071608015082613 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (1025129558238769668713592801470550071608015082613 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (146938831069273248802737030187550526690069262895 : Int) * 1025129558238769668713592801470550071608015082613 = (146938831069273248802737030187550526690069262895 : Int) * 1025129558238769668713592801470550071608015082613 := rfl
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS003G016082P00LogY ^ 2) * q11EdgeS003G016082P00LogH4)) = q11EdgeS003G016082P00LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G016082P00LogY ^ 2) 3 2 q11EdgeS003G016082P00LogH4 q11EdgeS003G016082P00LogH3 q11EdgeS003G016082P00LogH4_exact hBridge32
theorem q11EdgeS003G016082P00LogH2_exact : hsum (q11EdgeS003G016082P00LogY ^ 2) 2 4 = q11EdgeS003G016082P00LogH2 := by
  have hBridge1 : q11EdgeS003G016082P00LogY = N3.frac (38589955693) (588345769581) := rfl
  have hInt2 : (588345769581 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (588345769581 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (346150744583859144915561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (38589955693 : Int) * (38589955693 : Int) * (346150744583859144915561 : Int) = (1489184680387703110249 : Int) * 588345769581 * 588345769581 := rfl
  have hBridge6 : (q11EdgeS003G016082P00LogY * q11EdgeS003G016082P00LogY) = N3.frac (1489184680387703110249) (346150744583859144915561) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G016082P00LogY ^ 2) = (q11EdgeS003G016082P00LogY * q11EdgeS003G016082P00LogY) := pow_two q11EdgeS003G016082P00LogY
  have hBridge8 : (q11EdgeS003G016082P00LogY ^ 2) = N3.frac (1489184680387703110249) (346150744583859144915561) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G016082P00LogH2 = N3.frac (355943455160184909684162390802807630930313447122277619802449492073795168) (1774246799396363588853992605005016361323053710675420489285106801621204465) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G016082P00LogH3 = N3.frac (146938831069273248802737030187550526690069262895) (1025129558238769668713592801470550071608015082613) := rfl
  have hInt19 : (346150744583859144915561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1025129558238769668713592801470550071608015082613 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (354849359879272717770798521001003272264610742135084097857021360324240893 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1489184680387703110249 : Int) * (146938831069273248802737030187550526690069262895 : Int) * (354849359879272717770798521001003272264610742135084097857021360324240893 : Int) = (218819056182438382672773960360871733140540997438704389085626349910855 : Int) * 346150744583859144915561 * 1025129558238769668713592801470550071608015082613 := rfl
  have hBridge23 : ((q11EdgeS003G016082P00LogY ^ 2) * q11EdgeS003G016082P00LogH3) = N3.frac (218819056182438382672773960360871733140540997438704389085626349910855) (354849359879272717770798521001003272264610742135084097857021360324240893) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (354849359879272717770798521001003272264610742135084097857021360324240893 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1774246799396363588853992605005016361323053710675420489285106801621204465 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 354849359879272717770798521001003272264610742135084097857021360324240893 + (218819056182438382672773960360871733140540997438704389085626349910855 : Int) * 5) * (1774246799396363588853992605005016361323053710675420489285106801621204465 : Int) = (355943455160184909684162390802807630930313447122277619802449492073795168 : Int) * 5 * 354849359879272717770798521001003272264610742135084097857021360324240893 := rfl
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS003G016082P00LogY ^ 2) * q11EdgeS003G016082P00LogH3)) = N3.frac (355943455160184909684162390802807630930313447122277619802449492073795168) (1774246799396363588853992605005016361323053710675420489285106801621204465) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (1774246799396363588853992605005016361323053710675420489285106801621204465 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (1774246799396363588853992605005016361323053710675420489285106801621204465 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (355943455160184909684162390802807630930313447122277619802449492073795168 : Int) * 1774246799396363588853992605005016361323053710675420489285106801621204465 = (355943455160184909684162390802807630930313447122277619802449492073795168 : Int) * 1774246799396363588853992605005016361323053710675420489285106801621204465 := rfl
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS003G016082P00LogY ^ 2) * q11EdgeS003G016082P00LogH3)) = q11EdgeS003G016082P00LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G016082P00LogY ^ 2) 2 3 q11EdgeS003G016082P00LogH3 q11EdgeS003G016082P00LogH2 q11EdgeS003G016082P00LogH3_exact hBridge32
theorem q11EdgeS003G016082P00LogH1_exact : hsum (q11EdgeS003G016082P00LogY ^ 2) 1 5 = q11EdgeS003G016082P00LogH1 := by
  have hBridge1 : q11EdgeS003G016082P00LogY = N3.frac (38589955693) (588345769581) := rfl
  have hInt2 : (588345769581 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (588345769581 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (346150744583859144915561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (38589955693 : Int) * (38589955693 : Int) * (346150744583859144915561 : Int) = (1489184680387703110249 : Int) * 588345769581 * 588345769581 := rfl
  have hBridge6 : (q11EdgeS003G016082P00LogY * q11EdgeS003G016082P00LogY) = N3.frac (1489184680387703110249) (346150744583859144915561) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G016082P00LogY ^ 2) = (q11EdgeS003G016082P00LogY * q11EdgeS003G016082P00LogY) := pow_two q11EdgeS003G016082P00LogY
  have hBridge8 : (q11EdgeS003G016082P00LogY ^ 2) = N3.frac (1489184680387703110249) (346150744583859144915561) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G016082P00LogH1 = N3.frac (205249015769368890145124345161069767050624876670715191951327379580018538064458660093992794536787) (614156850686580226341051383196178644319457158161328176649154794614402619469367879582989541179865) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G016082P00LogH2 = N3.frac (355943455160184909684162390802807630930313447122277619802449492073795168) (1774246799396363588853992605005016361323053710675420489285106801621204465) := rfl
  have hInt19 : (346150744583859144915561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1774246799396363588853992605005016361323053710675420489285106801621204465 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (614156850686580226341051383196178644319457158161328176649154794614402619469367879582989541179865 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1489184680387703110249 : Int) * (355943455160184909684162390802807630930313447122277619802449492073795168 : Int) * (614156850686580226341051383196178644319457158161328176649154794614402619469367879582989541179865 : Int) = (530065540508814698107217429010218944139157283605799734942448041884331574669366899662947476832 : Int) * 346150744583859144915561 * 1774246799396363588853992605005016361323053710675420489285106801621204465 := rfl
  have hBridge23 : ((q11EdgeS003G016082P00LogY ^ 2) * q11EdgeS003G016082P00LogH2) = N3.frac (530065540508814698107217429010218944139157283605799734942448041884331574669366899662947476832) (614156850686580226341051383196178644319457158161328176649154794614402619469367879582989541179865) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (614156850686580226341051383196178644319457158161328176649154794614402619469367879582989541179865 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (614156850686580226341051383196178644319457158161328176649154794614402619469367879582989541179865 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 614156850686580226341051383196178644319457158161328176649154794614402619469367879582989541179865 + (530065540508814698107217429010218944139157283605799734942448041884331574669366899662947476832 : Int) * 3) * (614156850686580226341051383196178644319457158161328176649154794614402619469367879582989541179865 : Int) = (205249015769368890145124345161069767050624876670715191951327379580018538064458660093992794536787 : Int) * 3 * 614156850686580226341051383196178644319457158161328176649154794614402619469367879582989541179865 := rfl
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS003G016082P00LogY ^ 2) * q11EdgeS003G016082P00LogH2)) = N3.frac (205249015769368890145124345161069767050624876670715191951327379580018538064458660093992794536787) (614156850686580226341051383196178644319457158161328176649154794614402619469367879582989541179865) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (614156850686580226341051383196178644319457158161328176649154794614402619469367879582989541179865 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (614156850686580226341051383196178644319457158161328176649154794614402619469367879582989541179865 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (205249015769368890145124345161069767050624876670715191951327379580018538064458660093992794536787 : Int) * 614156850686580226341051383196178644319457158161328176649154794614402619469367879582989541179865 = (205249015769368890145124345161069767050624876670715191951327379580018538064458660093992794536787 : Int) * 614156850686580226341051383196178644319457158161328176649154794614402619469367879582989541179865 := rfl
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS003G016082P00LogY ^ 2) * q11EdgeS003G016082P00LogH2)) = q11EdgeS003G016082P00LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G016082P00LogY ^ 2) 1 4 q11EdgeS003G016082P00LogH2 q11EdgeS003G016082P00LogH1 q11EdgeS003G016082P00LogH2_exact hBridge32
theorem q11EdgeS003G016082P00LogH0_exact : hsum (q11EdgeS003G016082P00LogY ^ 2) 0 6 = q11EdgeS003G016082P00LogH0 := by
  have hBridge1 : q11EdgeS003G016082P00LogY = N3.frac (38589955693) (588345769581) := rfl
  have hInt2 : (588345769581 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (588345769581 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (346150744583859144915561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (38589955693 : Int) * (38589955693 : Int) * (346150744583859144915561 : Int) = (1489184680387703110249 : Int) * 588345769581 * 588345769581 := rfl
  have hBridge6 : (q11EdgeS003G016082P00LogY * q11EdgeS003G016082P00LogY) = N3.frac (1489184680387703110249) (346150744583859144915561) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G016082P00LogY ^ 2) = (q11EdgeS003G016082P00LogY * q11EdgeS003G016082P00LogY) := pow_two q11EdgeS003G016082P00LogY
  have hBridge8 : (q11EdgeS003G016082P00LogY ^ 2) = N3.frac (1489184680387703110249) (346150744583859144915561) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G016082P00LogH0 = N3.frac (212896504846386148095805990163736910093172417279907182688401941791212646410497106001740150550659678244616283782885609228) (212590851156437749849543937645854926950067661767584655055780557431742753293008313114054180502042183242670216247738379265) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G016082P00LogH1 = N3.frac (205249015769368890145124345161069767050624876670715191951327379580018538064458660093992794536787) (614156850686580226341051383196178644319457158161328176649154794614402619469367879582989541179865) := rfl
  have hInt19 : (346150744583859144915561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (614156850686580226341051383196178644319457158161328176649154794614402619469367879582989541179865 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (212590851156437749849543937645854926950067661767584655055780557431742753293008313114054180502042183242670216247738379265 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1489184680387703110249 : Int) * (205249015769368890145124345161069767050624876670715191951327379580018538064458660093992794536787 : Int) * (212590851156437749849543937645854926950067661767584655055780557431742753293008313114054180502042183242670216247738379265 : Int) = (305653689948398246262052517881983143104755512322527632621384359469893117488792887685970048617495001946067535147229963 : Int) * 346150744583859144915561 * 614156850686580226341051383196178644319457158161328176649154794614402619469367879582989541179865 := rfl
  have hBridge23 : ((q11EdgeS003G016082P00LogY ^ 2) * q11EdgeS003G016082P00LogH1) = N3.frac (305653689948398246262052517881983143104755512322527632621384359469893117488792887685970048617495001946067535147229963) (212590851156437749849543937645854926950067661767584655055780557431742753293008313114054180502042183242670216247738379265) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (212590851156437749849543937645854926950067661767584655055780557431742753293008313114054180502042183242670216247738379265 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (212590851156437749849543937645854926950067661767584655055780557431742753293008313114054180502042183242670216247738379265 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 212590851156437749849543937645854926950067661767584655055780557431742753293008313114054180502042183242670216247738379265 + (305653689948398246262052517881983143104755512322527632621384359469893117488792887685970048617495001946067535147229963 : Int) * 1) * (212590851156437749849543937645854926950067661767584655055780557431742753293008313114054180502042183242670216247738379265 : Int) = (212896504846386148095805990163736910093172417279907182688401941791212646410497106001740150550659678244616283782885609228 : Int) * 1 * 212590851156437749849543937645854926950067661767584655055780557431742753293008313114054180502042183242670216247738379265 := rfl
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS003G016082P00LogY ^ 2) * q11EdgeS003G016082P00LogH1)) = N3.frac (212896504846386148095805990163736910093172417279907182688401941791212646410497106001740150550659678244616283782885609228) (212590851156437749849543937645854926950067661767584655055780557431742753293008313114054180502042183242670216247738379265) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (212590851156437749849543937645854926950067661767584655055780557431742753293008313114054180502042183242670216247738379265 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (212590851156437749849543937645854926950067661767584655055780557431742753293008313114054180502042183242670216247738379265 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (212896504846386148095805990163736910093172417279907182688401941791212646410497106001740150550659678244616283782885609228 : Int) * 212590851156437749849543937645854926950067661767584655055780557431742753293008313114054180502042183242670216247738379265 = (212896504846386148095805990163736910093172417279907182688401941791212646410497106001740150550659678244616283782885609228 : Int) * 212590851156437749849543937645854926950067661767584655055780557431742753293008313114054180502042183242670216247738379265 := rfl
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS003G016082P00LogY ^ 2) * q11EdgeS003G016082P00LogH1)) = q11EdgeS003G016082P00LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G016082P00LogY ^ 2) 0 5 q11EdgeS003G016082P00LogH1 q11EdgeS003G016082P00LogH0 q11EdgeS003G016082P00LogH1_exact hBridge32
theorem q11EdgeS003G016082P00LogP0_exact : (q11EdgeS003G016082P00LogY ^ 2) ^ (0 : Nat) = q11EdgeS003G016082P00LogP0 := by
  have hBridge1 : q11EdgeS003G016082P00LogP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS003G016082P00LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS003G016082P00LogP1_exact : (q11EdgeS003G016082P00LogY ^ 2) ^ (1 : Nat) = q11EdgeS003G016082P00LogP1 := by
  have hBridge1 : q11EdgeS003G016082P00LogP1 = N3.frac (1489184680387703110249) (346150744583859144915561) := rfl
  have hBridge2 : q11EdgeS003G016082P00LogP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS003G016082P00LogY = N3.frac (38589955693) (588345769581) := rfl
  have hInt4 : (588345769581 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (588345769581 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (346150744583859144915561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (38589955693 : Int) * (38589955693 : Int) * (346150744583859144915561 : Int) = (1489184680387703110249 : Int) * 588345769581 * 588345769581 := rfl
  have hBridge8 : (q11EdgeS003G016082P00LogY * q11EdgeS003G016082P00LogY) = N3.frac (1489184680387703110249) (346150744583859144915561) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G016082P00LogY ^ 2) = (q11EdgeS003G016082P00LogY * q11EdgeS003G016082P00LogY) := pow_two q11EdgeS003G016082P00LogY
  have hBridge10 : (q11EdgeS003G016082P00LogY ^ 2) = N3.frac (1489184680387703110249) (346150744583859144915561) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (346150744583859144915561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (346150744583859144915561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) * (1489184680387703110249 : Int) * (346150744583859144915561 : Int) = (1489184680387703110249 : Int) * 1 * 346150744583859144915561 := rfl
  have hBridge15 : (q11EdgeS003G016082P00LogP0 * (q11EdgeS003G016082P00LogY ^ 2)) = N3.frac (1489184680387703110249) (346150744583859144915561) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (346150744583859144915561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (346150744583859144915561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1489184680387703110249 : Int) * 346150744583859144915561 = (1489184680387703110249 : Int) * 346150744583859144915561 := rfl
  have hBridge19 : (q11EdgeS003G016082P00LogP0 * (q11EdgeS003G016082P00LogY ^ 2)) = q11EdgeS003G016082P00LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G016082P00LogY ^ 2) 0 q11EdgeS003G016082P00LogP0 q11EdgeS003G016082P00LogP1 q11EdgeS003G016082P00LogP0_exact hBridge19
theorem q11EdgeS003G016082P00LogP2_exact : (q11EdgeS003G016082P00LogY ^ 2) ^ (2 : Nat) = q11EdgeS003G016082P00LogP2 := by
  have hBridge1 : q11EdgeS003G016082P00LogP2 = N3.frac (2217671012301425464492637272336748248842001) (119820337975960091148342015756298060317819944721) := rfl
  have hBridge2 : q11EdgeS003G016082P00LogP1 = N3.frac (1489184680387703110249) (346150744583859144915561) := rfl
  have hBridge3 : q11EdgeS003G016082P00LogY = N3.frac (38589955693) (588345769581) := rfl
  have hInt4 : (588345769581 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (588345769581 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (346150744583859144915561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (38589955693 : Int) * (38589955693 : Int) * (346150744583859144915561 : Int) = (1489184680387703110249 : Int) * 588345769581 * 588345769581 := rfl
  have hBridge8 : (q11EdgeS003G016082P00LogY * q11EdgeS003G016082P00LogY) = N3.frac (1489184680387703110249) (346150744583859144915561) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G016082P00LogY ^ 2) = (q11EdgeS003G016082P00LogY * q11EdgeS003G016082P00LogY) := pow_two q11EdgeS003G016082P00LogY
  have hBridge10 : (q11EdgeS003G016082P00LogY ^ 2) = N3.frac (1489184680387703110249) (346150744583859144915561) := hBridge9.trans hBridge8
  have hInt11 : (346150744583859144915561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (346150744583859144915561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (119820337975960091148342015756298060317819944721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1489184680387703110249 : Int) * (1489184680387703110249 : Int) * (119820337975960091148342015756298060317819944721 : Int) = (2217671012301425464492637272336748248842001 : Int) * 346150744583859144915561 * 346150744583859144915561 := rfl
  have hBridge15 : (q11EdgeS003G016082P00LogP1 * (q11EdgeS003G016082P00LogY ^ 2)) = N3.frac (2217671012301425464492637272336748248842001) (119820337975960091148342015756298060317819944721) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (119820337975960091148342015756298060317819944721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (119820337975960091148342015756298060317819944721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (2217671012301425464492637272336748248842001 : Int) * 119820337975960091148342015756298060317819944721 = (2217671012301425464492637272336748248842001 : Int) * 119820337975960091148342015756298060317819944721 := rfl
  have hBridge19 : (q11EdgeS003G016082P00LogP1 * (q11EdgeS003G016082P00LogY ^ 2)) = q11EdgeS003G016082P00LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G016082P00LogY ^ 2) 1 q11EdgeS003G016082P00LogP1 q11EdgeS003G016082P00LogP2 q11EdgeS003G016082P00LogP1_exact hBridge19
theorem q11EdgeS003G016082P00LogP3_exact : (q11EdgeS003G016082P00LogY ^ 2) ^ (3 : Nat) = q11EdgeS003G016082P00LogP3 := by
  have hBridge1 : q11EdgeS003G016082P00LogP3 = N3.frac (3302521697659172292862630390840918276437876573919628000284768249) (41475899206668239739443982974143239615344112717087751697573925232703481) := rfl
  have hBridge2 : q11EdgeS003G016082P00LogP2 = N3.frac (2217671012301425464492637272336748248842001) (119820337975960091148342015756298060317819944721) := rfl
  have hBridge3 : q11EdgeS003G016082P00LogY = N3.frac (38589955693) (588345769581) := rfl
  have hInt4 : (588345769581 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (588345769581 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (346150744583859144915561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (38589955693 : Int) * (38589955693 : Int) * (346150744583859144915561 : Int) = (1489184680387703110249 : Int) * 588345769581 * 588345769581 := rfl
  have hBridge8 : (q11EdgeS003G016082P00LogY * q11EdgeS003G016082P00LogY) = N3.frac (1489184680387703110249) (346150744583859144915561) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G016082P00LogY ^ 2) = (q11EdgeS003G016082P00LogY * q11EdgeS003G016082P00LogY) := pow_two q11EdgeS003G016082P00LogY
  have hBridge10 : (q11EdgeS003G016082P00LogY ^ 2) = N3.frac (1489184680387703110249) (346150744583859144915561) := hBridge9.trans hBridge8
  have hInt11 : (119820337975960091148342015756298060317819944721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (346150744583859144915561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (41475899206668239739443982974143239615344112717087751697573925232703481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (2217671012301425464492637272336748248842001 : Int) * (1489184680387703110249 : Int) * (41475899206668239739443982974143239615344112717087751697573925232703481 : Int) = (3302521697659172292862630390840918276437876573919628000284768249 : Int) * 119820337975960091148342015756298060317819944721 * 346150744583859144915561 := rfl
  have hBridge15 : (q11EdgeS003G016082P00LogP2 * (q11EdgeS003G016082P00LogY ^ 2)) = N3.frac (3302521697659172292862630390840918276437876573919628000284768249) (41475899206668239739443982974143239615344112717087751697573925232703481) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (41475899206668239739443982974143239615344112717087751697573925232703481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (41475899206668239739443982974143239615344112717087751697573925232703481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (3302521697659172292862630390840918276437876573919628000284768249 : Int) * 41475899206668239739443982974143239615344112717087751697573925232703481 = (3302521697659172292862630390840918276437876573919628000284768249 : Int) * 41475899206668239739443982974143239615344112717087751697573925232703481 := rfl
  have hBridge19 : (q11EdgeS003G016082P00LogP2 * (q11EdgeS003G016082P00LogY ^ 2)) = q11EdgeS003G016082P00LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G016082P00LogY ^ 2) 2 q11EdgeS003G016082P00LogP2 q11EdgeS003G016082P00LogP3 q11EdgeS003G016082P00LogP2_exact hBridge19
theorem q11EdgeS003G016082P00LogP4_exact : (q11EdgeS003G016082P00LogY ^ 2) ^ (4 : Nat) = q11EdgeS003G016082P00LogP4 := by
  have hBridge1 : q11EdgeS003G016082P00LogP4 = N3.frac (4918064718802029173858771243228514320635625263962190689660928446420698227837461684001) (14356913392673303992388214152637942334740556944031048285304917276700320974608599782459495767841) := rfl
  have hBridge2 : q11EdgeS003G016082P00LogP3 = N3.frac (3302521697659172292862630390840918276437876573919628000284768249) (41475899206668239739443982974143239615344112717087751697573925232703481) := rfl
  have hBridge3 : q11EdgeS003G016082P00LogY = N3.frac (38589955693) (588345769581) := rfl
  have hInt4 : (588345769581 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (588345769581 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (346150744583859144915561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (38589955693 : Int) * (38589955693 : Int) * (346150744583859144915561 : Int) = (1489184680387703110249 : Int) * 588345769581 * 588345769581 := rfl
  have hBridge8 : (q11EdgeS003G016082P00LogY * q11EdgeS003G016082P00LogY) = N3.frac (1489184680387703110249) (346150744583859144915561) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G016082P00LogY ^ 2) = (q11EdgeS003G016082P00LogY * q11EdgeS003G016082P00LogY) := pow_two q11EdgeS003G016082P00LogY
  have hBridge10 : (q11EdgeS003G016082P00LogY ^ 2) = N3.frac (1489184680387703110249) (346150744583859144915561) := hBridge9.trans hBridge8
  have hInt11 : (41475899206668239739443982974143239615344112717087751697573925232703481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (346150744583859144915561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (14356913392673303992388214152637942334740556944031048285304917276700320974608599782459495767841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3302521697659172292862630390840918276437876573919628000284768249 : Int) * (1489184680387703110249 : Int) * (14356913392673303992388214152637942334740556944031048285304917276700320974608599782459495767841 : Int) = (4918064718802029173858771243228514320635625263962190689660928446420698227837461684001 : Int) * 41475899206668239739443982974143239615344112717087751697573925232703481 * 346150744583859144915561 := rfl
  have hBridge15 : (q11EdgeS003G016082P00LogP3 * (q11EdgeS003G016082P00LogY ^ 2)) = N3.frac (4918064718802029173858771243228514320635625263962190689660928446420698227837461684001) (14356913392673303992388214152637942334740556944031048285304917276700320974608599782459495767841) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (14356913392673303992388214152637942334740556944031048285304917276700320974608599782459495767841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (14356913392673303992388214152637942334740556944031048285304917276700320974608599782459495767841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (4918064718802029173858771243228514320635625263962190689660928446420698227837461684001 : Int) * 14356913392673303992388214152637942334740556944031048285304917276700320974608599782459495767841 = (4918064718802029173858771243228514320635625263962190689660928446420698227837461684001 : Int) * 14356913392673303992388214152637942334740556944031048285304917276700320974608599782459495767841 := rfl
  have hBridge19 : (q11EdgeS003G016082P00LogP3 * (q11EdgeS003G016082P00LogY ^ 2)) = q11EdgeS003G016082P00LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G016082P00LogY ^ 2) 3 q11EdgeS003G016082P00LogP3 q11EdgeS003G016082P00LogP4 q11EdgeS003G016082P00LogP3_exact hBridge19
theorem q11EdgeS003G016082P00LogP5_exact : (q11EdgeS003G016082P00LogY ^ 2) ^ (5 : Nat) = q11EdgeS003G016082P00LogP5 := by
  have hBridge1 : q11EdgeS003G016082P00LogP5 = N3.frac (7323906636395238786508958919037938841520276487667319631752671980507076921689041724364116632804552902426249) (4969656260799843502976351789123881409222360924437043884420844199703077349706687839029837985762025062815667392804273801) := rfl
  have hBridge2 : q11EdgeS003G016082P00LogP4 = N3.frac (4918064718802029173858771243228514320635625263962190689660928446420698227837461684001) (14356913392673303992388214152637942334740556944031048285304917276700320974608599782459495767841) := rfl
  have hBridge3 : q11EdgeS003G016082P00LogY = N3.frac (38589955693) (588345769581) := rfl
  have hInt4 : (588345769581 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (588345769581 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (346150744583859144915561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (38589955693 : Int) * (38589955693 : Int) * (346150744583859144915561 : Int) = (1489184680387703110249 : Int) * 588345769581 * 588345769581 := rfl
  have hBridge8 : (q11EdgeS003G016082P00LogY * q11EdgeS003G016082P00LogY) = N3.frac (1489184680387703110249) (346150744583859144915561) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G016082P00LogY ^ 2) = (q11EdgeS003G016082P00LogY * q11EdgeS003G016082P00LogY) := pow_two q11EdgeS003G016082P00LogY
  have hBridge10 : (q11EdgeS003G016082P00LogY ^ 2) = N3.frac (1489184680387703110249) (346150744583859144915561) := hBridge9.trans hBridge8
  have hInt11 : (14356913392673303992388214152637942334740556944031048285304917276700320974608599782459495767841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (346150744583859144915561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4969656260799843502976351789123881409222360924437043884420844199703077349706687839029837985762025062815667392804273801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (4918064718802029173858771243228514320635625263962190689660928446420698227837461684001 : Int) * (1489184680387703110249 : Int) * (4969656260799843502976351789123881409222360924437043884420844199703077349706687839029837985762025062815667392804273801 : Int) = (7323906636395238786508958919037938841520276487667319631752671980507076921689041724364116632804552902426249 : Int) * 14356913392673303992388214152637942334740556944031048285304917276700320974608599782459495767841 * 346150744583859144915561 := rfl
  have hBridge15 : (q11EdgeS003G016082P00LogP4 * (q11EdgeS003G016082P00LogY ^ 2)) = N3.frac (7323906636395238786508958919037938841520276487667319631752671980507076921689041724364116632804552902426249) (4969656260799843502976351789123881409222360924437043884420844199703077349706687839029837985762025062815667392804273801) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (4969656260799843502976351789123881409222360924437043884420844199703077349706687839029837985762025062815667392804273801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (4969656260799843502976351789123881409222360924437043884420844199703077349706687839029837985762025062815667392804273801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (7323906636395238786508958919037938841520276487667319631752671980507076921689041724364116632804552902426249 : Int) * 4969656260799843502976351789123881409222360924437043884420844199703077349706687839029837985762025062815667392804273801 = (7323906636395238786508958919037938841520276487667319631752671980507076921689041724364116632804552902426249 : Int) * 4969656260799843502976351789123881409222360924437043884420844199703077349706687839029837985762025062815667392804273801 := rfl
  have hBridge19 : (q11EdgeS003G016082P00LogP4 * (q11EdgeS003G016082P00LogY ^ 2)) = q11EdgeS003G016082P00LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G016082P00LogY ^ 2) 4 q11EdgeS003G016082P00LogP4 q11EdgeS003G016082P00LogP5 q11EdgeS003G016082P00LogP4_exact hBridge19
theorem q11EdgeS003G016082P00LogP6_exact : (q11EdgeS003G016082P00LogY ^ 2) ^ (6 : Nat) = q11EdgeS003G016082P00LogP6 := by
  have hBridge1 : q11EdgeS003G016082P00LogP6 = N3.frac (10906649563509621407914658324165222735182921522486036426136365974460125849319749082498155314262027796850423064663836955638526001) (1720250215001703118593691224986862383239358225378541863662820343422198169750754509145815271116962203855987639840106844883848258816760069517361) := rfl
  have hBridge2 : q11EdgeS003G016082P00LogP5 = N3.frac (7323906636395238786508958919037938841520276487667319631752671980507076921689041724364116632804552902426249) (4969656260799843502976351789123881409222360924437043884420844199703077349706687839029837985762025062815667392804273801) := rfl
  have hBridge3 : q11EdgeS003G016082P00LogY = N3.frac (38589955693) (588345769581) := rfl
  have hInt4 : (588345769581 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (588345769581 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (346150744583859144915561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (38589955693 : Int) * (38589955693 : Int) * (346150744583859144915561 : Int) = (1489184680387703110249 : Int) * 588345769581 * 588345769581 := rfl
  have hBridge8 : (q11EdgeS003G016082P00LogY * q11EdgeS003G016082P00LogY) = N3.frac (1489184680387703110249) (346150744583859144915561) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G016082P00LogY ^ 2) = (q11EdgeS003G016082P00LogY * q11EdgeS003G016082P00LogY) := pow_two q11EdgeS003G016082P00LogY
  have hBridge10 : (q11EdgeS003G016082P00LogY ^ 2) = N3.frac (1489184680387703110249) (346150744583859144915561) := hBridge9.trans hBridge8
  have hInt11 : (4969656260799843502976351789123881409222360924437043884420844199703077349706687839029837985762025062815667392804273801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (346150744583859144915561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1720250215001703118593691224986862383239358225378541863662820343422198169750754509145815271116962203855987639840106844883848258816760069517361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7323906636395238786508958919037938841520276487667319631752671980507076921689041724364116632804552902426249 : Int) * (1489184680387703110249 : Int) * (1720250215001703118593691224986862383239358225378541863662820343422198169750754509145815271116962203855987639840106844883848258816760069517361 : Int) = (10906649563509621407914658324165222735182921522486036426136365974460125849319749082498155314262027796850423064663836955638526001 : Int) * 4969656260799843502976351789123881409222360924437043884420844199703077349706687839029837985762025062815667392804273801 * 346150744583859144915561 := rfl
  have hBridge15 : (q11EdgeS003G016082P00LogP5 * (q11EdgeS003G016082P00LogY ^ 2)) = N3.frac (10906649563509621407914658324165222735182921522486036426136365974460125849319749082498155314262027796850423064663836955638526001) (1720250215001703118593691224986862383239358225378541863662820343422198169750754509145815271116962203855987639840106844883848258816760069517361) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1720250215001703118593691224986862383239358225378541863662820343422198169750754509145815271116962203855987639840106844883848258816760069517361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1720250215001703118593691224986862383239358225378541863662820343422198169750754509145815271116962203855987639840106844883848258816760069517361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (10906649563509621407914658324165222735182921522486036426136365974460125849319749082498155314262027796850423064663836955638526001 : Int) * 1720250215001703118593691224986862383239358225378541863662820343422198169750754509145815271116962203855987639840106844883848258816760069517361 = (10906649563509621407914658324165222735182921522486036426136365974460125849319749082498155314262027796850423064663836955638526001 : Int) * 1720250215001703118593691224986862383239358225378541863662820343422198169750754509145815271116962203855987639840106844883848258816760069517361 := rfl
  have hBridge19 : (q11EdgeS003G016082P00LogP5 * (q11EdgeS003G016082P00LogY ^ 2)) = q11EdgeS003G016082P00LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G016082P00LogY ^ 2) 5 q11EdgeS003G016082P00LogP5 q11EdgeS003G016082P00LogP6 q11EdgeS003G016082P00LogP5_exact hBridge19
def q11EdgeS003G016082P00LogPositive : QI := ⟨((1668689413059 : Rat) / 1099511627776), ((1668689413061 : Rat) / 1099511627776)⟩
theorem q11EdgeS003G016082P00LogPositive_exact : logPos q11EdgeS003G016082P00LogArgument q11EdgeS003G016082P00LogK = q11EdgeS003G016082P00LogPositive := by
  refine q11LogPos082_exact q11EdgeS003G016082P00LogArgument q11EdgeS003G016082P00LogK q11EdgeS003G016082P00LogDown q11EdgeS003G016082P00LogUp q11EdgeS003G016082P00LogY q11EdgeS003G016082P00LogH0 q11EdgeS003G016082P00LogP6 q11EdgeS003G016082P00LogPositive
    q11EdgeS003G016082P00LogDown_exact q11EdgeS003G016082P00LogUp_exact q11EdgeS003G016082P00LogY_exact q11EdgeS003G016082P00LogH0_exact q11EdgeS003G016082P00LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G016082P00LogDown = N3.frac (313467862637) (274877906944) := rfl
  have hBridge5 : q11EdgeS003G016082P00LogUp = N3.frac (1253871450549) (1099511627776) := rfl
  have hBridge6 : q11EdgeS003G016082P00LogY = N3.frac (38589955693) (588345769581) := rfl
  have hBridge7 : q11EdgeS003G016082P00LogH0 = N3.frac (212896504846386148095805990163736910093172417279907182688401941791212646410497106001740150550659678244616283782885609228) (212590851156437749849543937645854926950067661767584655055780557431742753293008313114054180502042183242670216247738379265) := rfl
  have hBridge8 : q11EdgeS003G016082P00LogP6 = N3.frac (10906649563509621407914658324165222735182921522486036426136365974460125849319749082498155314262027796850423064663836955638526001) (1720250215001703118593691224986862383239358225378541863662820343422198169750754509145815271116962203855987639840106844883848258816760069517361) := rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : 0 < (274877906944 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 274877906943 rfl
  have hInt11 : (0 : Int) * 274877906944 < (313467862637 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 313467862636 rfl
  have hBridge12 : (0 : Rat) < q11EdgeS003G016082P00LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt14 : 0 < (588345769581 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 588345769580 rfl
  have hInt15 : (0 : Int) * 588345769581 ≤ (38589955693 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 38589955693 rfl
  have hBridge16 : (0 : Rat) ≤ q11EdgeS003G016082P00LogY := by simpa only [hBridge1, hBridge6] using N3.le hInt13 hInt14 hInt15
  have hInt17 : (588345769581 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (212590851156437749849543937645854926950067661767584655055780557431742753293008313114054180502042183242670216247738379265 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (125076927929514191757749894956123594431118095622670804638359634544835859064194797965718821454404293242034230455663326899416078137965 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (38589955693 : Int) * (212896504846386148095805990163736910093172417279907182688401941791212646410497106001740150550659678244616283782885609228 : Int) * (125076927929514191757749894956123594431118095622670804638359634544835859064194797965718821454404293242034230455663326899416078137965 : Int) = (8215666689216601226186089479542601175804248084641325759097887558698061081722358810711876790649106535381378406967870091795831935004 : Int) * 588345769581 * 212590851156437749849543937645854926950067661767584655055780557431742753293008313114054180502042183242670216247738379265 := rfl
  have hBridge21 : (q11EdgeS003G016082P00LogY * q11EdgeS003G016082P00LogH0) = N3.frac (8215666689216601226186089479542601175804248084641325759097887558698061081722358810711876790649106535381378406967870091795831935004) (125076927929514191757749894956123594431118095622670804638359634544835859064194797965718821454404293242034230455663326899416078137965) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (125076927929514191757749894956123594431118095622670804638359634544835859064194797965718821454404293242034230455663326899416078137965 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (125076927929514191757749894956123594431118095622670804638359634544835859064194797965718821454404293242034230455663326899416078137965 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (2 : Int) * (8215666689216601226186089479542601175804248084641325759097887558698061081722358810711876790649106535381378406967870091795831935004 : Int) * (125076927929514191757749894956123594431118095622670804638359634544835859064194797965718821454404293242034230455663326899416078137965 : Int) = (16431333378433202452372178959085202351608496169282651518195775117396122163444717621423753581298213070762756813935740183591663870008 : Int) * 1 * 125076927929514191757749894956123594431118095622670804638359634544835859064194797965718821454404293242034230455663326899416078137965 := rfl
  have hBridge26 : ((2 : Rat) * (q11EdgeS003G016082P00LogY * q11EdgeS003G016082P00LogH0)) = N3.frac (16431333378433202452372178959085202351608496169282651518195775117396122163444717621423753581298213070762756813935740183591663870008) (125076927929514191757749894956123594431118095622670804638359634544835859064194797965718821454404293242034230455663326899416078137965) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge21).trans (N3.mul hInt22 hInt23 hInt24 hInt25)
  have hInt27 : (588345769581 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1720250215001703118593691224986862383239358225378541863662820343422198169750754509145815271116962203855987639840106844883848258816760069517361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1012101936617057732534692974216382165481499970838880657820328014447675893380697336638800588630971289290540853656551517442453496390373571561222816785195741 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (38589955693 : Int) * (10906649563509621407914658324165222735182921522486036426136365974460125849319749082498155314262027796850423064663836955638526001 : Int) * (1012101936617057732534692974216382165481499970838880657820328014447675893380697336638800588630971289290540853656551517442453496390373571561222816785195741 : Int) = (420887123414914079710630944254769576562185213803032248895786430130449026120453111283481215331604143672792231013682742057466724902418473693 : Int) * 588345769581 * 1720250215001703118593691224986862383239358225378541863662820343422198169750754509145815271116962203855987639840106844883848258816760069517361 := rfl
  have hBridge31 : (q11EdgeS003G016082P00LogY * q11EdgeS003G016082P00LogP6) = N3.frac (420887123414914079710630944254769576562185213803032248895786430130449026120453111283481215331604143672792231013682742057466724902418473693) (1012101936617057732534692974216382165481499970838880657820328014447675893380697336638800588630971289290540853656551517442453496390373571561222816785195741) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge8).trans (N3.mul hInt27 hInt28 hInt29 hInt30)
  have hInt32 : (588345769581 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (588345769581 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (346150744583859144915561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (38589955693 : Int) * (38589955693 : Int) * (346150744583859144915561 : Int) = (1489184680387703110249 : Int) * 588345769581 * 588345769581 := rfl
  have hBridge36 : (q11EdgeS003G016082P00LogY * q11EdgeS003G016082P00LogY) = N3.frac (1489184680387703110249) (346150744583859144915561) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt32 hInt33 hInt34 hInt35)
  have hBridge37 : (q11EdgeS003G016082P00LogY ^ 2) = (q11EdgeS003G016082P00LogY * q11EdgeS003G016082P00LogY) := pow_two q11EdgeS003G016082P00LogY
  have hBridge38 : (q11EdgeS003G016082P00LogY ^ 2) = N3.frac (1489184680387703110249) (346150744583859144915561) := hBridge37.trans hBridge36
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (346150744583859144915561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (346150744583859144915561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((1 : Int) * 346150744583859144915561 - (1489184680387703110249 : Int) * 1) * (346150744583859144915561 : Int) = (344661559903471441805312 : Int) * 1 * 346150744583859144915561 := rfl
  have hBridge43 : ((1 : Rat) - (q11EdgeS003G016082P00LogY ^ 2)) = N3.frac (344661559903471441805312) (346150744583859144915561) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge38).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (1012101936617057732534692974216382165481499970838880657820328014447675893380697336638800588630971289290540853656551517442453496390373571561222816785195741 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (346150744583859144915561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (1007747744917101097953700832020395147110748623192145360989864948623462983293436627856983549715659533408431177136197265190686129814798357038962505649487872 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (344661559903471441805312 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt48 : (420887123414914079710630944254769576562185213803032248895786430130449026120453111283481215331604143672792231013682742057466724902418473693 : Int) * 346150744583859144915561 * (1007747744917101097953700832020395147110748623192145360989864948623462983293436627856983549715659533408431177136197265190686129814798357038962505649487872 : Int) = (420887123414914079710630944254769576562185213803032248895786430130449026120453111283481215331604143672792231013682742057466724902418473693 : Int) * 1012101936617057732534692974216382165481499970838880657820328014447675893380697336638800588630971289290540853656551517442453496390373571561222816785195741 * (344661559903471441805312 : Int) := rfl
  have hBridge49 : ((q11EdgeS003G016082P00LogY * q11EdgeS003G016082P00LogP6) / ((1 : Rat) - (q11EdgeS003G016082P00LogY ^ 2))) = N3.frac (420887123414914079710630944254769576562185213803032248895786430130449026120453111283481215331604143672792231013682742057466724902418473693) (1007747744917101097953700832020395147110748623192145360989864948623462983293436627856983549715659533408431177136197265190686129814798357038962505649487872) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge31 hBridge43).trans (N3.div hInt44 hInt47 hInt45 hInt46 hInt48)
  have hInt50 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (1007747744917101097953700832020395147110748623192145360989864948623462983293436627856983549715659533408431177136197265190686129814798357038962505649487872 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt52 : (503873872458550548976850416010197573555374311596072680494932474311731491646718313928491774857829766704215588568098632595343064907399178519481252824743936 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt53 : (2 : Int) * (420887123414914079710630944254769576562185213803032248895786430130449026120453111283481215331604143672792231013682742057466724902418473693 : Int) * (503873872458550548976850416010197573555374311596072680494932474311731491646718313928491774857829766704215588568098632595343064907399178519481252824743936 : Int) = (420887123414914079710630944254769576562185213803032248895786430130449026120453111283481215331604143672792231013682742057466724902418473693 : Int) * 1 * 1007747744917101097953700832020395147110748623192145360989864948623462983293436627856983549715659533408431177136197265190686129814798357038962505649487872 := rfl
  have hBridge54 : ((2 : Rat) * ((q11EdgeS003G016082P00LogY * q11EdgeS003G016082P00LogP6) / ((1 : Rat) - (q11EdgeS003G016082P00LogY ^ 2)))) = N3.frac (420887123414914079710630944254769576562185213803032248895786430130449026120453111283481215331604143672792231013682742057466724902418473693) (503873872458550548976850416010197573555374311596072680494932474311731491646718313928491774857829766704215588568098632595343064907399178519481252824743936) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge49).trans (N3.mul hInt50 hInt51 hInt52 hInt53)
  have hInt55 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge56 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt55
  have hBridge57 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge56, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge58 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge56, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge60 : (q11EdgeS003G016082P00LogK : Rat) = (2 : Rat) := by simp only [q11EdgeS003G016082P00LogK, Int.cast_ofNat]
  have hBridge61 : (q11EdgeS003G016082P00LogK : Rat) = N3.frac (2) (1) := hBridge60.trans hBridge59
  have hInt62 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt63 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt64 : (0 : Int) * 1 ≤ (2 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hBridge65 : (0 : Rat) ≤ (q11EdgeS003G016082P00LogK : Rat) := by simpa only [hBridge1, hBridge61] using N3.le hInt62 hInt63 hInt64
  have hInt66 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt67 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt68 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : ((1253871450549 : Int) * 274877906944 - (313467862637 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 274877906944 := rfl
  have hBridge70 : (q11EdgeS003G016082P00LogUp - q11EdgeS003G016082P00LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt66 hInt67 hInt68 hInt69)
  have hInt71 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt72 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt73 : (1253871450548 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (313467862637 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (1 : Int) * 274877906944 * (1253871450548 : Int) = (1 : Int) * 1099511627776 * (313467862637 : Int) := rfl
  have hBridge76 : ((q11EdgeS003G016082P00LogUp - q11EdgeS003G016082P00LogDown) / q11EdgeS003G016082P00LogDown) = N3.frac (1) (1253871450548) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge70 hBridge4).trans (N3.div hInt71 hInt74 hInt72 hInt73 hInt75)
  have hInt77 : (125076927929514191757749894956123594431118095622670804638359634544835859064194797965718821454404293242034230455663326899416078137965 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt78 : (503873872458550548976850416010197573555374311596072680494932474311731491646718313928491774857829766704215588568098632595343064907399178519481252824743936 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt79 : (193991440896541961356087410163926065818819109964487981990549002610016624283986550862469333320264460181123001598717973549207079989348683730000282337526415360 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt80 : ((16431333378433202452372178959085202351608496169282651518195775117396122163444717621423753581298213070762756813935740183591663870008 : Int) * 503873872458550548976850416010197573555374311596072680494932474311731491646718313928491774857829766704215588568098632595343064907399178519481252824743936 - (420887123414914079710630944254769576562185213803032248895786430130449026120453111283481215331604143672792231013682742057466724902418473693 : Int) * 125076927929514191757749894956123594431118095622670804638359634544835859064194797965718821454404293242034230455663326899416078137965) * (193991440896541961356087410163926065818819109964487981990549002610016624283986550862469333320264460181123001598717973549207079989348683730000282337526415360 : Int) = (25484620470771280426030539869213190026694782892064339487685445736223738768369217308560756998173610989614666964467731538896832393797723275720417620941099427 : Int) * 125076927929514191757749894956123594431118095622670804638359634544835859064194797965718821454404293242034230455663326899416078137965 * 503873872458550548976850416010197573555374311596072680494932474311731491646718313928491774857829766704215588568098632595343064907399178519481252824743936 := rfl
  have hBridge81 : (((2 : Rat) * (q11EdgeS003G016082P00LogY * q11EdgeS003G016082P00LogH0)) - ((2 : Rat) * ((q11EdgeS003G016082P00LogY * q11EdgeS003G016082P00LogP6) / ((1 : Rat) - (q11EdgeS003G016082P00LogY ^ 2))))) = N3.frac (25484620470771280426030539869213190026694782892064339487685445736223738768369217308560756998173610989614666964467731538896832393797723275720417620941099427) (193991440896541961356087410163926065818819109964487981990549002610016624283986550862469333320264460181123001598717973549207079989348683730000282337526415360) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge26 hBridge54).trans (N3.sub hInt77 hInt78 hInt79 hInt80)
  have hInt82 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt83 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt84 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt85 : (2 : Int) * (693147180559945309417 : Int) * (500000000000000000000 : Int) = (693147180559945309417 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge86 : ((q11EdgeS003G016082P00LogK : Rat) * L2.lo) = N3.frac (693147180559945309417) (500000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge61 hBridge57).trans (N3.mul hInt82 hInt83 hInt84 hInt85)
  have hInt87 : (193991440896541961356087410163926065818819109964487981990549002610016624283986550862469333320264460181123001598717973549207079989348683730000282337526415360 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (18500465478567310462578526512520414907342825886200712393813038121225035122297911726233418781305738466369915161010548930092533110556476948738125070336000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt90 : ((25484620470771280426030539869213190026694782892064339487685445736223738768369217308560756998173610989614666964467731538896832393797723275720417620941099427 : Int) * 500000000000000000000 + (693147180559945309417 : Int) * 193991440896541961356087410163926065818819109964487981990549002610016624283986550862469333320264460181123001598717973549207079989348683730000282337526415360) * (18500465478567310462578526512520414907342825886200712393813038121225035122297911726233418781305738466369915161010548930092533110556476948738125070336000000000000000000000 : Int) = (28077493771664613700050371276873341954211048138514917105693878486010249537642651521823549275867491146519512631589530132889903315940916420300427186475272078471426673730099 : Int) * 193991440896541961356087410163926065818819109964487981990549002610016624283986550862469333320264460181123001598717973549207079989348683730000282337526415360 * 500000000000000000000 := rfl
  have hBridge91 : ((((2 : Rat) * (q11EdgeS003G016082P00LogY * q11EdgeS003G016082P00LogH0)) - ((2 : Rat) * ((q11EdgeS003G016082P00LogY * q11EdgeS003G016082P00LogP6) / ((1 : Rat) - (q11EdgeS003G016082P00LogY ^ 2))))) + ((q11EdgeS003G016082P00LogK : Rat) * L2.lo)) = N3.frac (28077493771664613700050371276873341954211048138514917105693878486010249537642651521823549275867491146519512631589530132889903315940916420300427186475272078471426673730099) (18500465478567310462578526512520414907342825886200712393813038121225035122297911726233418781305738466369915161010548930092533110556476948738125070336000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge81 hBridge86).trans (N3.add hInt87 hInt88 hInt89 hInt90)
  have hInt92 : (125076927929514191757749894956123594431118095622670804638359634544835859064194797965718821454404293242034230455663326899416078137965 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (503873872458550548976850416010197573555374311596072680494932474311731491646718313928491774857829766704215588568098632595343064907399178519481252824743936 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (193991440896541961356087410163926065818819109964487981990549002610016624283986550862469333320264460181123001598717973549207079989348683730000282337526415360 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt95 : ((16431333378433202452372178959085202351608496169282651518195775117396122163444717621423753581298213070762756813935740183591663870008 : Int) * 503873872458550548976850416010197573555374311596072680494932474311731491646718313928491774857829766704215588568098632595343064907399178519481252824743936 + (420887123414914079710630944254769576562185213803032248895786430130449026120453111283481215331604143672792231013682742057466724902418473693 : Int) * 125076927929514191757749894956123594431118095622670804638359634544835859064194797965718821454404293242034230455663326899416078137965) * (193991440896541961356087410163926065818819109964487981990549002610016624283986550862469333320264460181123001598717973549207079989348683730000282337526415360 : Int) = (25484620470771604509115569353054567212521859064638292370300074071055388523920417754310869747069299270150472299658359588914712929509107525098592483165843037 : Int) * 125076927929514191757749894956123594431118095622670804638359634544835859064194797965718821454404293242034230455663326899416078137965 * 503873872458550548976850416010197573555374311596072680494932474311731491646718313928491774857829766704215588568098632595343064907399178519481252824743936 := rfl
  have hBridge96 : (((2 : Rat) * (q11EdgeS003G016082P00LogY * q11EdgeS003G016082P00LogH0)) + ((2 : Rat) * ((q11EdgeS003G016082P00LogY * q11EdgeS003G016082P00LogP6) / ((1 : Rat) - (q11EdgeS003G016082P00LogY ^ 2))))) = N3.frac (25484620470771604509115569353054567212521859064638292370300074071055388523920417754310869747069299270150472299658359588914712929509107525098592483165843037) (193991440896541961356087410163926065818819109964487981990549002610016624283986550862469333320264460181123001598717973549207079989348683730000282337526415360) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge26 hBridge54).trans (N3.add hInt92 hInt93 hInt94 hInt95)
  have hInt97 : (193991440896541961356087410163926065818819109964487981990549002610016624283986550862469333320264460181123001598717973549207079989348683730000282337526415360 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (1253871450548 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (193991440896541961356087410163926065818819109964487981990549002610016624283986550862469333320264460181123001598717973549207079989348683730000282337526415360 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt100 : ((25484620470771604509115569353054567212521859064638292370300074071055388523920417754310869747069299270150472299658359588914712929509107525098592483165843037 : Int) * 1253871450548 + (1 : Int) * 193991440896541961356087410163926065818819109964487981990549002610016624283986550862469333320264460181123001598717973549207079989348683730000282337526415360) * (193991440896541961356087410163926065818819109964487981990549002610016624283986550862469333320264460181123001598717973549207079989348683730000282337526415360 : Int) = (25484620470926318487818696137723580875896447088226790914579067567338967328307913330097078911758093094326631222913680468622758065610737676583144875451723357 : Int) * 193991440896541961356087410163926065818819109964487981990549002610016624283986550862469333320264460181123001598717973549207079989348683730000282337526415360 * 1253871450548 := rfl
  have hBridge101 : ((((2 : Rat) * (q11EdgeS003G016082P00LogY * q11EdgeS003G016082P00LogH0)) + ((2 : Rat) * ((q11EdgeS003G016082P00LogY * q11EdgeS003G016082P00LogP6) / ((1 : Rat) - (q11EdgeS003G016082P00LogY ^ 2))))) + ((q11EdgeS003G016082P00LogUp - q11EdgeS003G016082P00LogDown) / q11EdgeS003G016082P00LogDown)) = N3.frac (25484620470926318487818696137723580875896447088226790914579067567338967328307913330097078911758093094326631222913680468622758065610737676583144875451723357) (193991440896541961356087410163926065818819109964487981990549002610016624283986550862469333320264460181123001598717973549207079989348683730000282337526415360) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge96 hBridge76).trans (N3.add hInt97 hInt98 hInt99 hInt100)
  have hInt102 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (250000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt105 : (2 : Int) * (693147180559945309418 : Int) * (250000000000000000000 : Int) = (346573590279972654709 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge106 : ((q11EdgeS003G016082P00LogK : Rat) * L2.hi) = N3.frac (346573590279972654709) (250000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge61 hBridge58).trans (N3.mul hInt102 hInt103 hInt104 hInt105)
  have hInt107 : (193991440896541961356087410163926065818819109964487981990549002610016624283986550862469333320264460181123001598717973549207079989348683730000282337526415360 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (250000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (18500465478567310462578526512520414907342825886200712393813038121225035122297911726233418781305738466369915161010548930092533110556476948738125070336000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt110 : ((25484620470926318487818696137723580875896447088226790914579067567338967328307913330097078911758093094326631222913680468622758065610737676583144875451723357 : Int) * 250000000000000000000 + (346573590279972654709 : Int) * 193991440896541961356087410163926065818819109964487981990549002610016624283986550862469333320264460181123001598717973549207079989348683730000282337526415360) * (18500465478567310462578526512520414907342825886200712393813038121225035122297911726233418781305738466369915161010548930092533110556476948738125070336000000000000000000000 : Int) = (28077493771679399281846649195717896356744945444622467112420263607455352660727653851340566178996349255653891343775053914674740244786364947442107085165431046200995209027021 : Int) * 193991440896541961356087410163926065818819109964487981990549002610016624283986550862469333320264460181123001598717973549207079989348683730000282337526415360 * 250000000000000000000 := rfl
  have hBridge111 : (((((2 : Rat) * (q11EdgeS003G016082P00LogY * q11EdgeS003G016082P00LogH0)) + ((2 : Rat) * ((q11EdgeS003G016082P00LogY * q11EdgeS003G016082P00LogP6) / ((1 : Rat) - (q11EdgeS003G016082P00LogY ^ 2))))) + ((q11EdgeS003G016082P00LogUp - q11EdgeS003G016082P00LogDown) / q11EdgeS003G016082P00LogDown)) + ((q11EdgeS003G016082P00LogK : Rat) * L2.hi)) = N3.frac (28077493771679399281846649195717896356744945444622467112420263607455352660727653851340566178996349255653891343775053914674740244786364947442107085165431046200995209027021) (18500465478567310462578526512520414907342825886200712393813038121225035122297911726233418781305738466369915161010548930092533110556476948738125070336000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge101 hBridge106).trans (N3.add hInt107 hInt108 hInt109 hInt110)
  have hInt112 : 0 < (18500465478567310462578526512520414907342825886200712393813038121225035122297911726233418781305738466369915161010548930092533110556476948738125070336000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt113 : (1668689413059 : Int) * 18500465478567310462578526512520414907342825886200712393813038121225035122297911726233418781305738466369915161010548930092533110556476948738125070336000000000000000000000 ≤ (28077493771664613700050371276873341954211048138514917105693878486010249537642651521823549275867491146519512631589530132889903315940916420300427186475272078471426673730099 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 4684234456222745953402429366608399282932934239637526623279964669460558775097173150791461915565310102879299229269691092445945865004512434477363054777147938006409175629824 rfl
  have hInt114 : (28077493771664613700050371276873341954211048138514917105693878486010249537642651521823549275867491146519512631589530132889903315940916420300427186475272078471426673730099 : Int) * 1099511627776 < ((1668689413059 : Int)+1) * 18500465478567310462578526512520414907342825886200712393813038121225035122297911726233418781305738466369915161010548930092533110556476948738125070336000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 13816231022344564509176097145912015624409891646563185770533073451764476347200738575441956865740428363490615931740857837646587245551964514260762015558852061993590824370175 rfl
  have hBridge115 : (rdn ((((2 : Rat) * (q11EdgeS003G016082P00LogY * q11EdgeS003G016082P00LogH0)) - ((2 : Rat) * ((q11EdgeS003G016082P00LogY * q11EdgeS003G016082P00LogP6) / ((1 : Rat) - (q11EdgeS003G016082P00LogY ^ 2))))) + ((q11EdgeS003G016082P00LogK : Rat) * L2.lo))) = N3.frac (1668689413059) 1099511627776 := root129_rdn_cert (1668689413059 : Int) hInt112 hBridge91 hInt113 hInt114
  have hInt116 : 0 < (18500465478567310462578526512520414907342825886200712393813038121225035122297911726233418781305738466369915161010548930092533110556476948738125070336000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt117 : ((1668689413061 : Int)-1) * 18500465478567310462578526512520414907342825886200712393813038121225035122297911726233418781305738466369915161010548930092533110556476948738125070336000000000000000000000 < (28077493771679399281846649195717896356744945444622467112420263607455352660727653851340566178996349255653891343775053914674740244786364947442107085165431046200995209027021 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2440688086096164057685539097520550431123762772484268157839706835607717792806448475475330188737763794057243881664612391929211160818217469694694864982903148477228878135295 rfl
  have hInt118 : (28077493771679399281846649195717896356744945444622467112420263607455352660727653851340566178996349255653891343775053914674740244786364947442107085165431046200995209027021 : Int) * 1099511627776 ≤ (1668689413061 : Int) * 18500465478567310462578526512520414907342825886200712393813038121225035122297911726233418781305738466369915161010548930092533110556476948738125070336000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 16059777392471146404892987414999864476219063113716444235973331285617317329491463250758088592567974672312671279345936538163321949738259479043430205353096851522771121864704 rfl
  have hBridge119 : (rup (((((2 : Rat) * (q11EdgeS003G016082P00LogY * q11EdgeS003G016082P00LogH0)) + ((2 : Rat) * ((q11EdgeS003G016082P00LogY * q11EdgeS003G016082P00LogP6) / ((1 : Rat) - (q11EdgeS003G016082P00LogY ^ 2))))) + ((q11EdgeS003G016082P00LogUp - q11EdgeS003G016082P00LogDown) / q11EdgeS003G016082P00LogDown)) + ((q11EdgeS003G016082P00LogK : Rat) * L2.hi))) = N3.frac (1668689413061) 1099511627776 := root129_rup_cert (1668689413061 : Int) hInt116 hBridge111 hInt117 hInt118
  have hBridge120 : q11EdgeS003G016082P00LogPositive.lo = N3.frac (1668689413059) (1099511627776) := rfl
  have hBridge121 : q11EdgeS003G016082P00LogPositive.hi = N3.frac (1668689413061) (1099511627776) := rfl
  have hInt122 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt123 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt124 : (1668689413059 : Int) * 1099511627776 = (1668689413059 : Int) * 1099511627776 := rfl
  have hBridge125 : (rdn ((((2 : Rat) * (q11EdgeS003G016082P00LogY * q11EdgeS003G016082P00LogH0)) - ((2 : Rat) * ((q11EdgeS003G016082P00LogY * q11EdgeS003G016082P00LogP6) / ((1 : Rat) - (q11EdgeS003G016082P00LogY ^ 2))))) + ((q11EdgeS003G016082P00LogK : Rat) * L2.lo))) = q11EdgeS003G016082P00LogPositive.lo := by simpa only [hBridge115, hBridge120] using N3.eq hInt122 hInt123 hInt124
  have hInt126 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt127 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt128 : (1668689413061 : Int) * 1099511627776 = (1668689413061 : Int) * 1099511627776 := rfl
  have hBridge129 : (rup (((((2 : Rat) * (q11EdgeS003G016082P00LogY * q11EdgeS003G016082P00LogH0)) + ((2 : Rat) * ((q11EdgeS003G016082P00LogY * q11EdgeS003G016082P00LogP6) / ((1 : Rat) - (q11EdgeS003G016082P00LogY ^ 2))))) + ((q11EdgeS003G016082P00LogUp - q11EdgeS003G016082P00LogDown) / q11EdgeS003G016082P00LogDown)) + ((q11EdgeS003G016082P00LogK : Rat) * L2.hi))) = q11EdgeS003G016082P00LogPositive.hi := by simpa only [hBridge119, hBridge121] using N3.eq hInt126 hInt127 hInt128
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge65, abs_of_nonneg hBridge16]
  exact ⟨hBridge125, hBridge129⟩
def q11EdgeS003G016082P00LogValue : QI := ⟨((1668689413059 : Rat) / 1099511627776), ((1668689413061 : Rat) / 1099511627776)⟩
theorem q11EdgeS003G016082P00LogValue_exact : logI q11EdgeS003G016082P00LogArgument = q11EdgeS003G016082P00LogValue := by
  refine q11LogI082_exact q11EdgeS003G016082P00LogArgument q11EdgeS003G016082P00LogK q11EdgeS003G016082P00LogPositive q11EdgeS003G016082P00LogValue q11EdgeS003G016082P00LogK_exact q11EdgeS003G016082P00LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G016082P00LogArgument = N3.frac (28716912535621310779469719751152450582321) (6295417929987668396101649332458025000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (6295417929987668396101649332458025000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 6295417929987668396101649332458024999999 rfl
  have hInt7 : (0 : Int) * 6295417929987668396101649332458025000000 < (28716912535621310779469719751152450582321 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 28716912535621310779469719751152450582320 rfl
  have hBridge8 : (0 : Rat) < q11EdgeS003G016082P00LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS003G016082P00LogPositive.lo = N3.frac (1668689413059) (1099511627776) := rfl
  have hBridge10 : q11EdgeS003G016082P00LogPositive.hi = N3.frac (1668689413061) (1099511627776) := rfl
  have hBridge11 : q11EdgeS003G016082P00LogValue.lo = N3.frac (1668689413059) (1099511627776) := rfl
  have hBridge12 : q11EdgeS003G016082P00LogValue.hi = N3.frac (1668689413061) (1099511627776) := rfl
  have hInt13 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1668689413059 : Int) * 1099511627776 = (1668689413059 : Int) * 1099511627776 := rfl
  have hBridge16 : q11EdgeS003G016082P00LogPositive.lo = q11EdgeS003G016082P00LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1668689413061 : Int) * 1099511627776 = (1668689413061 : Int) * 1099511627776 := rfl
  have hBridge20 : q11EdgeS003G016082P00LogPositive.hi = q11EdgeS003G016082P00LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS003G016082P00AtanMagnitude : Rat := ((167981038364560533639 : Rat) / 22344647806250000000)
def q11EdgeS003G016082P00AtanReduced : Rat := ((22344647806250000000 : Rat) / 167981038364560533639)
def q11EdgeS003G016082P00AtanRatio : Rat := ((-78602447139560533639 : Rat) / 694268801264492134556)
def q11EdgeS003G016082P00AtanDown : Rat := ((-62241241753 : Rat) / 549755813888)
def q11EdgeS003G016082P00AtanUp : Rat := ((-124482483505 : Rat) / 1099511627776)
def q11EdgeS003G016082P00AtanIndex : Nat := 1
theorem q11EdgeS003G016082P00AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS003G016082P00AtanArgument = q11EdgeS003G016082P00AtanMagnitude := by
  have hBridge1 : q11EdgeS003G016082P00AtanArgument = N3.frac (167981038364560533639) (22344647806250000000) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (22344647806250000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 22344647806249999999 rfl
  have hInt5 : (0 : Int) * 22344647806250000000 ≤ (167981038364560533639 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 167981038364560533639 rfl
  have hBridge6 : (0 : Rat) ≤ q11EdgeS003G016082P00AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS003G016082P00AtanMagnitude = N3.frac (167981038364560533639) (22344647806250000000) := rfl
  have hInt8 : (22344647806250000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (22344647806250000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (167981038364560533639 : Int) * 22344647806250000000 = (167981038364560533639 : Int) * 22344647806250000000 := rfl
  have hBridge11 : q11EdgeS003G016082P00AtanArgument = q11EdgeS003G016082P00AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS003G016082P00AtanReduced_exact : q11AtanPArg082 q11EdgeS003G016082P00AtanMagnitude = q11EdgeS003G016082P00AtanReduced := by
  have hBridge1 : q11EdgeS003G016082P00AtanMagnitude = N3.frac (167981038364560533639) (22344647806250000000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (22344647806250000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 22344647806249999999 rfl
  have hInt5 : (1 : Int) * 22344647806250000000 < (167981038364560533639 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 145636390558310533638 rfl
  have hBridge6 : (1 : Rat) < q11EdgeS003G016082P00AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (22344647806250000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (167981038364560533639 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (167981038364560533639 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) * 22344647806250000000 * (167981038364560533639 : Int) = (22344647806250000000 : Int) * 1 * (167981038364560533639 : Int) := rfl
  have hBridge12 : ((1 : Rat) / q11EdgeS003G016082P00AtanMagnitude) = N3.frac (22344647806250000000) (167981038364560533639) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS003G016082P00AtanReduced = N3.frac (22344647806250000000) (167981038364560533639) := rfl
  have hInt14 : (167981038364560533639 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (167981038364560533639 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (22344647806250000000 : Int) * 167981038364560533639 = (22344647806250000000 : Int) * 167981038364560533639 := rfl
  have hBridge17 : ((1 : Rat) / q11EdgeS003G016082P00AtanMagnitude) = q11EdgeS003G016082P00AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS003G016082P00AtanIndex_exact : atIdx q11EdgeS003G016082P00AtanReduced = q11EdgeS003G016082P00AtanIndex := by
  have hBridge1 : q11EdgeS003G016082P00AtanReduced = N3.frac (22344647806250000000) (167981038364560533639) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt11 : 0 < (167981038364560533639 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 167981038364560533638 rfl
  have hInt12 : (1 : Int) * 167981038364560533639 ≤ (22344647806250000000 : Int) * 8 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 10776144085439466361 rfl
  have hBridge13 : ((1 : Rat) / (8 : Rat)) ≤ q11EdgeS003G016082P00AtanReduced := by simpa only [hBridge9, hBridge1] using N3.le hInt10 hInt11 hInt12
  have hBridge14 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hBridge15 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (3 : Int) * 1 * (8 : Int) = (3 : Int) * 1 * (8 : Int) := rfl
  have hBridge21 : ((3 : Rat) / (8 : Rat)) = N3.frac (3) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge14 hBridge15).trans (N3.div hInt16 hInt19 hInt17 hInt18 hInt20)
  have hInt22 : 0 < (167981038364560533639 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 167981038364560533638 rfl
  have hInt23 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt24 : (22344647806250000000 : Int) * 8 < (3 : Int) * 167981038364560533639 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 325185932643681600916 rfl
  have hBridge25 : q11EdgeS003G016082P00AtanReduced < ((3 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge21] using N3.lt hInt22 hInt23 hInt24
  simp only [atIdx, if_neg (not_lt_of_ge hBridge13), if_pos hBridge25, q11EdgeS003G016082P00AtanIndex]
theorem q11EdgeS003G016082P00AtanRatio_exact : (q11EdgeS003G016082P00AtanReduced - (q11EdgeS003G016082P00AtanIndex : Rat) / 4) / (1 + q11EdgeS003G016082P00AtanReduced * ((q11EdgeS003G016082P00AtanIndex : Rat) / 4)) = q11EdgeS003G016082P00AtanRatio := by
  have hBridge1 : q11EdgeS003G016082P00AtanReduced = N3.frac (22344647806250000000) (167981038364560533639) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (q11EdgeS003G016082P00AtanIndex : Rat) = (1 : Rat) := by simp only [q11EdgeS003G016082P00AtanIndex, Nat.cast_one]
  have hBridge4 : (q11EdgeS003G016082P00AtanIndex : Rat) = N3.frac (1) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) * 1 * (4 : Int) = (1 : Int) * 1 * (4 : Int) := rfl
  have hBridge11 : ((q11EdgeS003G016082P00AtanIndex : Rat) / (4 : Rat)) = N3.frac (1) (4) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (167981038364560533639 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (671924153458242134556 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : ((22344647806250000000 : Int) * 4 - (1 : Int) * 167981038364560533639) * (671924153458242134556 : Int) = (-78602447139560533639 : Int) * 167981038364560533639 * 4 := rfl
  have hBridge16 : (q11EdgeS003G016082P00AtanReduced - ((q11EdgeS003G016082P00AtanIndex : Rat) / (4 : Rat))) = N3.frac (-78602447139560533639) (671924153458242134556) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (167981038364560533639 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (167981038364560533639 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (22344647806250000000 : Int) * (1 : Int) * (167981038364560533639 : Int) = (5586161951562500000 : Int) * 167981038364560533639 * 4 := rfl
  have hBridge22 : (q11EdgeS003G016082P00AtanReduced * ((q11EdgeS003G016082P00AtanIndex : Rat) / (4 : Rat))) = N3.frac (5586161951562500000) (167981038364560533639) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (167981038364560533639 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (167981038364560533639 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : ((1 : Int) * 167981038364560533639 + (5586161951562500000 : Int) * 1) * (167981038364560533639 : Int) = (173567200316123033639 : Int) * 1 * 167981038364560533639 := rfl
  have hBridge27 : ((1 : Rat) + (q11EdgeS003G016082P00AtanReduced * ((q11EdgeS003G016082P00AtanIndex : Rat) / (4 : Rat)))) = N3.frac (173567200316123033639) (167981038364560533639) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (671924153458242134556 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (167981038364560533639 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (694268801264492134556 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (173567200316123033639 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (-78602447139560533639 : Int) * 167981038364560533639 * (694268801264492134556 : Int) = (-78602447139560533639 : Int) * 671924153458242134556 * (173567200316123033639 : Int) := rfl
  have hBridge33 : ((q11EdgeS003G016082P00AtanReduced - ((q11EdgeS003G016082P00AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS003G016082P00AtanReduced * ((q11EdgeS003G016082P00AtanIndex : Rat) / (4 : Rat))))) = N3.frac (-78602447139560533639) (694268801264492134556) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS003G016082P00AtanRatio = N3.frac (-78602447139560533639) (694268801264492134556) := rfl
  have hInt35 : (694268801264492134556 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (694268801264492134556 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (-78602447139560533639 : Int) * 694268801264492134556 = (-78602447139560533639 : Int) * 694268801264492134556 := rfl
  have hBridge38 : ((q11EdgeS003G016082P00AtanReduced - ((q11EdgeS003G016082P00AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS003G016082P00AtanReduced * ((q11EdgeS003G016082P00AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS003G016082P00AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS003G016082P00AtanDown_exact : rdn q11EdgeS003G016082P00AtanRatio = q11EdgeS003G016082P00AtanDown := by
  have hBridge1 : q11EdgeS003G016082P00AtanRatio = N3.frac (-78602447139560533639) (694268801264492134556) := rfl
  have hInt2 : 0 < (694268801264492134556 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : (-124482483506 : Int) * 694268801264492134556 ≤ (-78602447139560533639 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 542336696629907876472 rfl
  have hInt4 : (-78602447139560533639 : Int) * 1099511627776 < ((-124482483506 : Int)+1) * 694268801264492134556 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 151932104634584258083 rfl
  have hBridge5 : (rdn q11EdgeS003G016082P00AtanRatio) = N3.frac (-124482483506) 1099511627776 := root129_rdn_cert (-124482483506 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS003G016082P00AtanDown = N3.frac (-62241241753) (549755813888) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (-124482483506 : Int) * 549755813888 = (-62241241753 : Int) * 1099511627776 := rfl
  have hBridge10 : (rdn q11EdgeS003G016082P00AtanRatio) = q11EdgeS003G016082P00AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS003G016082P00AtanUp_exact : rup q11EdgeS003G016082P00AtanRatio = q11EdgeS003G016082P00AtanUp := by
  have hBridge1 : q11EdgeS003G016082P00AtanRatio = N3.frac (-78602447139560533639) (694268801264492134556) := rfl
  have hInt2 : 0 < (694268801264492134556 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : ((-124482483505 : Int)-1) * 694268801264492134556 < (-78602447139560533639 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 542336696629907876471 rfl
  have hInt4 : (-78602447139560533639 : Int) * 1099511627776 ≤ (-124482483505 : Int) * 694268801264492134556 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 151932104634584258084 rfl
  have hBridge5 : (rup q11EdgeS003G016082P00AtanRatio) = N3.frac (-124482483505) 1099511627776 := root129_rup_cert (-124482483505 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS003G016082P00AtanUp = N3.frac (-124482483505) (1099511627776) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (-124482483505 : Int) * 1099511627776 = (-124482483505 : Int) * 1099511627776 := rfl
  have hBridge10 : (rup q11EdgeS003G016082P00AtanRatio) = q11EdgeS003G016082P00AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS003G016082P00AtanH0 : Rat := ((8700740048113914468925142150647862626310037048532270463843070724618789331678853856049119978661543187964750360762424710837 : Rat) / (3465 * 2 ^ 390))
def q11EdgeS003G016082P00AtanH1 : Rat := ((9563529195702564725081311203324278225614217023024175752737839017251636462939000907892335245377147 : Rat) / (3465 * 2 ^ 312))
def q11EdgeS003G016082P00AtanH2 : Rat := ((18958206384013206441115820699199493489381864114978344194104483459175223637 : Rat) / (3465 * 2 ^ 234))
def q11EdgeS003G016082P00AtanH3 : Rat := ((8953832472595573406221059345206375125255568967775 : Rat) / (693 * 2 ^ 156))
def q11EdgeS003G016082P00AtanH4 : Rat := ((3289680254365631715824903 : Rat) / (99 * 2 ^ 78))
def q11EdgeS003G016082P00AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS003G016082P00AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS003G016082P00AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS003G016082P00AtanP1 : Rat := ((3873972174955390513009 : Rat) / (1 * 2 ^ 78))
def q11EdgeS003G016082P00AtanP2 : Rat := ((15007660412328598802313673055479600198234081 : Rat) / (1 * 2 ^ 156))
def q11EdgeS003G016082P00AtanP3 : Rat := ((58139258848540534684972376714686132469213469484387170742457659729 : Rat) / (1 * 2 ^ 234))
def q11EdgeS003G016082P00AtanP4 : Rat := ((225229871051775008217935027414946531521848882572694015408289319934921079791950869914561 : Rat) / (1 * 2 ^ 312))
def q11EdgeS003G016082P00AtanP5 : Rat := ((872534253423366977194007867446808151530052689984574541321339609485377437963771360140463236022210257789024049 : Rat) / (1 * 2 ^ 390))
def q11EdgeS003G016082P00AtanP6 : Rat := ((3380173419457598859036154468835467983944587756663990310072845946879974172784407942222488899941015850014209635149930350263548353441 : Rat) / (1 * 2 ^ 468))
theorem q11EdgeS003G016082P00AtanH6_exact : hsum (-q11EdgeS003G016082P00AtanDown ^ 2) 6 0 = q11EdgeS003G016082P00AtanH6 := by
  have hBridge1 : q11EdgeS003G016082P00AtanDown = N3.frac (-62241241753) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-62241241753 : Int) * (-62241241753 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (3873972174955390513009 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS003G016082P00AtanDown * q11EdgeS003G016082P00AtanDown) = N3.frac (3873972174955390513009) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G016082P00AtanDown ^ 2) = (q11EdgeS003G016082P00AtanDown * q11EdgeS003G016082P00AtanDown) := pow_two q11EdgeS003G016082P00AtanDown
  have hBridge8 : (q11EdgeS003G016082P00AtanDown ^ 2) = N3.frac (3873972174955390513009) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G016082P00AtanDown ^ 2)) = N3.frac (-3873972174955390513009) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (3873972174955390513009) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G016082P00AtanH6 = N3.frac (0) (1) := rfl
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge15 : (0 : Rat) = q11EdgeS003G016082P00AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS003G016082P00AtanH5_exact : hsum (-q11EdgeS003G016082P00AtanDown ^ 2) 5 1 = q11EdgeS003G016082P00AtanH5 := by
  have hBridge1 : q11EdgeS003G016082P00AtanDown = N3.frac (-62241241753) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-62241241753 : Int) * (-62241241753 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (3873972174955390513009 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS003G016082P00AtanDown * q11EdgeS003G016082P00AtanDown) = N3.frac (3873972174955390513009) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G016082P00AtanDown ^ 2) = (q11EdgeS003G016082P00AtanDown * q11EdgeS003G016082P00AtanDown) := pow_two q11EdgeS003G016082P00AtanDown
  have hBridge8 : (q11EdgeS003G016082P00AtanDown ^ 2) = N3.frac (3873972174955390513009) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G016082P00AtanDown ^ 2)) = N3.frac (-3873972174955390513009) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (3873972174955390513009) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G016082P00AtanH5 = N3.frac (1) (11) := rfl
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G016082P00AtanH6 = N3.frac (0) (1) := rfl
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (-3873972174955390513009 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS003G016082P00AtanDown ^ 2)) * q11EdgeS003G016082P00AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS003G016082P00AtanDown ^ 2)) * q11EdgeS003G016082P00AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS003G016082P00AtanDown ^ 2)) * q11EdgeS003G016082P00AtanH6)) = q11EdgeS003G016082P00AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G016082P00AtanDown ^ 2) 5 0 q11EdgeS003G016082P00AtanH6 q11EdgeS003G016082P00AtanH5 q11EdgeS003G016082P00AtanH6_exact hBridge33
private theorem root158SharedFracBridge_e59d1f1604472d14 : q11EdgeS003G016082P00AtanH4 = N3.frac (3289680254365631715824903) (((99 * 2 ^ 78 : Nat) : Int)) := by simp only [q11EdgeS003G016082P00AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G016082P00AtanH4_exact : hsum (-q11EdgeS003G016082P00AtanDown ^ 2) 4 2 = q11EdgeS003G016082P00AtanH4 := by
  have hBridge1 : q11EdgeS003G016082P00AtanDown = N3.frac (-62241241753) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-62241241753 : Int) * (-62241241753 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (3873972174955390513009 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS003G016082P00AtanDown * q11EdgeS003G016082P00AtanDown) = N3.frac (3873972174955390513009) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G016082P00AtanDown ^ 2) = (q11EdgeS003G016082P00AtanDown * q11EdgeS003G016082P00AtanDown) := pow_two q11EdgeS003G016082P00AtanDown
  have hBridge8 : (q11EdgeS003G016082P00AtanDown ^ 2) = N3.frac (3873972174955390513009) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G016082P00AtanDown ^ 2)) = N3.frac (-3873972174955390513009) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (3873972174955390513009) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G016082P00AtanH4 = N3.frac (3289680254365631715824903) (((99 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_e59d1f1604472d14
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G016082P00AtanH5 = N3.frac (1) (11) := rfl
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (((11 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-3873972174955390513009 : Int) * (1 : Int) * (((11 * 2 ^ 78 : Nat) : Int) : Int) = (-3873972174955390513009 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS003G016082P00AtanDown ^ 2)) * q11EdgeS003G016082P00AtanH5) = N3.frac (-3873972174955390513009) (((11 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 78 : Nat) : Int) + (-3873972174955390513009 : Int) * 9) * (((99 * 2 ^ 78 : Nat) : Int) : Int) = (3289680254365631715824903 : Int) * 9 * ((11 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS003G016082P00AtanDown ^ 2)) * q11EdgeS003G016082P00AtanH5)) = N3.frac (3289680254365631715824903) (((99 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (3289680254365631715824903 : Int) * ((99 * 2 ^ 78 : Nat) : Int) = (3289680254365631715824903 : Int) * ((99 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS003G016082P00AtanDown ^ 2)) * q11EdgeS003G016082P00AtanH5)) = q11EdgeS003G016082P00AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G016082P00AtanDown ^ 2) 4 1 q11EdgeS003G016082P00AtanH5 q11EdgeS003G016082P00AtanH4 q11EdgeS003G016082P00AtanH5_exact hBridge33
private theorem root158SharedFracBridge_7e777e4a7e3c5845 : q11EdgeS003G016082P00AtanH3 = N3.frac (8953832472595573406221059345206375125255568967775) (((693 * 2 ^ 156 : Nat) : Int)) := by simp only [q11EdgeS003G016082P00AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G016082P00AtanH3_exact : hsum (-q11EdgeS003G016082P00AtanDown ^ 2) 3 3 = q11EdgeS003G016082P00AtanH3 := by
  have hBridge1 : q11EdgeS003G016082P00AtanDown = N3.frac (-62241241753) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-62241241753 : Int) * (-62241241753 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (3873972174955390513009 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS003G016082P00AtanDown * q11EdgeS003G016082P00AtanDown) = N3.frac (3873972174955390513009) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G016082P00AtanDown ^ 2) = (q11EdgeS003G016082P00AtanDown * q11EdgeS003G016082P00AtanDown) := pow_two q11EdgeS003G016082P00AtanDown
  have hBridge8 : (q11EdgeS003G016082P00AtanDown ^ 2) = N3.frac (3873972174955390513009) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G016082P00AtanDown ^ 2)) = N3.frac (-3873972174955390513009) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (3873972174955390513009) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G016082P00AtanH3 = N3.frac (8953832472595573406221059345206375125255568967775) (((693 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_7e777e4a7e3c5845
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G016082P00AtanH4 = N3.frac (3289680254365631715824903) (((99 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_e59d1f1604472d14
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((99 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt23 : (-3873972174955390513009 : Int) * (3289680254365631715824903 : Int) * (((99 * 2 ^ 156 : Nat) : Int) : Int) = (-12744129769912628594891508175089436980787663127 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((99 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS003G016082P00AtanDown ^ 2)) * q11EdgeS003G016082P00AtanH4) = N3.frac (-12744129769912628594891508175089436980787663127) (((99 * 2 ^ 156 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((99 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt27 : (((693 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt28 : ((1 : Int) * ((99 * 2 ^ 156 : Nat) : Int) + (-12744129769912628594891508175089436980787663127 : Int) * 7) * (((693 * 2 ^ 156 : Nat) : Int) : Int) = (8953832472595573406221059345206375125255568967775 : Int) * 7 * ((99 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS003G016082P00AtanDown ^ 2)) * q11EdgeS003G016082P00AtanH4)) = N3.frac (8953832472595573406221059345206375125255568967775) (((693 * 2 ^ 156 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((693 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt31 : (((693 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt32 : (8953832472595573406221059345206375125255568967775 : Int) * ((693 * 2 ^ 156 : Nat) : Int) = (8953832472595573406221059345206375125255568967775 : Int) * ((693 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS003G016082P00AtanDown ^ 2)) * q11EdgeS003G016082P00AtanH4)) = q11EdgeS003G016082P00AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G016082P00AtanDown ^ 2) 3 2 q11EdgeS003G016082P00AtanH4 q11EdgeS003G016082P00AtanH3 q11EdgeS003G016082P00AtanH4_exact hBridge33
private theorem root158SharedFracBridge_69e725c3f22a5580 : q11EdgeS003G016082P00AtanH2 = N3.frac (18958206384013206441115820699199493489381864114978344194104483459175223637) (((3465 * 2 ^ 234 : Nat) : Int)) := by simp only [q11EdgeS003G016082P00AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G016082P00AtanH2_exact : hsum (-q11EdgeS003G016082P00AtanDown ^ 2) 2 4 = q11EdgeS003G016082P00AtanH2 := by
  have hBridge1 : q11EdgeS003G016082P00AtanDown = N3.frac (-62241241753) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-62241241753 : Int) * (-62241241753 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (3873972174955390513009 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS003G016082P00AtanDown * q11EdgeS003G016082P00AtanDown) = N3.frac (3873972174955390513009) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G016082P00AtanDown ^ 2) = (q11EdgeS003G016082P00AtanDown * q11EdgeS003G016082P00AtanDown) := pow_two q11EdgeS003G016082P00AtanDown
  have hBridge8 : (q11EdgeS003G016082P00AtanDown ^ 2) = N3.frac (3873972174955390513009) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G016082P00AtanDown ^ 2)) = N3.frac (-3873972174955390513009) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (3873972174955390513009) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G016082P00AtanH2 = N3.frac (18958206384013206441115820699199493489381864114978344194104483459175223637) (((3465 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_69e725c3f22a5580
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G016082P00AtanH3 = N3.frac (8953832472595573406221059345206375125255568967775) (((693 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_7e777e4a7e3c5845
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((693 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt22 : (((693 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt23 : (-3873972174955390513009 : Int) * (8953832472595573406221059345206375125255568967775 : Int) * (((693 * 2 ^ 234 : Nat) : Int) : Int) = (-34686897858047275530664510206484212962521991175593467361206737839284975 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((693 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS003G016082P00AtanDown ^ 2)) * q11EdgeS003G016082P00AtanH3) = N3.frac (-34686897858047275530664510206484212962521991175593467361206737839284975) (((693 * 2 ^ 234 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((693 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt27 : (((3465 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((693 * 2 ^ 234 : Nat) : Int) + (-34686897858047275530664510206484212962521991175593467361206737839284975 : Int) * 5) * (((3465 * 2 ^ 234 : Nat) : Int) : Int) = (18958206384013206441115820699199493489381864114978344194104483459175223637 : Int) * 5 * ((693 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS003G016082P00AtanDown ^ 2)) * q11EdgeS003G016082P00AtanH3)) = N3.frac (18958206384013206441115820699199493489381864114978344194104483459175223637) (((3465 * 2 ^ 234 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (18958206384013206441115820699199493489381864114978344194104483459175223637 : Int) * ((3465 * 2 ^ 234 : Nat) : Int) = (18958206384013206441115820699199493489381864114978344194104483459175223637 : Int) * ((3465 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS003G016082P00AtanDown ^ 2)) * q11EdgeS003G016082P00AtanH3)) = q11EdgeS003G016082P00AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G016082P00AtanDown ^ 2) 2 3 q11EdgeS003G016082P00AtanH3 q11EdgeS003G016082P00AtanH2 q11EdgeS003G016082P00AtanH3_exact hBridge33
private theorem root158SharedFracBridge_590ca1820c2a867a : q11EdgeS003G016082P00AtanH1 = N3.frac (9563529195702564725081311203324278225614217023024175752737839017251636462939000907892335245377147) (((3465 * 2 ^ 312 : Nat) : Int)) := by simp only [q11EdgeS003G016082P00AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G016082P00AtanH1_exact : hsum (-q11EdgeS003G016082P00AtanDown ^ 2) 1 5 = q11EdgeS003G016082P00AtanH1 := by
  have hBridge1 : q11EdgeS003G016082P00AtanDown = N3.frac (-62241241753) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-62241241753 : Int) * (-62241241753 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (3873972174955390513009 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS003G016082P00AtanDown * q11EdgeS003G016082P00AtanDown) = N3.frac (3873972174955390513009) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G016082P00AtanDown ^ 2) = (q11EdgeS003G016082P00AtanDown * q11EdgeS003G016082P00AtanDown) := pow_two q11EdgeS003G016082P00AtanDown
  have hBridge8 : (q11EdgeS003G016082P00AtanDown ^ 2) = N3.frac (3873972174955390513009) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G016082P00AtanDown ^ 2)) = N3.frac (-3873972174955390513009) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (3873972174955390513009) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G016082P00AtanH1 = N3.frac (9563529195702564725081311203324278225614217023024175752737839017251636462939000907892335245377147) (((3465 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_590ca1820c2a867a
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G016082P00AtanH2 = N3.frac (18958206384013206441115820699199493489381864114978344194104483459175223637) (((3465 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_69e725c3f22a5580
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-3873972174955390513009 : Int) * (18958206384013206441115820699199493489381864114978344194104483459175223637 : Int) * (((3465 * 2 ^ 312 : Nat) : Int) : Int) = (-73443564018728810724353135057880728940953771202128736671665111790018940485373448656575732793733 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((3465 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS003G016082P00AtanDown ^ 2)) * q11EdgeS003G016082P00AtanH2) = N3.frac (-73443564018728810724353135057880728940953771202128736671665111790018940485373448656575732793733) (((3465 * 2 ^ 312 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((3465 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 312 : Nat) : Int) + (-73443564018728810724353135057880728940953771202128736671665111790018940485373448656575732793733 : Int) * 3) * (((3465 * 2 ^ 312 : Nat) : Int) : Int) = (9563529195702564725081311203324278225614217023024175752737839017251636462939000907892335245377147 : Int) * 3 * ((3465 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS003G016082P00AtanDown ^ 2)) * q11EdgeS003G016082P00AtanH2)) = N3.frac (9563529195702564725081311203324278225614217023024175752737839017251636462939000907892335245377147) (((3465 * 2 ^ 312 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (9563529195702564725081311203324278225614217023024175752737839017251636462939000907892335245377147 : Int) * ((3465 * 2 ^ 312 : Nat) : Int) = (9563529195702564725081311203324278225614217023024175752737839017251636462939000907892335245377147 : Int) * ((3465 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS003G016082P00AtanDown ^ 2)) * q11EdgeS003G016082P00AtanH2)) = q11EdgeS003G016082P00AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G016082P00AtanDown ^ 2) 1 4 q11EdgeS003G016082P00AtanH2 q11EdgeS003G016082P00AtanH1 q11EdgeS003G016082P00AtanH2_exact hBridge33
private theorem root158SharedFracBridge_549e20a93575373e : q11EdgeS003G016082P00AtanH0 = N3.frac (8700740048113914468925142150647862626310037048532270463843070724618789331678853856049119978661543187964750360762424710837) (((3465 * 2 ^ 390 : Nat) : Int)) := by simp only [q11EdgeS003G016082P00AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G016082P00AtanH0_exact : hsum (-q11EdgeS003G016082P00AtanDown ^ 2) 0 6 = q11EdgeS003G016082P00AtanH0 := by
  have hBridge1 : q11EdgeS003G016082P00AtanDown = N3.frac (-62241241753) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-62241241753 : Int) * (-62241241753 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (3873972174955390513009 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS003G016082P00AtanDown * q11EdgeS003G016082P00AtanDown) = N3.frac (3873972174955390513009) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G016082P00AtanDown ^ 2) = (q11EdgeS003G016082P00AtanDown * q11EdgeS003G016082P00AtanDown) := pow_two q11EdgeS003G016082P00AtanDown
  have hBridge8 : (q11EdgeS003G016082P00AtanDown ^ 2) = N3.frac (3873972174955390513009) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G016082P00AtanDown ^ 2)) = N3.frac (-3873972174955390513009) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (3873972174955390513009) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G016082P00AtanH0 = N3.frac (8700740048113914468925142150647862626310037048532270463843070724618789331678853856049119978661543187964750360762424710837) (((3465 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_549e20a93575373e
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G016082P00AtanH1 = N3.frac (9563529195702564725081311203324278225614217023024175752737839017251636462939000907892335245377147) (((3465 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_590ca1820c2a867a
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-3873972174955390513009 : Int) * (9563529195702564725081311203324278225614217023024175752737839017251636462939000907892335245377147 : Int) * (((3465 * 2 ^ 390 : Nat) : Int) : Int) = (-37048845998525241189857781959985171104445932086146989241142820706741928368367569138107706021735704540527462368014805323 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((3465 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS003G016082P00AtanDown ^ 2)) * q11EdgeS003G016082P00AtanH1) = N3.frac (-37048845998525241189857781959985171104445932086146989241142820706741928368367569138107706021735704540527462368014805323) (((3465 * 2 ^ 390 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((3465 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 390 : Nat) : Int) + (-37048845998525241189857781959985171104445932086146989241142820706741928368367569138107706021735704540527462368014805323 : Int) * 1) * (((3465 * 2 ^ 390 : Nat) : Int) : Int) = (8700740048113914468925142150647862626310037048532270463843070724618789331678853856049119978661543187964750360762424710837 : Int) * 1 * ((3465 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS003G016082P00AtanDown ^ 2)) * q11EdgeS003G016082P00AtanH1)) = N3.frac (8700740048113914468925142150647862626310037048532270463843070724618789331678853856049119978661543187964750360762424710837) (((3465 * 2 ^ 390 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (8700740048113914468925142150647862626310037048532270463843070724618789331678853856049119978661543187964750360762424710837 : Int) * ((3465 * 2 ^ 390 : Nat) : Int) = (8700740048113914468925142150647862626310037048532270463843070724618789331678853856049119978661543187964750360762424710837 : Int) * ((3465 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS003G016082P00AtanDown ^ 2)) * q11EdgeS003G016082P00AtanH1)) = q11EdgeS003G016082P00AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G016082P00AtanDown ^ 2) 0 5 q11EdgeS003G016082P00AtanH1 q11EdgeS003G016082P00AtanH0 q11EdgeS003G016082P00AtanH1_exact hBridge33
theorem q11EdgeS003G016082P00AtanP0_exact : (q11EdgeS003G016082P00AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS003G016082P00AtanP0 := by
  have hBridge1 : q11EdgeS003G016082P00AtanP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS003G016082P00AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_c532b2064beae88f : q11EdgeS003G016082P00AtanP1 = N3.frac (3873972174955390513009) (((1 * 2 ^ 78 : Nat) : Int)) := by simp only [q11EdgeS003G016082P00AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G016082P00AtanP1_exact : (q11EdgeS003G016082P00AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS003G016082P00AtanP1 := by
  have hBridge1 : q11EdgeS003G016082P00AtanP1 = N3.frac (3873972174955390513009) (((1 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_c532b2064beae88f
  have hBridge2 : q11EdgeS003G016082P00AtanP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS003G016082P00AtanDown = N3.frac (-62241241753) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-62241241753 : Int) * (-62241241753 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (3873972174955390513009 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS003G016082P00AtanDown * q11EdgeS003G016082P00AtanDown) = N3.frac (3873972174955390513009) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G016082P00AtanDown ^ 2) = (q11EdgeS003G016082P00AtanDown * q11EdgeS003G016082P00AtanDown) := pow_two q11EdgeS003G016082P00AtanDown
  have hBridge10 : (q11EdgeS003G016082P00AtanDown ^ 2) = N3.frac (3873972174955390513009) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (3873972174955390513009 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (3873972174955390513009 : Int) * 1 * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G016082P00AtanP0 * (q11EdgeS003G016082P00AtanDown ^ 2)) = N3.frac (3873972174955390513009) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (3873972174955390513009 : Int) * ((1 * 2 ^ 78 : Nat) : Int) = (3873972174955390513009 : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G016082P00AtanP0 * (q11EdgeS003G016082P00AtanDown ^ 2)) = q11EdgeS003G016082P00AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G016082P00AtanDown ^ 2) 0 q11EdgeS003G016082P00AtanP0 q11EdgeS003G016082P00AtanP1 q11EdgeS003G016082P00AtanP0_exact hBridge19
private theorem root158SharedFracBridge_83f3f0fb056fc1bd : q11EdgeS003G016082P00AtanP2 = N3.frac (15007660412328598802313673055479600198234081) (((1 * 2 ^ 156 : Nat) : Int)) := by simp only [q11EdgeS003G016082P00AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G016082P00AtanP2_exact : (q11EdgeS003G016082P00AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS003G016082P00AtanP2 := by
  have hBridge1 : q11EdgeS003G016082P00AtanP2 = N3.frac (15007660412328598802313673055479600198234081) (((1 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_83f3f0fb056fc1bd
  have hBridge2 : q11EdgeS003G016082P00AtanP1 = N3.frac (3873972174955390513009) (((1 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_c532b2064beae88f
  have hBridge3 : q11EdgeS003G016082P00AtanDown = N3.frac (-62241241753) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-62241241753 : Int) * (-62241241753 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (3873972174955390513009 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS003G016082P00AtanDown * q11EdgeS003G016082P00AtanDown) = N3.frac (3873972174955390513009) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G016082P00AtanDown ^ 2) = (q11EdgeS003G016082P00AtanDown * q11EdgeS003G016082P00AtanDown) := pow_two q11EdgeS003G016082P00AtanDown
  have hBridge10 : (q11EdgeS003G016082P00AtanDown ^ 2) = N3.frac (3873972174955390513009) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (3873972174955390513009 : Int) * (3873972174955390513009 : Int) * (((1 * 2 ^ 156 : Nat) : Int) : Int) = (15007660412328598802313673055479600198234081 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G016082P00AtanP1 * (q11EdgeS003G016082P00AtanDown ^ 2)) = N3.frac (15007660412328598802313673055479600198234081) (((1 * 2 ^ 156 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (15007660412328598802313673055479600198234081 : Int) * ((1 * 2 ^ 156 : Nat) : Int) = (15007660412328598802313673055479600198234081 : Int) * ((1 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G016082P00AtanP1 * (q11EdgeS003G016082P00AtanDown ^ 2)) = q11EdgeS003G016082P00AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G016082P00AtanDown ^ 2) 1 q11EdgeS003G016082P00AtanP1 q11EdgeS003G016082P00AtanP2 q11EdgeS003G016082P00AtanP1_exact hBridge19
private theorem root158SharedFracBridge_675ea7f28a06ffa9 : q11EdgeS003G016082P00AtanP3 = N3.frac (58139258848540534684972376714686132469213469484387170742457659729) (((1 * 2 ^ 234 : Nat) : Int)) := by simp only [q11EdgeS003G016082P00AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G016082P00AtanP3_exact : (q11EdgeS003G016082P00AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS003G016082P00AtanP3 := by
  have hBridge1 : q11EdgeS003G016082P00AtanP3 = N3.frac (58139258848540534684972376714686132469213469484387170742457659729) (((1 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_675ea7f28a06ffa9
  have hBridge2 : q11EdgeS003G016082P00AtanP2 = N3.frac (15007660412328598802313673055479600198234081) (((1 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_83f3f0fb056fc1bd
  have hBridge3 : q11EdgeS003G016082P00AtanDown = N3.frac (-62241241753) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-62241241753 : Int) * (-62241241753 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (3873972174955390513009 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS003G016082P00AtanDown * q11EdgeS003G016082P00AtanDown) = N3.frac (3873972174955390513009) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G016082P00AtanDown ^ 2) = (q11EdgeS003G016082P00AtanDown * q11EdgeS003G016082P00AtanDown) := pow_two q11EdgeS003G016082P00AtanDown
  have hBridge10 : (q11EdgeS003G016082P00AtanDown ^ 2) = N3.frac (3873972174955390513009) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (15007660412328598802313673055479600198234081 : Int) * (3873972174955390513009 : Int) * (((1 * 2 ^ 234 : Nat) : Int) : Int) = (58139258848540534684972376714686132469213469484387170742457659729 : Int) * ((1 * 2 ^ 156 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G016082P00AtanP2 * (q11EdgeS003G016082P00AtanDown ^ 2)) = N3.frac (58139258848540534684972376714686132469213469484387170742457659729) (((1 * 2 ^ 234 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (58139258848540534684972376714686132469213469484387170742457659729 : Int) * ((1 * 2 ^ 234 : Nat) : Int) = (58139258848540534684972376714686132469213469484387170742457659729 : Int) * ((1 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G016082P00AtanP2 * (q11EdgeS003G016082P00AtanDown ^ 2)) = q11EdgeS003G016082P00AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G016082P00AtanDown ^ 2) 2 q11EdgeS003G016082P00AtanP2 q11EdgeS003G016082P00AtanP3 q11EdgeS003G016082P00AtanP2_exact hBridge19
private theorem root158SharedFracBridge_9c727729846a4770 : q11EdgeS003G016082P00AtanP4 = N3.frac (225229871051775008217935027414946531521848882572694015408289319934921079791950869914561) (((1 * 2 ^ 312 : Nat) : Int)) := by simp only [q11EdgeS003G016082P00AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G016082P00AtanP4_exact : (q11EdgeS003G016082P00AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS003G016082P00AtanP4 := by
  have hBridge1 : q11EdgeS003G016082P00AtanP4 = N3.frac (225229871051775008217935027414946531521848882572694015408289319934921079791950869914561) (((1 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_9c727729846a4770
  have hBridge2 : q11EdgeS003G016082P00AtanP3 = N3.frac (58139258848540534684972376714686132469213469484387170742457659729) (((1 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_675ea7f28a06ffa9
  have hBridge3 : q11EdgeS003G016082P00AtanDown = N3.frac (-62241241753) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-62241241753 : Int) * (-62241241753 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (3873972174955390513009 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS003G016082P00AtanDown * q11EdgeS003G016082P00AtanDown) = N3.frac (3873972174955390513009) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G016082P00AtanDown ^ 2) = (q11EdgeS003G016082P00AtanDown * q11EdgeS003G016082P00AtanDown) := pow_two q11EdgeS003G016082P00AtanDown
  have hBridge10 : (q11EdgeS003G016082P00AtanDown ^ 2) = N3.frac (3873972174955390513009) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (58139258848540534684972376714686132469213469484387170742457659729 : Int) * (3873972174955390513009 : Int) * (((1 * 2 ^ 312 : Nat) : Int) : Int) = (225229871051775008217935027414946531521848882572694015408289319934921079791950869914561 : Int) * ((1 * 2 ^ 234 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G016082P00AtanP3 * (q11EdgeS003G016082P00AtanDown ^ 2)) = N3.frac (225229871051775008217935027414946531521848882572694015408289319934921079791950869914561) (((1 * 2 ^ 312 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (225229871051775008217935027414946531521848882572694015408289319934921079791950869914561 : Int) * ((1 * 2 ^ 312 : Nat) : Int) = (225229871051775008217935027414946531521848882572694015408289319934921079791950869914561 : Int) * ((1 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G016082P00AtanP3 * (q11EdgeS003G016082P00AtanDown ^ 2)) = q11EdgeS003G016082P00AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G016082P00AtanDown ^ 2) 3 q11EdgeS003G016082P00AtanP3 q11EdgeS003G016082P00AtanP4 q11EdgeS003G016082P00AtanP3_exact hBridge19
private theorem root158SharedFracBridge_a5e2109d5d62afea : q11EdgeS003G016082P00AtanP5 = N3.frac (872534253423366977194007867446808151530052689984574541321339609485377437963771360140463236022210257789024049) (((1 * 2 ^ 390 : Nat) : Int)) := by simp only [q11EdgeS003G016082P00AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G016082P00AtanP5_exact : (q11EdgeS003G016082P00AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS003G016082P00AtanP5 := by
  have hBridge1 : q11EdgeS003G016082P00AtanP5 = N3.frac (872534253423366977194007867446808151530052689984574541321339609485377437963771360140463236022210257789024049) (((1 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_a5e2109d5d62afea
  have hBridge2 : q11EdgeS003G016082P00AtanP4 = N3.frac (225229871051775008217935027414946531521848882572694015408289319934921079791950869914561) (((1 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_9c727729846a4770
  have hBridge3 : q11EdgeS003G016082P00AtanDown = N3.frac (-62241241753) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-62241241753 : Int) * (-62241241753 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (3873972174955390513009 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS003G016082P00AtanDown * q11EdgeS003G016082P00AtanDown) = N3.frac (3873972174955390513009) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G016082P00AtanDown ^ 2) = (q11EdgeS003G016082P00AtanDown * q11EdgeS003G016082P00AtanDown) := pow_two q11EdgeS003G016082P00AtanDown
  have hBridge10 : (q11EdgeS003G016082P00AtanDown ^ 2) = N3.frac (3873972174955390513009) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (225229871051775008217935027414946531521848882572694015408289319934921079791950869914561 : Int) * (3873972174955390513009 : Int) * (((1 * 2 ^ 390 : Nat) : Int) : Int) = (872534253423366977194007867446808151530052689984574541321339609485377437963771360140463236022210257789024049 : Int) * ((1 * 2 ^ 312 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G016082P00AtanP4 * (q11EdgeS003G016082P00AtanDown ^ 2)) = N3.frac (872534253423366977194007867446808151530052689984574541321339609485377437963771360140463236022210257789024049) (((1 * 2 ^ 390 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (872534253423366977194007867446808151530052689984574541321339609485377437963771360140463236022210257789024049 : Int) * ((1 * 2 ^ 390 : Nat) : Int) = (872534253423366977194007867446808151530052689984574541321339609485377437963771360140463236022210257789024049 : Int) * ((1 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G016082P00AtanP4 * (q11EdgeS003G016082P00AtanDown ^ 2)) = q11EdgeS003G016082P00AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G016082P00AtanDown ^ 2) 4 q11EdgeS003G016082P00AtanP4 q11EdgeS003G016082P00AtanP5 q11EdgeS003G016082P00AtanP4_exact hBridge19
private theorem root158SharedFracBridge_8cfa42ca77af9954 : q11EdgeS003G016082P00AtanP6 = N3.frac (3380173419457598859036154468835467983944587756663990310072845946879974172784407942222488899941015850014209635149930350263548353441) (((1 * 2 ^ 468 : Nat) : Int)) := by simp only [q11EdgeS003G016082P00AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G016082P00AtanP6_exact : (q11EdgeS003G016082P00AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS003G016082P00AtanP6 := by
  have hBridge1 : q11EdgeS003G016082P00AtanP6 = N3.frac (3380173419457598859036154468835467983944587756663990310072845946879974172784407942222488899941015850014209635149930350263548353441) (((1 * 2 ^ 468 : Nat) : Int)) := root158SharedFracBridge_8cfa42ca77af9954
  have hBridge2 : q11EdgeS003G016082P00AtanP5 = N3.frac (872534253423366977194007867446808151530052689984574541321339609485377437963771360140463236022210257789024049) (((1 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_a5e2109d5d62afea
  have hBridge3 : q11EdgeS003G016082P00AtanDown = N3.frac (-62241241753) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-62241241753 : Int) * (-62241241753 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (3873972174955390513009 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS003G016082P00AtanDown * q11EdgeS003G016082P00AtanDown) = N3.frac (3873972174955390513009) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G016082P00AtanDown ^ 2) = (q11EdgeS003G016082P00AtanDown * q11EdgeS003G016082P00AtanDown) := pow_two q11EdgeS003G016082P00AtanDown
  have hBridge10 : (q11EdgeS003G016082P00AtanDown ^ 2) = N3.frac (3873972174955390513009) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (872534253423366977194007867446808151530052689984574541321339609485377437963771360140463236022210257789024049 : Int) * (3873972174955390513009 : Int) * (((1 * 2 ^ 468 : Nat) : Int) : Int) = (3380173419457598859036154468835467983944587756663990310072845946879974172784407942222488899941015850014209635149930350263548353441 : Int) * ((1 * 2 ^ 390 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G016082P00AtanP5 * (q11EdgeS003G016082P00AtanDown ^ 2)) = N3.frac (3380173419457598859036154468835467983944587756663990310072845946879974172784407942222488899941015850014209635149930350263548353441) (((1 * 2 ^ 468 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (3380173419457598859036154468835467983944587756663990310072845946879974172784407942222488899941015850014209635149930350263548353441 : Int) * ((1 * 2 ^ 468 : Nat) : Int) = (3380173419457598859036154468835467983944587756663990310072845946879974172784407942222488899941015850014209635149930350263548353441 : Int) * ((1 * 2 ^ 468 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G016082P00AtanP5 * (q11EdgeS003G016082P00AtanDown ^ 2)) = q11EdgeS003G016082P00AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G016082P00AtanDown ^ 2) 5 q11EdgeS003G016082P00AtanP5 q11EdgeS003G016082P00AtanP6 q11EdgeS003G016082P00AtanP5_exact hBridge19
def q11EdgeS003G016082P00AtanSeries : QI := ⟨((-2127734600855314344308999054390677777434108490215510884107986540917238406739994314439770401051953198593876370410699955306213968621454550850644060893862340737 : Rat) / (45045 * 2 ^ 507)), ((-2127734600836690942779888066727581856059017244487742738343277191757521389434473853192244333751951944998616033944635080388737379185000619792601604871981193087 : Rat) / (45045 * 2 ^ 507))⟩
def q11EdgeS003G016082P00AtanShifted : QI := ⟨((238026707701939165489052714632440807236566524957306961206843490007619484323749759754022146270870043602733557840853752371281834772503681850755297884496134847195070955252047 : Rat) / (4295825958251953125 * 2 ^ 507)), ((238026707703715231464895968428623672309959940692602213238215426924591028569159041038788724572864146683329324213641503113597621348984983403345350012342390719702387447568049 : Rat) / (4295825958251953125 * 2 ^ 507))⟩
def q11EdgeS003G016082P00AtanPositive : QI := ⟨((2589289329706013397682194928527601725264433713351822415410195501624312432635028172414410243652219758527446655522424548450151062178814344649279622153015878829062861543172431 : Rat) / (4295825958251953125 * 2 ^ 507)), ((2589289329707789463667037808784519558021832508108943790721083957154809968911826300114941613632622587518974849953611978926284090618486926926882503340988441313513975858075313 : Rat) / (4295825958251953125 * 2 ^ 507))⟩
def q11EdgeS003G016082P00AtanValue : QI := ⟨((197713325805 : Rat) / 137438953472), ((790853303221 : Rat) / 549755813888)⟩
private theorem root158SharedFracBridge_e670f7cf9c9595ef : q11EdgeS003G016082P00AtanSeries.lo = N3.frac (-2127734600855314344308999054390677777434108490215510884107986540917238406739994314439770401051953198593876370410699955306213968621454550850644060893862340737) (((45045 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS003G016082P00AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_f374d7f676d4bef7 : q11EdgeS003G016082P00AtanSeries.hi = N3.frac (-2127734600836690942779888066727581856059017244487742738343277191757521389434473853192244333751951944998616033944635080388737379185000619792601604871981193087) (((45045 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS003G016082P00AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G016082P00AtanSeries_exact : atser q11EdgeS003G016082P00AtanRatio = q11EdgeS003G016082P00AtanSeries := by
  refine q11Atser082_exact q11EdgeS003G016082P00AtanRatio q11EdgeS003G016082P00AtanDown q11EdgeS003G016082P00AtanUp q11EdgeS003G016082P00AtanH0 q11EdgeS003G016082P00AtanP6 q11EdgeS003G016082P00AtanSeries
    q11EdgeS003G016082P00AtanDown_exact q11EdgeS003G016082P00AtanUp_exact q11EdgeS003G016082P00AtanH0_exact q11EdgeS003G016082P00AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G016082P00AtanDown = N3.frac (-62241241753) (549755813888) := rfl
  have hBridge5 : q11EdgeS003G016082P00AtanUp = N3.frac (-124482483505) (1099511627776) := rfl
  have hBridge6 : q11EdgeS003G016082P00AtanH0 = N3.frac (8700740048113914468925142150647862626310037048532270463843070724618789331678853856049119978661543187964750360762424710837) (((3465 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_549e20a93575373e
  have hBridge7 : q11EdgeS003G016082P00AtanP6 = N3.frac (3380173419457598859036154468835467983944587756663990310072845946879974172784407942222488899941015850014209635149930350263548353441) (((1 * 2 ^ 468 : Nat) : Int)) := root158SharedFracBridge_8cfa42ca77af9954
  have hInt8 : 0 < (549755813888 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 549755813887 rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : (-62241241753 : Int) * 1 < (0 : Int) * 549755813888 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 62241241752 rfl
  have hBridge11 : q11EdgeS003G016082P00AtanDown < (0 : Rat) := by simpa only [hBridge4, hBridge1] using N3.lt hInt8 hInt9 hInt10
  have hInt12 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((3465 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt14 : (((3465 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt15 : (-62241241753 : Int) * (8700740048113914468925142150647862626310037048532270463843070724618789331678853856049119978661543187964750360762424710837 : Int) * (((3465 * 2 ^ 429 : Nat) : Int) : Int) = (-541544864764667002143534378658363963296896514268083639762038010424874955559200844212309538034775310926164347246508041825666835977261 : Int) * 549755813888 * ((3465 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS003G016082P00AtanDown * q11EdgeS003G016082P00AtanH0) = N3.frac (-541544864764667002143534378658363963296896514268083639762038010424874955559200844212309538034775310926164347246508041825666835977261) (((3465 * 2 ^ 429 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (-q11EdgeS003G016082P00AtanDown) = N3.frac (62241241753) (549755813888) := (congrArg (fun a : Rat => -a) hBridge4).trans (N3.neg (-62241241753) (549755813888))
  have hInt18 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (((1 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (62241241753 : Int) * (3380173419457598859036154468835467983944587756663990310072845946879974172784407942222488899941015850014209635149930350263548353441 : Int) * (((1 * 2 ^ 507 : Nat) : Int) : Int) = (210386190967525084718166258862239667169586609118447357678893435620482668562670527880843187734587794961139210386588741331865480330126370422073 : Int) * 549755813888 * ((1 * 2 ^ 468 : Nat) : Int) := rfl
  have hBridge22 : ((-q11EdgeS003G016082P00AtanDown) * q11EdgeS003G016082P00AtanP6) = N3.frac (210386190967525084718166258862239667169586609118447357678893435620482668562670527880843187734587794961139210386588741331865480330126370422073) (((1 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hBridge23 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt24 : (((1 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((13 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt27 : (13 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (210386190967525084718166258862239667169586609118447357678893435620482668562670527880843187734587794961139210386588741331865480330126370422073 : Int) * 1 * (((13 * 2 ^ 507 : Nat) : Int) : Int) = (210386190967525084718166258862239667169586609118447357678893435620482668562670527880843187734587794961139210386588741331865480330126370422073 : Int) * ((1 * 2 ^ 507 : Nat) : Int) * (13 : Int) := rfl
  have hBridge29 : (((-q11EdgeS003G016082P00AtanDown) * q11EdgeS003G016082P00AtanP6) / (13 : Rat)) = N3.frac (210386190967525084718166258862239667169586609118447357678893435620482668562670527880843187734587794961139210386588741331865480330126370422073) (((13 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge22 hBridge23).trans (N3.div hInt24 hInt27 hInt25 hInt26 hInt28)
  have hInt30 : (((3465 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((13 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt32 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt33 : ((-541544864764667002143534378658363963296896514268083639762038010424874955559200844212309538034775310926164347246508041825666835977261 : Int) * ((13 * 2 ^ 507 : Nat) : Int) - (210386190967525084718166258862239667169586609118447357678893435620482668562670527880843187734587794961139210386588741331865480330126370422073 : Int) * ((3465 * 2 ^ 429 : Nat) : Int)) * (((45045 * 2 ^ 507 : Nat) : Int) : Int) = (-2127734600855314344308999054390677777434108490215510884107986540917238406739994314439770401051953198593876370410699955306213968621454550850644060893862340737 : Int) * ((3465 * 2 ^ 429 : Nat) : Int) * ((13 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge34 : ((q11EdgeS003G016082P00AtanDown * q11EdgeS003G016082P00AtanH0) - (((-q11EdgeS003G016082P00AtanDown) * q11EdgeS003G016082P00AtanP6) / (13 : Rat))) = N3.frac (-2127734600855314344308999054390677777434108490215510884107986540917238406739994314439770401051953198593876370410699955306213968621454550850644060893862340737) (((45045 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge29).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (((3465 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt36 : (((13 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt37 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt38 : ((-541544864764667002143534378658363963296896514268083639762038010424874955559200844212309538034775310926164347246508041825666835977261 : Int) * ((13 * 2 ^ 507 : Nat) : Int) + (210386190967525084718166258862239667169586609118447357678893435620482668562670527880843187734587794961139210386588741331865480330126370422073 : Int) * ((3465 * 2 ^ 429 : Nat) : Int)) * (((45045 * 2 ^ 507 : Nat) : Int) : Int) = (-2127734600853856368005594105553580885260193169322025648906795700728523675231144369546631094293738955302875676991619260578234908644024723071956285146837374847 : Int) * ((3465 * 2 ^ 429 : Nat) : Int) * ((13 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge39 : ((q11EdgeS003G016082P00AtanDown * q11EdgeS003G016082P00AtanH0) + (((-q11EdgeS003G016082P00AtanDown) * q11EdgeS003G016082P00AtanP6) / (13 : Rat))) = N3.frac (-2127734600853856368005594105553580885260193169322025648906795700728523675231144369546631094293738955302875676991619260578234908644024723071956285146837374847) (((45045 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge29).trans (N3.add hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt43 : ((-124482483505 : Int) * 549755813888 - (-62241241753 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 549755813888 := rfl
  have hBridge44 : (q11EdgeS003G016082P00AtanUp - q11EdgeS003G016082P00AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt46 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt48 : ((-2127734600853856368005594105553580885260193169322025648906795700728523675231144369546631094293738955302875676991619260578234908644024723071956285146837374847 : Int) * 1099511627776 + (1 : Int) * ((45045 * 2 ^ 507 : Nat) : Int)) * (((45045 * 2 ^ 507 : Nat) : Int) : Int) = (-2127734600836690942779888066727581856059017244487742738343277191757521389434473853192244333751951944998616033944635080388737379185000619792601604871981193087 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) * 1099511627776 := rfl
  have hBridge49 : (((q11EdgeS003G016082P00AtanDown * q11EdgeS003G016082P00AtanH0) + (((-q11EdgeS003G016082P00AtanDown) * q11EdgeS003G016082P00AtanP6) / (13 : Rat))) + (q11EdgeS003G016082P00AtanUp - q11EdgeS003G016082P00AtanDown)) = N3.frac (-2127734600836690942779888066727581856059017244487742738343277191757521389434473853192244333751951944998616033944635080388737379185000619792601604871981193087) (((45045 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge39 hBridge44).trans (N3.add hInt45 hInt46 hInt47 hInt48)
  have hInt50 : (2 : Nat) * 6 + 1 = 13 := rfl
  have hBridge51 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt50
  have hBridge52 : q11EdgeS003G016082P00AtanSeries.lo = N3.frac (-2127734600855314344308999054390677777434108490215510884107986540917238406739994314439770401051953198593876370410699955306213968621454550850644060893862340737) (((45045 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_e670f7cf9c9595ef
  have hBridge53 : q11EdgeS003G016082P00AtanSeries.hi = N3.frac (-2127734600836690942779888066727581856059017244487742738343277191757521389434473853192244333751951944998616033944635080388737379185000619792601604871981193087) (((45045 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_f374d7f676d4bef7
  have hInt54 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt55 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt56 : (-2127734600855314344308999054390677777434108490215510884107986540917238406739994314439770401051953198593876370410699955306213968621454550850644060893862340737 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) = (-2127734600855314344308999054390677777434108490215510884107986540917238406739994314439770401051953198593876370410699955306213968621454550850644060893862340737 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge57 : ((q11EdgeS003G016082P00AtanDown * q11EdgeS003G016082P00AtanH0) - (((-q11EdgeS003G016082P00AtanDown) * q11EdgeS003G016082P00AtanP6) / (13 : Rat))) = q11EdgeS003G016082P00AtanSeries.lo := by simpa only [hBridge34, hBridge52] using N3.eq hInt54 hInt55 hInt56
  have hInt58 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt59 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt60 : (-2127734600836690942779888066727581856059017244487742738343277191757521389434473853192244333751951944998616033944635080388737379185000619792601604871981193087 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) = (-2127734600836690942779888066727581856059017244487742738343277191757521389434473853192244333751951944998616033944635080388737379185000619792601604871981193087 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge61 : (((q11EdgeS003G016082P00AtanDown * q11EdgeS003G016082P00AtanH0) + (((-q11EdgeS003G016082P00AtanDown) * q11EdgeS003G016082P00AtanP6) / (13 : Rat))) + (q11EdgeS003G016082P00AtanUp - q11EdgeS003G016082P00AtanDown)) = q11EdgeS003G016082P00AtanSeries.hi := by simpa only [hBridge49, hBridge53] using N3.eq hInt58 hInt59 hInt60
  simp only [q11QIFields082, q11AtserFinish082, abs_of_neg hBridge11, nAtan, hBridge51]
  exact ⟨hBridge57, hBridge61⟩
private theorem root158SharedFracBridge_1d9e5817676401ab : q11EdgeS003G016082P00AtanShifted.lo = N3.frac (238026707701939165489052714632440807236566524957306961206843490007619484323749759754022146270870043602733557840853752371281834772503681850755297884496134847195070955252047) (((4295825958251953125 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS003G016082P00AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_01ec93c805176224 : q11EdgeS003G016082P00AtanShifted.hi = N3.frac (238026707703715231464895968428623672309959940692602213238215426924591028569159041038788724572864146683329324213641503113597621348984983403345350012342390719702387447568049) (((4295825958251953125 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS003G016082P00AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G016082P00AtanShifted_exact : atanS q11EdgeS003G016082P00AtanReduced = q11EdgeS003G016082P00AtanShifted := by
  refine q11AtanS082_exact q11EdgeS003G016082P00AtanReduced q11EdgeS003G016082P00AtanRatio q11EdgeS003G016082P00AtanIndex q11EdgeS003G016082P00AtanSeries q11EdgeS003G016082P00AtanShifted
    q11EdgeS003G016082P00AtanIndex_exact q11EdgeS003G016082P00AtanRatio_exact q11EdgeS003G016082P00AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt4 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge5 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt4
  have hBridge6 : (atTab 1).lo = N3.frac (244978663126864154172) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge7 : (atTab 1).hi = N3.frac (244978663126864154174) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge8 : q11EdgeS003G016082P00AtanSeries.lo = N3.frac (-2127734600855314344308999054390677777434108490215510884107986540917238406739994314439770401051953198593876370410699955306213968621454550850644060893862340737) (((45045 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_e670f7cf9c9595ef
  have hBridge9 : q11EdgeS003G016082P00AtanSeries.hi = N3.frac (-2127734600836690942779888066727581856059017244487742738343277191757521389434473853192244333751951944998616033944635080388737379185000619792601604871981193087) (((45045 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_f374d7f676d4bef7
  have hInt10 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt12 : (((4295825958251953125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt13 : ((244978663126864154172 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) + (-2127734600855314344308999054390677777434108490215510884107986540917238406739994314439770401051953198593876370410699955306213968621454550850644060893862340737 : Int) * 1000000000000000000000) * (((4295825958251953125 * 2 ^ 507 : Nat) : Int) : Int) = (238026707701939165489052714632440807236566524957306961206843490007619484323749759754022146270870043602733557840853752371281834772503681850755297884496134847195070955252047 : Int) * 1000000000000000000000 * ((45045 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge14 : ((atTab 1).lo + q11EdgeS003G016082P00AtanSeries.lo) = N3.frac (238026707701939165489052714632440807236566524957306961206843490007619484323749759754022146270870043602733557840853752371281834772503681850755297884496134847195070955252047) (((4295825958251953125 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge6 hBridge8).trans (N3.add hInt10 hInt11 hInt12 hInt13)
  have hInt15 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt17 : (((4295825958251953125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt18 : ((244978663126864154174 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) + (-2127734600836690942779888066727581856059017244487742738343277191757521389434473853192244333751951944998616033944635080388737379185000619792601604871981193087 : Int) * 1000000000000000000000) * (((4295825958251953125 * 2 ^ 507 : Nat) : Int) : Int) = (238026707703715231464895968428623672309959940692602213238215426924591028569159041038788724572864146683329324213641503113597621348984983403345350012342390719702387447568049 : Int) * 1000000000000000000000 * ((45045 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge19 : ((atTab 1).hi + q11EdgeS003G016082P00AtanSeries.hi) = N3.frac (238026707703715231464895968428623672309959940692602213238215426924591028569159041038788724572864146683329324213641503113597621348984983403345350012342390719702387447568049) (((4295825958251953125 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge7 hBridge9).trans (N3.add hInt15 hInt16 hInt17 hInt18)
  have hBridge20 : q11EdgeS003G016082P00AtanShifted.lo = N3.frac (238026707701939165489052714632440807236566524957306961206843490007619484323749759754022146270870043602733557840853752371281834772503681850755297884496134847195070955252047) (((4295825958251953125 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_1d9e5817676401ab
  have hBridge21 : q11EdgeS003G016082P00AtanShifted.hi = N3.frac (238026707703715231464895968428623672309959940692602213238215426924591028569159041038788724572864146683329324213641503113597621348984983403345350012342390719702387447568049) (((4295825958251953125 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_01ec93c805176224
  have hInt22 : (((4295825958251953125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt23 : (((4295825958251953125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt24 : (238026707701939165489052714632440807236566524957306961206843490007619484323749759754022146270870043602733557840853752371281834772503681850755297884496134847195070955252047 : Int) * ((4295825958251953125 * 2 ^ 507 : Nat) : Int) = (238026707701939165489052714632440807236566524957306961206843490007619484323749759754022146270870043602733557840853752371281834772503681850755297884496134847195070955252047 : Int) * ((4295825958251953125 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge25 : ((atTab 1).lo + q11EdgeS003G016082P00AtanSeries.lo) = q11EdgeS003G016082P00AtanShifted.lo := by simpa only [hBridge14, hBridge20] using N3.eq hInt22 hInt23 hInt24
  have hInt26 : (((4295825958251953125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt27 : (((4295825958251953125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt28 : (238026707703715231464895968428623672309959940692602213238215426924591028569159041038788724572864146683329324213641503113597621348984983403345350012342390719702387447568049 : Int) * ((4295825958251953125 * 2 ^ 507 : Nat) : Int) = (238026707703715231464895968428623672309959940692602213238215426924591028569159041038788724572864146683329324213641503113597621348984983403345350012342390719702387447568049 : Int) * ((4295825958251953125 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge29 : ((atTab 1).hi + q11EdgeS003G016082P00AtanSeries.hi) = q11EdgeS003G016082P00AtanShifted.hi := by simpa only [hBridge19, hBridge21] using N3.eq hInt26 hInt27 hInt28
  simp only [q11QIFields082, q11EdgeS003G016082P00AtanIndex, add]
  exact ⟨hBridge25, hBridge29⟩
private theorem root158SharedFracBridge_a2cab3fea9085bff : q11EdgeS003G016082P00AtanPositive.lo = N3.frac (2589289329706013397682194928527601725264433713351822415410195501624312432635028172414410243652219758527446655522424548450151062178814344649279622153015878829062861543172431) (((4295825958251953125 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS003G016082P00AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_69cff95a1119aa95 : q11EdgeS003G016082P00AtanPositive.hi = N3.frac (2589289329707789463667037808784519558021832508108943790721083957154809968911826300114941613632622587518974849953611978926284090618486926926882503340988441313513975858075313) (((4295825958251953125 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS003G016082P00AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G016082P00AtanPositive_exact : atanP q11EdgeS003G016082P00AtanMagnitude = q11EdgeS003G016082P00AtanPositive := by
  refine q11AtanP082_exact q11EdgeS003G016082P00AtanMagnitude q11EdgeS003G016082P00AtanReduced q11EdgeS003G016082P00AtanShifted q11EdgeS003G016082P00AtanPositive
    q11EdgeS003G016082P00AtanReduced_exact q11EdgeS003G016082P00AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G016082P00AtanMagnitude = N3.frac (167981038364560533639) (22344647806250000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (22344647806250000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 22344647806249999999 rfl
  have hInt7 : (1 : Int) * 22344647806250000000 < (167981038364560533639 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 145636390558310533638 rfl
  have hBridge8 : (1 : Rat) < q11EdgeS003G016082P00AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS003G016082P00AtanShifted.lo = N3.frac (238026707701939165489052714632440807236566524957306961206843490007619484323749759754022146270870043602733557840853752371281834772503681850755297884496134847195070955252047) (((4295825958251953125 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_1d9e5817676401ab
  have hBridge24 : q11EdgeS003G016082P00AtanShifted.hi = N3.frac (238026707703715231464895968428623672309959940692602213238215426924591028569159041038788724572864146683329324213641503113597621348984983403345350012342390719702387447568049) (((4295825958251953125 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_01ec93c805176224
  have hInt25 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (((4295825958251953125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt32 : (((4295825958251953125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt33 : ((157079632679489661923 : Int) * ((4295825958251953125 * 2 ^ 507 : Nat) : Int) - (238026707703715231464895968428623672309959940692602213238215426924591028569159041038788724572864146683329324213641503113597621348984983403345350012342390719702387447568049 : Int) * 100000000000000000000) * (((4295825958251953125 * 2 ^ 507 : Nat) : Int) : Int) = (2589289329706013397682194928527601725264433713351822415410195501624312432635028172414410243652219758527446655522424548450151062178814344649279622153015878829062861543172431 : Int) * 100000000000000000000 * ((4295825958251953125 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS003G016082P00AtanShifted.hi) = N3.frac (2589289329706013397682194928527601725264433713351822415410195501624312432635028172414410243652219758527446655522424548450151062178814344649279622153015878829062861543172431) (((4295825958251953125 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (((4295825958251953125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt42 : (((4295825958251953125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt43 : ((314159265358979323847 : Int) * ((4295825958251953125 * 2 ^ 507 : Nat) : Int) - (238026707701939165489052714632440807236566524957306961206843490007619484323749759754022146270870043602733557840853752371281834772503681850755297884496134847195070955252047 : Int) * 200000000000000000000) * (((4295825958251953125 * 2 ^ 507 : Nat) : Int) : Int) = (2589289329707789463667037808784519558021832508108943790721083957154809968911826300114941613632622587518974849953611978926284090618486926926882503340988441313513975858075313 : Int) * 200000000000000000000 * ((4295825958251953125 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS003G016082P00AtanShifted.lo) = N3.frac (2589289329707789463667037808784519558021832508108943790721083957154809968911826300114941613632622587518974849953611978926284090618486926926882503340988441313513975858075313) (((4295825958251953125 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS003G016082P00AtanPositive.lo = N3.frac (2589289329706013397682194928527601725264433713351822415410195501624312432635028172414410243652219758527446655522424548450151062178814344649279622153015878829062861543172431) (((4295825958251953125 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_a2cab3fea9085bff
  have hBridge46 : q11EdgeS003G016082P00AtanPositive.hi = N3.frac (2589289329707789463667037808784519558021832508108943790721083957154809968911826300114941613632622587518974849953611978926284090618486926926882503340988441313513975858075313) (((4295825958251953125 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_69cff95a1119aa95
  have hInt47 : (((4295825958251953125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt48 : (((4295825958251953125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt49 : (2589289329706013397682194928527601725264433713351822415410195501624312432635028172414410243652219758527446655522424548450151062178814344649279622153015878829062861543172431 : Int) * ((4295825958251953125 * 2 ^ 507 : Nat) : Int) = (2589289329706013397682194928527601725264433713351822415410195501624312432635028172414410243652219758527446655522424548450151062178814344649279622153015878829062861543172431 : Int) * ((4295825958251953125 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS003G016082P00AtanShifted.hi) = q11EdgeS003G016082P00AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((4295825958251953125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt52 : (((4295825958251953125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt53 : (2589289329707789463667037808784519558021832508108943790721083957154809968911826300114941613632622587518974849953611978926284090618486926926882503340988441313513975858075313 : Int) * ((4295825958251953125 * 2 ^ 507 : Nat) : Int) = (2589289329707789463667037808784519558021832508108943790721083957154809968911826300114941613632622587518974849953611978926284090618486926926882503340988441313513975858075313 : Int) * ((4295825958251953125 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS003G016082P00AtanShifted.lo) = q11EdgeS003G016082P00AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS003G016082P00AtanValue_exact : atanI q11EdgeS003G016082P00AtanArgument = q11EdgeS003G016082P00AtanValue := by
  refine q11AtanI082_exact q11EdgeS003G016082P00AtanArgument q11EdgeS003G016082P00AtanMagnitude q11EdgeS003G016082P00AtanPositive q11EdgeS003G016082P00AtanValue
    q11EdgeS003G016082P00AtanMagnitude_exact q11EdgeS003G016082P00AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G016082P00AtanArgument = N3.frac (167981038364560533639) (22344647806250000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (22344647806250000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 22344647806249999999 rfl
  have hInt7 : (0 : Int) * 22344647806250000000 ≤ (167981038364560533639 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 167981038364560533639 rfl
  have hBridge8 : (0 : Rat) ≤ q11EdgeS003G016082P00AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS003G016082P00AtanPositive.lo = N3.frac (2589289329706013397682194928527601725264433713351822415410195501624312432635028172414410243652219758527446655522424548450151062178814344649279622153015878829062861543172431) (((4295825958251953125 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_a2cab3fea9085bff
  have hBridge10 : q11EdgeS003G016082P00AtanPositive.hi = N3.frac (2589289329707789463667037808784519558021832508108943790721083957154809968911826300114941613632622587518974849953611978926284090618486926926882503340988441313513975858075313) (((4295825958251953125 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_69cff95a1119aa95
  have hInt11 : 0 < ((4295825958251953125 * 2 ^ 507) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 4295825958251953125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt12 : (1581706606440 : Int) * ((4295825958251953125 * 2 ^ 507 : Nat) : Int) ≤ (2589289329706013397682194928527601725264433713351822415410195501624312432635028172414410243652219758527446655522424548450151062178814344649279622153015878829062861543172431 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 740013678971707534202523053892212181656301203241277868203422245450634793980890956941804142400102068671478105082436738084519477316427985377689305416643751962030907857043456 rfl
  have hInt13 : (2589289329706013397682194928527601725264433713351822415410195501624312432635028172414410243652219758527446655522424548450151062178814344649279622153015878829062861543172431 : Int) * 1099511627776 < ((1581706606440 : Int)+1) * ((4295825958251953125 * 2 ^ 507 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 1059911613175286002598552750473012474247002519463920538074347037702323541700854225244681469279833878091970267555819406918046334708833337011070259100732248037969092142956543 rfl
  have hBridge14 : (rdn q11EdgeS003G016082P00AtanPositive.lo) = N3.frac (1581706606440) 1099511627776 := root129_rdn_cert (1581706606440 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((4295825958251953125 * 2 ^ 507) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 4295825958251953125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt16 : ((1581706606442 : Int)-1) * ((4295825958251953125 * 2 ^ 507 : Nat) : Int) < (2589289329707789463667037808784519558021832508108943790721083957154809968911826300114941613632622587518974849953611978926284090618486926926882503340988441313513975858075313 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 892893588856893812289426629296670856736055416614863259029588685157596347659508242059334255390695694741139835808037410702856021815600065284170551403983142237953751030693887 rfl
  have hInt17 : (2589289329707789463667037808784519558021832508108943790721083957154809968911826300114941613632622587518974849953611978926284090618486926926882503340988441313513975858075313 : Int) * 1099511627776 ≤ (1581706606442 : Int) * ((4295825958251953125 * 2 ^ 507 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 907031703290099724511649175068553799167248306090335147248180597995361988022236940127151356289240252022308536830218734299709790209661257104589013113392857762046248969306112 rfl
  have hBridge18 : (rup q11EdgeS003G016082P00AtanPositive.hi) = N3.frac (1581706606442) 1099511627776 := root129_rup_cert (1581706606442 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS003G016082P00AtanValue.lo = N3.frac (197713325805) (137438953472) := rfl
  have hBridge20 : q11EdgeS003G016082P00AtanValue.hi = N3.frac (790853303221) (549755813888) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1581706606440 : Int) * 137438953472 = (197713325805 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn q11EdgeS003G016082P00AtanPositive.lo) = q11EdgeS003G016082P00AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1581706606442 : Int) * 549755813888 = (790853303221 : Int) * 1099511627776 := rfl
  have hBridge28 : (rup q11EdgeS003G016082P00AtanPositive.hi) = q11EdgeS003G016082P00AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS003G016082P00 : EV := ⟨⟨((-57977767765 : Rat) / 549755813888), ((-115955535527 : Rat) / 1099511627776)⟩, ⟨((1668689413059 : Rat) / 2199023255552), ((1668689413061 : Rat) / 2199023255552)⟩, ⟨((197713325805 : Rat) / 137438953472), ((790853303221 : Rat) / 549755813888)⟩⟩
theorem q11EdgeS003G016082P00AtU_exact : edge q11EdgeS003G016082P00U q11EdgeS003G016082Y = q11EdgeS003G016082P00 := by
  refine q11Edge082_exact q11EdgeS003G016082P00U q11EdgeS003G016082Y q11EdgeS003G016082P00LogArgument q11EdgeS003G016082P00AtanArgument q11EdgeS003G016082P00LogValue q11EdgeS003G016082P00AtanValue q11EdgeS003G016082P00
    q11EdgeS003G016082P00LogArgument_exact q11EdgeS003G016082P00AtanArgument_exact q11EdgeS003G016082P00LogValue_exact q11EdgeS003G016082P00AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G016082P00U = N3.frac (167981038364560533639) (79343669753721805000) := rfl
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
  have hInt18 : (0 : Int) * 79343669753721805000 ≤ (167981038364560533639 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 167981038364560533639 rfl
  have hBridge19 : (0 : Rat) ≤ q11EdgeS003G016082P00U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt21 : 0 < (15868733950744361 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 15868733950744360 rfl
  have hInt22 : (0 : Int) * 15868733950744361 ≤ (4468929561250000 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 4468929561250000 rfl
  have hBridge23 : (0 : Rat) ≤ q11EdgeS003G016082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS003G016082P00LogValue.lo = N3.frac (1668689413059) (1099511627776) := rfl
  have hBridge25 : q11EdgeS003G016082P00LogValue.hi = N3.frac (1668689413061) (1099511627776) := rfl
  have hInt26 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) * (1668689413059 : Int) * (2199023255552 : Int) = (1668689413059 : Int) * 2 * 1099511627776 := rfl
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS003G016082P00LogValue.lo) = N3.frac (1668689413059) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1 : Int) * (1668689413061 : Int) * (2199023255552 : Int) = (1668689413061 : Int) * 2 * 1099511627776 := rfl
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS003G016082P00LogValue.hi) = N3.frac (1668689413061) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS003G016082P00AtanValue.lo = N3.frac (197713325805) (137438953472) := rfl
  have hBridge37 : q11EdgeS003G016082P00AtanValue.hi = N3.frac (790853303221) (549755813888) := rfl
  have hInt38 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : ((1668689413059 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (-530333842493 : Int) * 2199023255552 * 1 := rfl
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G016082P00LogValue.lo) - (1 : Rat)) = N3.frac (-530333842493) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (79343669753721805000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt44 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (174478574969272077699629711360000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (167981038364560533639 : Int) * (-530333842493 : Int) * (174478574969272077699629711360000 : Int) = (-89086029541841436360069454122027 : Int) * 79343669753721805000 * 2199023255552 := rfl
  have hBridge47 : (q11EdgeS003G016082P00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G016082P00LogValue.lo) - (1 : Rat))) = N3.frac (-89086029541841436360069454122027) (174478574969272077699629711360000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (15868733950744361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt50 : (136311386694743810702835712 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (4468929561250000 : Int) * (197713325805 : Int) * (136311386694743810702835712 : Int) = (55222932896438559566015625 : Int) * 15868733950744361 * 137438953472 := rfl
  have hBridge52 : (q11EdgeS003G016082Y * q11EdgeS003G016082P00AtanValue.lo) = N3.frac (55222932896438559566015625) (136311386694743810702835712) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (174478574969272077699629711360000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (136311386694743810702835712 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt55 : (174478574969272077699629711360000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt56 : ((-89086029541841436360069454122027 : Int) * 136311386694743810702835712 + (55222932896438559566015625 : Int) * 174478574969272077699629711360000) * (174478574969272077699629711360000 : Int) = (-18400675434400080115569454122027 : Int) * 174478574969272077699629711360000 * 136311386694743810702835712 := rfl
  have hBridge57 : ((q11EdgeS003G016082P00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G016082P00LogValue.lo) - (1 : Rat))) + (q11EdgeS003G016082Y * q11EdgeS003G016082P00AtanValue.lo)) = N3.frac (-18400675434400080115569454122027) (174478574969272077699629711360000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt59 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt60 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt61 : ((1668689413061 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (-530333842491 : Int) * 2199023255552 * 1 := rfl
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G016082P00LogValue.hi) - (1 : Rat)) = N3.frac (-530333842491) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (79343669753721805000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt64 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt65 : (174478574969272077699629711360000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt66 : (167981038364560533639 : Int) * (-530333842491 : Int) * (174478574969272077699629711360000 : Int) = (-89086029541505474283340333054749 : Int) * 79343669753721805000 * 2199023255552 := rfl
  have hBridge67 : (q11EdgeS003G016082P00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G016082P00LogValue.hi) - (1 : Rat))) = N3.frac (-89086029541505474283340333054749) (174478574969272077699629711360000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (15868733950744361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : (545245546778975242811342848 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt71 : (4468929561250000 : Int) * (790853303221 : Int) * (545245546778975242811342848 : Int) = (220891731586033546361640625 : Int) * 15868733950744361 * 549755813888 := rfl
  have hBridge72 : (q11EdgeS003G016082Y * q11EdgeS003G016082P00AtanValue.hi) = N3.frac (220891731586033546361640625) (545245546778975242811342848) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (174478574969272077699629711360000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (545245546778975242811342848 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (174478574969272077699629711360000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : ((-89086029541505474283340333054749 : Int) * 545245546778975242811342848 + (220891731586033546361640625 : Int) * 174478574969272077699629711360000) * (174478574969272077699629711360000 : Int) = (-18400675433974739447615333054749 : Int) * 174478574969272077699629711360000 * 545245546778975242811342848 := rfl
  have hBridge77 : ((q11EdgeS003G016082P00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G016082P00LogValue.hi) - (1 : Rat))) + (q11EdgeS003G016082Y * q11EdgeS003G016082P00AtanValue.hi)) = N3.frac (-18400675433974739447615333054749) (174478574969272077699629711360000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (174478574969272077699629711360000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt79 : (-115955535530 : Int) * 174478574969272077699629711360000 ≤ (-18400675434400080115569454122027 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 18109070041752960554464914178048 rfl
  have hInt80 : (-18400675434400080115569454122027 : Int) * 1099511627776 < ((-115955535530 : Int)+1) * 174478574969272077699629711360000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 156369504927519117145164797181951 rfl
  have hBridge81 : (rdn ((q11EdgeS003G016082P00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G016082P00LogValue.lo) - (1 : Rat))) + (q11EdgeS003G016082Y * q11EdgeS003G016082P00AtanValue.lo))) = N3.frac (-115955535530) 1099511627776 := root129_rdn_cert (-115955535530 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (174478574969272077699629711360000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt83 : ((-115955535527 : Int)-1) * 174478574969272077699629711360000 < (-18400675433974739447615333054749 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 136818930284775579525413680971775 rfl
  have hInt84 : (-18400675433974739447615333054749 : Int) * 1099511627776 ≤ (-115955535527 : Int) * 174478574969272077699629711360000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 37659644684496498174216030388224 rfl
  have hBridge85 : (rup ((q11EdgeS003G016082P00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G016082P00LogValue.hi) - (1 : Rat))) + (q11EdgeS003G016082Y * q11EdgeS003G016082P00AtanValue.hi))) = N3.frac (-115955535527) 1099511627776 := root129_rup_cert (-115955535527 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS003G016082P00.g.lo = N3.frac (-57977767765) (549755813888) := rfl
  have hInt87 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (-115955535530 : Int) * 549755813888 = (-57977767765 : Int) * 1099511627776 := rfl
  have hBridge90 : (rdn ((q11EdgeS003G016082P00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G016082P00LogValue.lo) - (1 : Rat))) + (q11EdgeS003G016082Y * q11EdgeS003G016082P00AtanValue.lo))) = q11EdgeS003G016082P00.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS003G016082P00.g.hi = N3.frac (-115955535527) (1099511627776) := rfl
  have hInt92 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (-115955535527 : Int) * 1099511627776 = (-115955535527 : Int) * 1099511627776 := rfl
  have hBridge95 : (rup ((q11EdgeS003G016082P00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G016082P00LogValue.hi) - (1 : Rat))) + (q11EdgeS003G016082Y * q11EdgeS003G016082P00AtanValue.hi))) = q11EdgeS003G016082P00.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS003G016082P00.l.lo = N3.frac (1668689413059) (2199023255552) := rfl
  have hInt97 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (1668689413059 : Int) * 2199023255552 = (1668689413059 : Int) * 2199023255552 := rfl
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS003G016082P00LogValue.lo) = q11EdgeS003G016082P00.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS003G016082P00.l.hi = N3.frac (1668689413061) (2199023255552) := rfl
  have hInt102 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (1668689413061 : Int) * 2199023255552 = (1668689413061 : Int) * 2199023255552 := rfl
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS003G016082P00LogValue.hi) = q11EdgeS003G016082P00.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS003G016082P00.a.lo = N3.frac (197713325805) (137438953472) := rfl
  have hInt107 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (197713325805 : Int) * 137438953472 = (197713325805 : Int) * 137438953472 := rfl
  have hBridge110 : q11EdgeS003G016082P00AtanValue.lo = q11EdgeS003G016082P00.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS003G016082P00.a.hi = N3.frac (790853303221) (549755813888) := rfl
  have hInt112 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt113 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt114 : (790853303221 : Int) * 549755813888 = (790853303221 : Int) * 549755813888 := rfl
  have hBridge115 : q11EdgeS003G016082P00AtanValue.hi = q11EdgeS003G016082P00.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS003G016082P00_exact : edge (q11EdgeS003G016082X - pinnedEdge 0) q11EdgeS003G016082Y = q11EdgeS003G016082P00 := by
  rw [q11EdgeS003G016082P00U_exact]
  exact q11EdgeS003G016082P00AtU_exact

end Li2Lean.P0.Q11Data
end
