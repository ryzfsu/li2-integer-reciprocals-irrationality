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
def q11EdgeS003G016082P01U : Rat := ((79031539822672654007 : Rat) / 39671834876860902500)
def q11EdgeS003G016082P01LogArgument : Rat := ((6370805108139031789950514821921133156049 : Rat) / 1573854482496917099025412333114506250000)
def q11EdgeS003G016082P01AtanArgument : Rat := ((11290219974667522001 : Rat) / 1596046271875000000)
theorem q11EdgeS003G016082P01U_exact : q11EdgeS003G016082X - pinnedEdge 1 = q11EdgeS003G016082P01U := by
  have hBridge1 : q11EdgeS003G016082X = N3.frac (187816955802990984889) (79343669753721805000) := rfl
  have hBridge2 : pinnedEdge 1 = N3.frac (12) (32) := by simp only [pinnedEdge, pinnedEdge32Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (79343669753721805000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (32 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (39671834876860902500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((187816955802990984889 : Int) * 32 - (12 : Int) * 79343669753721805000) * (39671834876860902500 : Int) = (79031539822672654007 : Int) * 79343669753721805000 * 32 := rfl
  have hBridge7 : (q11EdgeS003G016082X - pinnedEdge 1) = N3.frac (79031539822672654007) (39671834876860902500) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS003G016082P01U = N3.frac (79031539822672654007) (39671834876860902500) := rfl
  have hInt9 : (39671834876860902500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (39671834876860902500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (79031539822672654007 : Int) * 39671834876860902500 = (79031539822672654007 : Int) * 39671834876860902500 := rfl
  have hBridge12 : (q11EdgeS003G016082X - pinnedEdge 1) = q11EdgeS003G016082P01U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS003G016082P01LogArgument_exact : q11EdgeS003G016082P01U ^ 2 + q11EdgeS003G016082Y ^ 2 = q11EdgeS003G016082P01LogArgument := by
  have hBridge1 : q11EdgeS003G016082P01U = N3.frac (79031539822672654007) (39671834876860902500) := rfl
  have hInt2 : (39671834876860902500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (39671834876860902500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1573854482496917099025412333114506250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (79031539822672654007 : Int) * (79031539822672654007 : Int) * (1573854482496917099025412333114506250000 : Int) = (6245984286742693555565749196921133156049 : Int) * 39671834876860902500 * 39671834876860902500 := rfl
  have hBridge6 : (q11EdgeS003G016082P01U * q11EdgeS003G016082P01U) = N3.frac (6245984286742693555565749196921133156049) (1573854482496917099025412333114506250000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G016082P01U ^ 2) = (q11EdgeS003G016082P01U * q11EdgeS003G016082P01U) := pow_two q11EdgeS003G016082P01U
  have hBridge8 : (q11EdgeS003G016082P01U ^ 2) = N3.frac (6245984286742693555565749196921133156049) (1573854482496917099025412333114506250000) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G016082Y = N3.frac (4468929561250000) (15868733950744361) := rfl
  have hInt10 : (15868733950744361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (15868733950744361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (251816717199506735844065973298321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4468929561250000 : Int) * (4468929561250000 : Int) * (251816717199506735844065973298321 : Int) = (19971331423414117501562500000000 : Int) * 15868733950744361 * 15868733950744361 := rfl
  have hBridge14 : (q11EdgeS003G016082Y * q11EdgeS003G016082Y) = N3.frac (19971331423414117501562500000000) (251816717199506735844065973298321) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge9).trans (N3.mul hInt10 hInt11 hInt12 hInt13)
  have hBridge15 : (q11EdgeS003G016082Y ^ 2) = (q11EdgeS003G016082Y * q11EdgeS003G016082Y) := pow_two q11EdgeS003G016082Y
  have hBridge16 : (q11EdgeS003G016082Y ^ 2) = N3.frac (19971331423414117501562500000000) (251816717199506735844065973298321) := hBridge15.trans hBridge14
  have hInt17 : (1573854482496917099025412333114506250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (251816717199506735844065973298321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1573854482496917099025412333114506250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : ((6245984286742693555565749196921133156049 : Int) * 251816717199506735844065973298321 + (19971331423414117501562500000000 : Int) * 1573854482496917099025412333114506250000) * (1573854482496917099025412333114506250000 : Int) = (6370805108139031789950514821921133156049 : Int) * 1573854482496917099025412333114506250000 * 251816717199506735844065973298321 := rfl
  have hBridge21 : ((q11EdgeS003G016082P01U ^ 2) + (q11EdgeS003G016082Y ^ 2)) = N3.frac (6370805108139031789950514821921133156049) (1573854482496917099025412333114506250000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS003G016082P01LogArgument = N3.frac (6370805108139031789950514821921133156049) (1573854482496917099025412333114506250000) := rfl
  have hInt23 : (1573854482496917099025412333114506250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1573854482496917099025412333114506250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (6370805108139031789950514821921133156049 : Int) * 1573854482496917099025412333114506250000 = (6370805108139031789950514821921133156049 : Int) * 1573854482496917099025412333114506250000 := rfl
  have hBridge26 : ((q11EdgeS003G016082P01U ^ 2) + (q11EdgeS003G016082Y ^ 2)) = q11EdgeS003G016082P01LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS003G016082P01AtanArgument_exact : q11EdgeS003G016082P01U / q11EdgeS003G016082Y = q11EdgeS003G016082P01AtanArgument := by
  have hBridge1 : q11EdgeS003G016082P01U = N3.frac (79031539822672654007) (39671834876860902500) := rfl
  have hBridge2 : q11EdgeS003G016082Y = N3.frac (4468929561250000) (15868733950744361) := rfl
  have hInt3 : (39671834876860902500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (15868733950744361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1596046271875000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4468929561250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (79031539822672654007 : Int) * 15868733950744361 * (1596046271875000000 : Int) = (11290219974667522001 : Int) * 39671834876860902500 * (4468929561250000 : Int) := rfl
  have hBridge8 : (q11EdgeS003G016082P01U / q11EdgeS003G016082Y) = N3.frac (11290219974667522001) (1596046271875000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS003G016082P01AtanArgument = N3.frac (11290219974667522001) (1596046271875000000) := rfl
  have hInt10 : (1596046271875000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1596046271875000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (11290219974667522001 : Int) * 1596046271875000000 = (11290219974667522001 : Int) * 1596046271875000000 := rfl
  have hBridge13 : (q11EdgeS003G016082P01U / q11EdgeS003G016082Y) = q11EdgeS003G016082P01AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS003G016082P01LogK : Int := 2
def q11EdgeS003G016082P01LogDown : Rat := ((278169550163 : Rat) / 274877906944)
def q11EdgeS003G016082P01LogUp : Rat := ((1112678200653 : Rat) / 1099511627776)
def q11EdgeS003G016082P01LogY : Rat := ((3291643219 : Rat) / 553047457107)
theorem q11EdgeS003G016082P01LogK_exact : logRed q11EdgeS003G016082P01LogArgument = q11EdgeS003G016082P01LogK := by
  have hBridge1 : q11EdgeS003G016082P01LogArgument = N3.frac (6370805108139031789950514821921133156049) (1573854482496917099025412333114506250000) := rfl
  have hInt2 : (1573854482496917099025412333114506250000 : Nat) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.natNe0 _ rfl
  have hInt3 : (-329399564248793517538813372680548633551 : Int) * 6370805108139031789950514821921133156049 + (1333376401613479918914940465908347524320 : Int) * 1573854482496917099025412333114506250000 = 1 := rfl
  have hBridge4 : q11EdgeS003G016082P01LogArgument.num = (6370805108139031789950514821921133156049 : Int) ∧ q11EdgeS003G016082P01LogArgument.den = (1573854482496917099025412333114506250000 : Nat) := N3.canonical hInt2 (-329399564248793517538813372680548633551) (1333376401613479918914940465908347524320) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 132 ≤ 6370805108139031789950514821921133156049 := Nat.le_of_ble_eq_true rfl
  have hInt6 : (6370805108139031789950514821921133156049 : Nat) < 2 ^ (132 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge7 : Nat.log2 6370805108139031789950514821921133156049 = 132 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 130 ≤ 1573854482496917099025412333114506250000 := Nat.le_of_ble_eq_true rfl
  have hInt9 : (1573854482496917099025412333114506250000 : Nat) < 2 ^ (130 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge10 : Nat.log2 1573854482496917099025412333114506250000 = 130 := N3.log2 hInt8 hInt9
  have hBridge11 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt12 : 0 ≤ (2 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hInt13 : ((2 : Int) ^ 2) = 4 := rfl
  have hBridge14 : pow2z (2 : Int) = (4 : Rat) := by rw [root129_pow2z_nonneg _ hInt12]; exact_mod_cast hInt13
  have hBridge15 : pow2z (2 : Int) = (4 : Rat) := hBridge14
  have hBridge16 : pow2z (2 : Int) = N3.frac (4) (1) := hBridge15.trans hBridge11
  have hInt17 : (1573854482496917099025412333114506250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (6295417929987668396101649332458025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (6370805108139031789950514821921133156049 : Int) * 1 * (6295417929987668396101649332458025000000 : Int) = (6370805108139031789950514821921133156049 : Int) * 1573854482496917099025412333114506250000 * (4 : Int) := rfl
  have hBridge22 : (q11EdgeS003G016082P01LogArgument / pow2z (2 : Int)) = N3.frac (6370805108139031789950514821921133156049) (6295417929987668396101649332458025000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt39 : 0 < (6295417929987668396101649332458025000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 6295417929987668396101649332458024999999 rfl
  have hInt40 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt41 : (6370805108139031789950514821921133156049 : Int) * 3 ≤ (4 : Int) * 6295417929987668396101649332458025000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 6069256395533578214555052864068700531853 rfl
  have hBridge42 : (q11EdgeS003G016082P01LogArgument / pow2z (2 : Int)) ≤ ((4 : Rat) / (3 : Rat)) := by simpa only [hBridge22, hBridge30] using N3.le hInt39 hInt40 hInt41
  have hInt43 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt44 : 0 < (6295417929987668396101649332458025000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 6295417929987668396101649332458024999999 rfl
  have hInt45 : (2 : Int) * 6295417929987668396101649332458025000000 ≤ (6370805108139031789950514821921133156049 : Int) * 3 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 6521579464441758577648245800847349468147 rfl
  have hBridge46 : ((2 : Rat) / (3 : Rat)) ≤ (q11EdgeS003G016082P01LogArgument / pow2z (2 : Int)) := by simpa only [hBridge38, hBridge22] using N3.le hInt43 hInt44 hInt45
  have hInt47 : (132 : Int) - 130 = 2 := rfl
  have he : (Nat.log2 q11EdgeS003G016082P01LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS003G016082P01LogArgument.den : Int) = 2 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 6370805108139031789950514821921133156049 : Int) - (Nat.log2 1573854482496917099025412333114506250000 : Int)) = 2
    rw [hBridge7, hBridge10]
    exact hInt47
  exact root129_logRed_middle q11EdgeS003G016082P01LogArgument (2) he hBridge42 hBridge46
theorem q11EdgeS003G016082P01LogDown_exact : rdn (q11EdgeS003G016082P01LogArgument / pow2z q11EdgeS003G016082P01LogK) = q11EdgeS003G016082P01LogDown := by
  have hBridge1 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt2 : 0 ≤ (2 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hInt3 : ((2 : Int) ^ 2) = 4 := rfl
  have hBridge4 : pow2z (2 : Int) = (4 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (2 : Int) = (4 : Rat) := hBridge4
  have hBridge6 : pow2z (2 : Int) = N3.frac (4) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS003G016082P01LogK = pow2z (2 : Int) := by simp only [q11EdgeS003G016082P01LogK]
  have hBridge8 : pow2z q11EdgeS003G016082P01LogK = N3.frac (4) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G016082P01LogArgument = N3.frac (6370805108139031789950514821921133156049) (1573854482496917099025412333114506250000) := rfl
  have hInt10 : (1573854482496917099025412333114506250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (6295417929987668396101649332458025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (6370805108139031789950514821921133156049 : Int) * 1 * (6295417929987668396101649332458025000000 : Int) = (6370805108139031789950514821921133156049 : Int) * 1573854482496917099025412333114506250000 * (4 : Int) := rfl
  have hBridge15 : (q11EdgeS003G016082P01LogArgument / pow2z q11EdgeS003G016082P01LogK) = N3.frac (6370805108139031789950514821921133156049) (6295417929987668396101649332458025000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (6295417929987668396101649332458025000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : (1112678200652 : Int) * 6295417929987668396101649332458025000000 ≤ (6370805108139031789950514821921133156049 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2585165965871479810847686584247910817024 rfl
  have hInt18 : (6370805108139031789950514821921133156049 : Int) * 1099511627776 < ((1112678200652 : Int)+1) * 6295417929987668396101649332458025000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 3710251964116188585253962748210114182975 rfl
  have hBridge19 : (rdn (q11EdgeS003G016082P01LogArgument / pow2z q11EdgeS003G016082P01LogK)) = N3.frac (1112678200652) 1099511627776 := root129_rdn_cert (1112678200652 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS003G016082P01LogDown = N3.frac (278169550163) (274877906944) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1112678200652 : Int) * 274877906944 = (278169550163 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn (q11EdgeS003G016082P01LogArgument / pow2z q11EdgeS003G016082P01LogK)) = q11EdgeS003G016082P01LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS003G016082P01LogUp_exact : rup (q11EdgeS003G016082P01LogArgument / pow2z q11EdgeS003G016082P01LogK) = q11EdgeS003G016082P01LogUp := by
  have hBridge1 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt2 : 0 ≤ (2 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hInt3 : ((2 : Int) ^ 2) = 4 := rfl
  have hBridge4 : pow2z (2 : Int) = (4 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (2 : Int) = (4 : Rat) := hBridge4
  have hBridge6 : pow2z (2 : Int) = N3.frac (4) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS003G016082P01LogK = pow2z (2 : Int) := by simp only [q11EdgeS003G016082P01LogK]
  have hBridge8 : pow2z q11EdgeS003G016082P01LogK = N3.frac (4) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G016082P01LogArgument = N3.frac (6370805108139031789950514821921133156049) (1573854482496917099025412333114506250000) := rfl
  have hInt10 : (1573854482496917099025412333114506250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (6295417929987668396101649332458025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (6370805108139031789950514821921133156049 : Int) * 1 * (6295417929987668396101649332458025000000 : Int) = (6370805108139031789950514821921133156049 : Int) * 1573854482496917099025412333114506250000 * (4 : Int) := rfl
  have hBridge15 : (q11EdgeS003G016082P01LogArgument / pow2z q11EdgeS003G016082P01LogK) = N3.frac (6370805108139031789950514821921133156049) (6295417929987668396101649332458025000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (6295417929987668396101649332458025000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : ((1112678200653 : Int)-1) * 6295417929987668396101649332458025000000 < (6370805108139031789950514821921133156049 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2585165965871479810847686584247910817023 rfl
  have hInt18 : (6370805108139031789950514821921133156049 : Int) * 1099511627776 ≤ (1112678200653 : Int) * 6295417929987668396101649332458025000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3710251964116188585253962748210114182976 rfl
  have hBridge19 : (rup (q11EdgeS003G016082P01LogArgument / pow2z q11EdgeS003G016082P01LogK)) = N3.frac (1112678200653) 1099511627776 := root129_rup_cert (1112678200653 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS003G016082P01LogUp = N3.frac (1112678200653) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1112678200653 : Int) * 1099511627776 = (1112678200653 : Int) * 1099511627776 := rfl
  have hBridge24 : (rup (q11EdgeS003G016082P01LogArgument / pow2z q11EdgeS003G016082P01LogK)) = q11EdgeS003G016082P01LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS003G016082P01LogY_exact : logCoordinate q11EdgeS003G016082P01LogDown = q11EdgeS003G016082P01LogY := by
  have hBridge1 : q11EdgeS003G016082P01LogDown = N3.frac (278169550163) (274877906944) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((278169550163 : Int) * 1 - (1 : Int) * 274877906944) * (274877906944 : Int) = (3291643219 : Int) * 274877906944 * 1 := rfl
  have hBridge7 : (q11EdgeS003G016082P01LogDown - (1 : Rat)) = N3.frac (3291643219) (274877906944) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : ((278169550163 : Int) * 1 + (1 : Int) * 274877906944) * (274877906944 : Int) = (553047457107 : Int) * 274877906944 * 1 := rfl
  have hBridge13 : (q11EdgeS003G016082P01LogDown + (1 : Rat)) = N3.frac (553047457107) (274877906944) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (553047457107 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (553047457107 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (3291643219 : Int) * 274877906944 * (553047457107 : Int) = (3291643219 : Int) * 274877906944 * (553047457107 : Int) := rfl
  have hBridge19 : ((q11EdgeS003G016082P01LogDown - (1 : Rat)) / (q11EdgeS003G016082P01LogDown + (1 : Rat))) = N3.frac (3291643219) (553047457107) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS003G016082P01LogDown = ((q11EdgeS003G016082P01LogDown - (1 : Rat)) / (q11EdgeS003G016082P01LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS003G016082P01LogDown = N3.frac (3291643219) (553047457107) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS003G016082P01LogY = N3.frac (3291643219) (553047457107) := rfl
  have hInt23 : (553047457107 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (553047457107 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (3291643219 : Int) * 553047457107 = (3291643219 : Int) * 553047457107 := rfl
  have hBridge26 : logCoordinate q11EdgeS003G016082P01LogDown = q11EdgeS003G016082P01LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS003G016082P01LogH0 : Rat := ((114511036650969975582337581605741388719065635756636402479207678467564876074281743856062445924325074697084532816052061452 : Rat) / 114509684482183436933165275264822483919507317761325918914637405513662304883952262640963771401758503488562880689575673985)
def q11EdgeS003G016082P01LogH1 : Rat := ((124797358946195340457302093420832890287970256265521393578433232700973370907735138938914102827347 : Rat) / 374384119270370860344374659563321703417798925839406183985128334443057600983306730677621967330265)
def q11EdgeS003G016082P01LogH2 : Rat := ((244812508313263583487888376410380227511088360378000925596193638649765472 : Rat) / 1224031568995016394656979938136358241545622493477851776114400370070127985)
def q11EdgeS003G016082P01LogH3 : Rat := ((114343568249267087153163039257143918834981276975 : Rat) / 800382924797299150690456560629530483760619515253)
def q11EdgeS003G016082P01LogH4 : Rat := ((41537949409548638901748 : Rat) / 373830709770856561433771)
def q11EdgeS003G016082P01LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS003G016082P01LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS003G016082P01LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS003G016082P01LogP1 : Rat := ((10834915081188681961 : Rat) / 305861489812519004809449)
def q11EdgeS003G016082P01LogP2 : Rat := ((117395384816569942610538708564406805521 : Rat) / 93551250950333666963819597995659407192799683601)
def q11EdgeS003G016082P01LogP3 : Rat := ((1271969025411002481301770405024169059756856733068447906681 : Rat) / 28613724989493889745228102449940842010157408938443288272804164495145849)
def q11EdgeS003G016082P01LogP4 : Rat := ((13781676376230540618030779452543731387844881680870167540952255854419916081441 : Rat) / 8751836554372305826232134898882845014961533331310793911340662363603943919090287210645708327201)
def q11EdgeS003G016082P01LogP5 : Rat := ((149323293212882068199619305004451198451638026289236631331819841456050308699545195395422723585801 : Rat) / 2676849767115976447788279162034811312404067168446579922679835453566131802482000944853698552248900081550820587548522249)
def q11EdgeS003G016082P01LogP6 : Rat := ((1617905201605015475996910305341106972153873666046979671257194636159910297808044402991042973425226182275010884435761 : Rat) / 818745257774387100810932324234290265142206434109486235377834453516860018526110493031411083374832133755755107855957316117619034199883781930801)
theorem q11EdgeS003G016082P01LogH6_exact : hsum (q11EdgeS003G016082P01LogY ^ 2) 6 0 = q11EdgeS003G016082P01LogH6 := by
  have hBridge1 : q11EdgeS003G016082P01LogY = N3.frac (3291643219) (553047457107) := rfl
  have hInt2 : (553047457107 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (553047457107 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (305861489812519004809449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (3291643219 : Int) * (3291643219 : Int) * (305861489812519004809449 : Int) = (10834915081188681961 : Int) * 553047457107 * 553047457107 := rfl
  have hBridge6 : (q11EdgeS003G016082P01LogY * q11EdgeS003G016082P01LogY) = N3.frac (10834915081188681961) (305861489812519004809449) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G016082P01LogY ^ 2) = (q11EdgeS003G016082P01LogY * q11EdgeS003G016082P01LogY) := pow_two q11EdgeS003G016082P01LogY
  have hBridge8 : (q11EdgeS003G016082P01LogY ^ 2) = N3.frac (10834915081188681961) (305861489812519004809449) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G016082P01LogH6 = N3.frac (0) (1) := rfl
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge14 : (0 : Rat) = q11EdgeS003G016082P01LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS003G016082P01LogH5_exact : hsum (q11EdgeS003G016082P01LogY ^ 2) 5 1 = q11EdgeS003G016082P01LogH5 := by
  have hBridge1 : q11EdgeS003G016082P01LogY = N3.frac (3291643219) (553047457107) := rfl
  have hInt2 : (553047457107 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (553047457107 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (305861489812519004809449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (3291643219 : Int) * (3291643219 : Int) * (305861489812519004809449 : Int) = (10834915081188681961 : Int) * 553047457107 * 553047457107 := rfl
  have hBridge6 : (q11EdgeS003G016082P01LogY * q11EdgeS003G016082P01LogY) = N3.frac (10834915081188681961) (305861489812519004809449) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G016082P01LogY ^ 2) = (q11EdgeS003G016082P01LogY * q11EdgeS003G016082P01LogY) := pow_two q11EdgeS003G016082P01LogY
  have hBridge8 : (q11EdgeS003G016082P01LogY ^ 2) = N3.frac (10834915081188681961) (305861489812519004809449) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G016082P01LogH5 = N3.frac (1) (11) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G016082P01LogH6 = N3.frac (0) (1) := rfl
  have hInt19 : (305861489812519004809449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (10834915081188681961 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 305861489812519004809449 * 1 := rfl
  have hBridge23 : ((q11EdgeS003G016082P01LogY ^ 2) * q11EdgeS003G016082P01LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS003G016082P01LogY ^ 2) * q11EdgeS003G016082P01LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS003G016082P01LogY ^ 2) * q11EdgeS003G016082P01LogH6)) = q11EdgeS003G016082P01LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G016082P01LogY ^ 2) 5 0 q11EdgeS003G016082P01LogH6 q11EdgeS003G016082P01LogH5 q11EdgeS003G016082P01LogH6_exact hBridge32
theorem q11EdgeS003G016082P01LogH4_exact : hsum (q11EdgeS003G016082P01LogY ^ 2) 4 2 = q11EdgeS003G016082P01LogH4 := by
  have hBridge1 : q11EdgeS003G016082P01LogY = N3.frac (3291643219) (553047457107) := rfl
  have hInt2 : (553047457107 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (553047457107 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (305861489812519004809449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (3291643219 : Int) * (3291643219 : Int) * (305861489812519004809449 : Int) = (10834915081188681961 : Int) * 553047457107 * 553047457107 := rfl
  have hBridge6 : (q11EdgeS003G016082P01LogY * q11EdgeS003G016082P01LogY) = N3.frac (10834915081188681961) (305861489812519004809449) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G016082P01LogY ^ 2) = (q11EdgeS003G016082P01LogY * q11EdgeS003G016082P01LogY) := pow_two q11EdgeS003G016082P01LogY
  have hBridge8 : (q11EdgeS003G016082P01LogY ^ 2) = N3.frac (10834915081188681961) (305861489812519004809449) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G016082P01LogH4 = N3.frac (41537949409548638901748) (373830709770856561433771) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G016082P01LogH5 = N3.frac (1) (11) := rfl
  have hInt19 : (305861489812519004809449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (3364476387937709052903939 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (10834915081188681961 : Int) * (1 : Int) * (3364476387937709052903939 : Int) = (10834915081188681961 : Int) * 305861489812519004809449 * 11 := rfl
  have hBridge23 : ((q11EdgeS003G016082P01LogY ^ 2) * q11EdgeS003G016082P01LogH5) = N3.frac (10834915081188681961) (3364476387937709052903939) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (3364476387937709052903939 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (373830709770856561433771 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 3364476387937709052903939 + (10834915081188681961 : Int) * 9) * (373830709770856561433771 : Int) = (41537949409548638901748 : Int) * 9 * 3364476387937709052903939 := rfl
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS003G016082P01LogY ^ 2) * q11EdgeS003G016082P01LogH5)) = N3.frac (41537949409548638901748) (373830709770856561433771) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (373830709770856561433771 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (373830709770856561433771 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (41537949409548638901748 : Int) * 373830709770856561433771 = (41537949409548638901748 : Int) * 373830709770856561433771 := rfl
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS003G016082P01LogY ^ 2) * q11EdgeS003G016082P01LogH5)) = q11EdgeS003G016082P01LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G016082P01LogY ^ 2) 4 1 q11EdgeS003G016082P01LogH5 q11EdgeS003G016082P01LogH4 q11EdgeS003G016082P01LogH5_exact hBridge32
theorem q11EdgeS003G016082P01LogH3_exact : hsum (q11EdgeS003G016082P01LogY ^ 2) 3 3 = q11EdgeS003G016082P01LogH3 := by
  have hBridge1 : q11EdgeS003G016082P01LogY = N3.frac (3291643219) (553047457107) := rfl
  have hInt2 : (553047457107 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (553047457107 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (305861489812519004809449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (3291643219 : Int) * (3291643219 : Int) * (305861489812519004809449 : Int) = (10834915081188681961 : Int) * 553047457107 * 553047457107 := rfl
  have hBridge6 : (q11EdgeS003G016082P01LogY * q11EdgeS003G016082P01LogY) = N3.frac (10834915081188681961) (305861489812519004809449) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G016082P01LogY ^ 2) = (q11EdgeS003G016082P01LogY * q11EdgeS003G016082P01LogY) := pow_two q11EdgeS003G016082P01LogY
  have hBridge8 : (q11EdgeS003G016082P01LogY ^ 2) = N3.frac (10834915081188681961) (305861489812519004809449) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G016082P01LogH3 = N3.frac (114343568249267087153163039257143918834981276975) (800382924797299150690456560629530483760619515253) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G016082P01LogH4 = N3.frac (41537949409548638901748) (373830709770856561433771) := rfl
  have hInt19 : (305861489812519004809449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (373830709770856561433771 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (114340417828185592955779508661361497680088502179 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (10834915081188681961 : Int) * (41537949409548638901748 : Int) * (114340417828185592955779508661361497680088502179 : Int) = (450060154499171054790085111774450698967828 : Int) * 305861489812519004809449 * 373830709770856561433771 := rfl
  have hBridge23 : ((q11EdgeS003G016082P01LogY ^ 2) * q11EdgeS003G016082P01LogH4) = N3.frac (450060154499171054790085111774450698967828) (114340417828185592955779508661361497680088502179) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (114340417828185592955779508661361497680088502179 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (800382924797299150690456560629530483760619515253 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 114340417828185592955779508661361497680088502179 + (450060154499171054790085111774450698967828 : Int) * 7) * (800382924797299150690456560629530483760619515253 : Int) = (114343568249267087153163039257143918834981276975 : Int) * 7 * 114340417828185592955779508661361497680088502179 := rfl
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS003G016082P01LogY ^ 2) * q11EdgeS003G016082P01LogH4)) = N3.frac (114343568249267087153163039257143918834981276975) (800382924797299150690456560629530483760619515253) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (800382924797299150690456560629530483760619515253 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (800382924797299150690456560629530483760619515253 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (114343568249267087153163039257143918834981276975 : Int) * 800382924797299150690456560629530483760619515253 = (114343568249267087153163039257143918834981276975 : Int) * 800382924797299150690456560629530483760619515253 := rfl
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS003G016082P01LogY ^ 2) * q11EdgeS003G016082P01LogH4)) = q11EdgeS003G016082P01LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G016082P01LogY ^ 2) 3 2 q11EdgeS003G016082P01LogH4 q11EdgeS003G016082P01LogH3 q11EdgeS003G016082P01LogH4_exact hBridge32
theorem q11EdgeS003G016082P01LogH2_exact : hsum (q11EdgeS003G016082P01LogY ^ 2) 2 4 = q11EdgeS003G016082P01LogH2 := by
  have hBridge1 : q11EdgeS003G016082P01LogY = N3.frac (3291643219) (553047457107) := rfl
  have hInt2 : (553047457107 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (553047457107 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (305861489812519004809449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (3291643219 : Int) * (3291643219 : Int) * (305861489812519004809449 : Int) = (10834915081188681961 : Int) * 553047457107 * 553047457107 := rfl
  have hBridge6 : (q11EdgeS003G016082P01LogY * q11EdgeS003G016082P01LogY) = N3.frac (10834915081188681961) (305861489812519004809449) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G016082P01LogY ^ 2) = (q11EdgeS003G016082P01LogY * q11EdgeS003G016082P01LogY) := pow_two q11EdgeS003G016082P01LogY
  have hBridge8 : (q11EdgeS003G016082P01LogY ^ 2) = N3.frac (10834915081188681961) (305861489812519004809449) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G016082P01LogH2 = N3.frac (244812508313263583487888376410380227511088360378000925596193638649765472) (1224031568995016394656979938136358241545622493477851776114400370070127985) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G016082P01LogH3 = N3.frac (114343568249267087153163039257143918834981276975) (800382924797299150690456560629530483760619515253) := rfl
  have hInt19 : (305861489812519004809449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (800382924797299150690456560629530483760619515253 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (244806313799003278931395987627271648309124498695570355222880074014025597 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (10834915081188681961 : Int) * (114343568249267087153163039257143918834981276975 : Int) * (244806313799003278931395987627271648309124498695570355222880074014025597 : Int) = (1238902852060911298477756621715840392772336486114074662712927147975 : Int) * 305861489812519004809449 * 800382924797299150690456560629530483760619515253 := rfl
  have hBridge23 : ((q11EdgeS003G016082P01LogY ^ 2) * q11EdgeS003G016082P01LogH3) = N3.frac (1238902852060911298477756621715840392772336486114074662712927147975) (244806313799003278931395987627271648309124498695570355222880074014025597) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (244806313799003278931395987627271648309124498695570355222880074014025597 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1224031568995016394656979938136358241545622493477851776114400370070127985 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 244806313799003278931395987627271648309124498695570355222880074014025597 + (1238902852060911298477756621715840392772336486114074662712927147975 : Int) * 5) * (1224031568995016394656979938136358241545622493477851776114400370070127985 : Int) = (244812508313263583487888376410380227511088360378000925596193638649765472 : Int) * 5 * 244806313799003278931395987627271648309124498695570355222880074014025597 := rfl
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS003G016082P01LogY ^ 2) * q11EdgeS003G016082P01LogH3)) = N3.frac (244812508313263583487888376410380227511088360378000925596193638649765472) (1224031568995016394656979938136358241545622493477851776114400370070127985) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (1224031568995016394656979938136358241545622493477851776114400370070127985 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (1224031568995016394656979938136358241545622493477851776114400370070127985 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (244812508313263583487888376410380227511088360378000925596193638649765472 : Int) * 1224031568995016394656979938136358241545622493477851776114400370070127985 = (244812508313263583487888376410380227511088360378000925596193638649765472 : Int) * 1224031568995016394656979938136358241545622493477851776114400370070127985 := rfl
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS003G016082P01LogY ^ 2) * q11EdgeS003G016082P01LogH3)) = q11EdgeS003G016082P01LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G016082P01LogY ^ 2) 2 3 q11EdgeS003G016082P01LogH3 q11EdgeS003G016082P01LogH2 q11EdgeS003G016082P01LogH3_exact hBridge32
theorem q11EdgeS003G016082P01LogH1_exact : hsum (q11EdgeS003G016082P01LogY ^ 2) 1 5 = q11EdgeS003G016082P01LogH1 := by
  have hBridge1 : q11EdgeS003G016082P01LogY = N3.frac (3291643219) (553047457107) := rfl
  have hInt2 : (553047457107 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (553047457107 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (305861489812519004809449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (3291643219 : Int) * (3291643219 : Int) * (305861489812519004809449 : Int) = (10834915081188681961 : Int) * 553047457107 * 553047457107 := rfl
  have hBridge6 : (q11EdgeS003G016082P01LogY * q11EdgeS003G016082P01LogY) = N3.frac (10834915081188681961) (305861489812519004809449) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G016082P01LogY ^ 2) = (q11EdgeS003G016082P01LogY * q11EdgeS003G016082P01LogY) := pow_two q11EdgeS003G016082P01LogY
  have hBridge8 : (q11EdgeS003G016082P01LogY ^ 2) = N3.frac (10834915081188681961) (305861489812519004809449) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G016082P01LogH1 = N3.frac (124797358946195340457302093420832890287970256265521393578433232700973370907735138938914102827347) (374384119270370860344374659563321703417798925839406183985128334443057600983306730677621967330265) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G016082P01LogH2 = N3.frac (244812508313263583487888376410380227511088360378000925596193638649765472) (1224031568995016394656979938136358241545622493477851776114400370070127985) := rfl
  have hInt19 : (305861489812519004809449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1224031568995016394656979938136358241545622493477851776114400370070127985 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (374384119270370860344374659563321703417798925839406183985128334443057600983306730677621967330265 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (10834915081188681961 : Int) * (244812508313263583487888376410380227511088360378000925596193638649765472 : Int) * (374384119270370860344374659563321703417798925839406183985128334443057600983306730677621967330265 : Int) = (2652522738387009177206899725655815370614319052665583390454553287503913299562046373447050592 : Int) * 305861489812519004809449 * 1224031568995016394656979938136358241545622493477851776114400370070127985 := rfl
  have hBridge23 : ((q11EdgeS003G016082P01LogY ^ 2) * q11EdgeS003G016082P01LogH2) = N3.frac (2652522738387009177206899725655815370614319052665583390454553287503913299562046373447050592) (374384119270370860344374659563321703417798925839406183985128334443057600983306730677621967330265) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (374384119270370860344374659563321703417798925839406183985128334443057600983306730677621967330265 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (374384119270370860344374659563321703417798925839406183985128334443057600983306730677621967330265 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 374384119270370860344374659563321703417798925839406183985128334443057600983306730677621967330265 + (2652522738387009177206899725655815370614319052665583390454553287503913299562046373447050592 : Int) * 3) * (374384119270370860344374659563321703417798925839406183985128334443057600983306730677621967330265 : Int) = (124797358946195340457302093420832890287970256265521393578433232700973370907735138938914102827347 : Int) * 3 * 374384119270370860344374659563321703417798925839406183985128334443057600983306730677621967330265 := rfl
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS003G016082P01LogY ^ 2) * q11EdgeS003G016082P01LogH2)) = N3.frac (124797358946195340457302093420832890287970256265521393578433232700973370907735138938914102827347) (374384119270370860344374659563321703417798925839406183985128334443057600983306730677621967330265) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (374384119270370860344374659563321703417798925839406183985128334443057600983306730677621967330265 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (374384119270370860344374659563321703417798925839406183985128334443057600983306730677621967330265 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (124797358946195340457302093420832890287970256265521393578433232700973370907735138938914102827347 : Int) * 374384119270370860344374659563321703417798925839406183985128334443057600983306730677621967330265 = (124797358946195340457302093420832890287970256265521393578433232700973370907735138938914102827347 : Int) * 374384119270370860344374659563321703417798925839406183985128334443057600983306730677621967330265 := rfl
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS003G016082P01LogY ^ 2) * q11EdgeS003G016082P01LogH2)) = q11EdgeS003G016082P01LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G016082P01LogY ^ 2) 1 4 q11EdgeS003G016082P01LogH2 q11EdgeS003G016082P01LogH1 q11EdgeS003G016082P01LogH2_exact hBridge32
theorem q11EdgeS003G016082P01LogH0_exact : hsum (q11EdgeS003G016082P01LogY ^ 2) 0 6 = q11EdgeS003G016082P01LogH0 := by
  have hBridge1 : q11EdgeS003G016082P01LogY = N3.frac (3291643219) (553047457107) := rfl
  have hInt2 : (553047457107 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (553047457107 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (305861489812519004809449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (3291643219 : Int) * (3291643219 : Int) * (305861489812519004809449 : Int) = (10834915081188681961 : Int) * 553047457107 * 553047457107 := rfl
  have hBridge6 : (q11EdgeS003G016082P01LogY * q11EdgeS003G016082P01LogY) = N3.frac (10834915081188681961) (305861489812519004809449) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G016082P01LogY ^ 2) = (q11EdgeS003G016082P01LogY * q11EdgeS003G016082P01LogY) := pow_two q11EdgeS003G016082P01LogY
  have hBridge8 : (q11EdgeS003G016082P01LogY ^ 2) = N3.frac (10834915081188681961) (305861489812519004809449) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G016082P01LogH0 = N3.frac (114511036650969975582337581605741388719065635756636402479207678467564876074281743856062445924325074697084532816052061452) (114509684482183436933165275264822483919507317761325918914637405513662304883952262640963771401758503488562880689575673985) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G016082P01LogH1 = N3.frac (124797358946195340457302093420832890287970256265521393578433232700973370907735138938914102827347) (374384119270370860344374659563321703417798925839406183985128334443057600983306730677621967330265) := rfl
  have hInt19 : (305861489812519004809449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (374384119270370860344374659563321703417798925839406183985128334443057600983306730677621967330265 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (114509684482183436933165275264822483919507317761325918914637405513662304883952262640963771401758503488562880689575673985 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (10834915081188681961 : Int) * (124797358946195340457302093420832890287970256265521393578433232700973370907735138938914102827347 : Int) * (114509684482183436933165275264822483919507317761325918914637405513662304883952262640963771401758503488562880689575673985 : Int) = (1352168786538649172306340918904799558317995310483564570272953902571190329481215098674522566571208521652126476387467 : Int) * 305861489812519004809449 * 374384119270370860344374659563321703417798925839406183985128334443057600983306730677621967330265 := rfl
  have hBridge23 : ((q11EdgeS003G016082P01LogY ^ 2) * q11EdgeS003G016082P01LogH1) = N3.frac (1352168786538649172306340918904799558317995310483564570272953902571190329481215098674522566571208521652126476387467) (114509684482183436933165275264822483919507317761325918914637405513662304883952262640963771401758503488562880689575673985) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (114509684482183436933165275264822483919507317761325918914637405513662304883952262640963771401758503488562880689575673985 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (114509684482183436933165275264822483919507317761325918914637405513662304883952262640963771401758503488562880689575673985 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 114509684482183436933165275264822483919507317761325918914637405513662304883952262640963771401758503488562880689575673985 + (1352168786538649172306340918904799558317995310483564570272953902571190329481215098674522566571208521652126476387467 : Int) * 1) * (114509684482183436933165275264822483919507317761325918914637405513662304883952262640963771401758503488562880689575673985 : Int) = (114511036650969975582337581605741388719065635756636402479207678467564876074281743856062445924325074697084532816052061452 : Int) * 1 * 114509684482183436933165275264822483919507317761325918914637405513662304883952262640963771401758503488562880689575673985 := rfl
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS003G016082P01LogY ^ 2) * q11EdgeS003G016082P01LogH1)) = N3.frac (114511036650969975582337581605741388719065635756636402479207678467564876074281743856062445924325074697084532816052061452) (114509684482183436933165275264822483919507317761325918914637405513662304883952262640963771401758503488562880689575673985) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (114509684482183436933165275264822483919507317761325918914637405513662304883952262640963771401758503488562880689575673985 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (114509684482183436933165275264822483919507317761325918914637405513662304883952262640963771401758503488562880689575673985 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (114511036650969975582337581605741388719065635756636402479207678467564876074281743856062445924325074697084532816052061452 : Int) * 114509684482183436933165275264822483919507317761325918914637405513662304883952262640963771401758503488562880689575673985 = (114511036650969975582337581605741388719065635756636402479207678467564876074281743856062445924325074697084532816052061452 : Int) * 114509684482183436933165275264822483919507317761325918914637405513662304883952262640963771401758503488562880689575673985 := rfl
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS003G016082P01LogY ^ 2) * q11EdgeS003G016082P01LogH1)) = q11EdgeS003G016082P01LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G016082P01LogY ^ 2) 0 5 q11EdgeS003G016082P01LogH1 q11EdgeS003G016082P01LogH0 q11EdgeS003G016082P01LogH1_exact hBridge32
theorem q11EdgeS003G016082P01LogP0_exact : (q11EdgeS003G016082P01LogY ^ 2) ^ (0 : Nat) = q11EdgeS003G016082P01LogP0 := by
  have hBridge1 : q11EdgeS003G016082P01LogP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS003G016082P01LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS003G016082P01LogP1_exact : (q11EdgeS003G016082P01LogY ^ 2) ^ (1 : Nat) = q11EdgeS003G016082P01LogP1 := by
  have hBridge1 : q11EdgeS003G016082P01LogP1 = N3.frac (10834915081188681961) (305861489812519004809449) := rfl
  have hBridge2 : q11EdgeS003G016082P01LogP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS003G016082P01LogY = N3.frac (3291643219) (553047457107) := rfl
  have hInt4 : (553047457107 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (553047457107 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (305861489812519004809449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (3291643219 : Int) * (3291643219 : Int) * (305861489812519004809449 : Int) = (10834915081188681961 : Int) * 553047457107 * 553047457107 := rfl
  have hBridge8 : (q11EdgeS003G016082P01LogY * q11EdgeS003G016082P01LogY) = N3.frac (10834915081188681961) (305861489812519004809449) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G016082P01LogY ^ 2) = (q11EdgeS003G016082P01LogY * q11EdgeS003G016082P01LogY) := pow_two q11EdgeS003G016082P01LogY
  have hBridge10 : (q11EdgeS003G016082P01LogY ^ 2) = N3.frac (10834915081188681961) (305861489812519004809449) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (305861489812519004809449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (305861489812519004809449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) * (10834915081188681961 : Int) * (305861489812519004809449 : Int) = (10834915081188681961 : Int) * 1 * 305861489812519004809449 := rfl
  have hBridge15 : (q11EdgeS003G016082P01LogP0 * (q11EdgeS003G016082P01LogY ^ 2)) = N3.frac (10834915081188681961) (305861489812519004809449) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (305861489812519004809449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (305861489812519004809449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (10834915081188681961 : Int) * 305861489812519004809449 = (10834915081188681961 : Int) * 305861489812519004809449 := rfl
  have hBridge19 : (q11EdgeS003G016082P01LogP0 * (q11EdgeS003G016082P01LogY ^ 2)) = q11EdgeS003G016082P01LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G016082P01LogY ^ 2) 0 q11EdgeS003G016082P01LogP0 q11EdgeS003G016082P01LogP1 q11EdgeS003G016082P01LogP0_exact hBridge19
theorem q11EdgeS003G016082P01LogP2_exact : (q11EdgeS003G016082P01LogY ^ 2) ^ (2 : Nat) = q11EdgeS003G016082P01LogP2 := by
  have hBridge1 : q11EdgeS003G016082P01LogP2 = N3.frac (117395384816569942610538708564406805521) (93551250950333666963819597995659407192799683601) := rfl
  have hBridge2 : q11EdgeS003G016082P01LogP1 = N3.frac (10834915081188681961) (305861489812519004809449) := rfl
  have hBridge3 : q11EdgeS003G016082P01LogY = N3.frac (3291643219) (553047457107) := rfl
  have hInt4 : (553047457107 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (553047457107 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (305861489812519004809449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (3291643219 : Int) * (3291643219 : Int) * (305861489812519004809449 : Int) = (10834915081188681961 : Int) * 553047457107 * 553047457107 := rfl
  have hBridge8 : (q11EdgeS003G016082P01LogY * q11EdgeS003G016082P01LogY) = N3.frac (10834915081188681961) (305861489812519004809449) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G016082P01LogY ^ 2) = (q11EdgeS003G016082P01LogY * q11EdgeS003G016082P01LogY) := pow_two q11EdgeS003G016082P01LogY
  have hBridge10 : (q11EdgeS003G016082P01LogY ^ 2) = N3.frac (10834915081188681961) (305861489812519004809449) := hBridge9.trans hBridge8
  have hInt11 : (305861489812519004809449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (305861489812519004809449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (93551250950333666963819597995659407192799683601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (10834915081188681961 : Int) * (10834915081188681961 : Int) * (93551250950333666963819597995659407192799683601 : Int) = (117395384816569942610538708564406805521 : Int) * 305861489812519004809449 * 305861489812519004809449 := rfl
  have hBridge15 : (q11EdgeS003G016082P01LogP1 * (q11EdgeS003G016082P01LogY ^ 2)) = N3.frac (117395384816569942610538708564406805521) (93551250950333666963819597995659407192799683601) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (93551250950333666963819597995659407192799683601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (93551250950333666963819597995659407192799683601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (117395384816569942610538708564406805521 : Int) * 93551250950333666963819597995659407192799683601 = (117395384816569942610538708564406805521 : Int) * 93551250950333666963819597995659407192799683601 := rfl
  have hBridge19 : (q11EdgeS003G016082P01LogP1 * (q11EdgeS003G016082P01LogY ^ 2)) = q11EdgeS003G016082P01LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G016082P01LogY ^ 2) 1 q11EdgeS003G016082P01LogP1 q11EdgeS003G016082P01LogP2 q11EdgeS003G016082P01LogP1_exact hBridge19
theorem q11EdgeS003G016082P01LogP3_exact : (q11EdgeS003G016082P01LogY ^ 2) ^ (3 : Nat) = q11EdgeS003G016082P01LogP3 := by
  have hBridge1 : q11EdgeS003G016082P01LogP3 = N3.frac (1271969025411002481301770405024169059756856733068447906681) (28613724989493889745228102449940842010157408938443288272804164495145849) := rfl
  have hBridge2 : q11EdgeS003G016082P01LogP2 = N3.frac (117395384816569942610538708564406805521) (93551250950333666963819597995659407192799683601) := rfl
  have hBridge3 : q11EdgeS003G016082P01LogY = N3.frac (3291643219) (553047457107) := rfl
  have hInt4 : (553047457107 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (553047457107 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (305861489812519004809449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (3291643219 : Int) * (3291643219 : Int) * (305861489812519004809449 : Int) = (10834915081188681961 : Int) * 553047457107 * 553047457107 := rfl
  have hBridge8 : (q11EdgeS003G016082P01LogY * q11EdgeS003G016082P01LogY) = N3.frac (10834915081188681961) (305861489812519004809449) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G016082P01LogY ^ 2) = (q11EdgeS003G016082P01LogY * q11EdgeS003G016082P01LogY) := pow_two q11EdgeS003G016082P01LogY
  have hBridge10 : (q11EdgeS003G016082P01LogY ^ 2) = N3.frac (10834915081188681961) (305861489812519004809449) := hBridge9.trans hBridge8
  have hInt11 : (93551250950333666963819597995659407192799683601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (305861489812519004809449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (28613724989493889745228102449940842010157408938443288272804164495145849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (117395384816569942610538708564406805521 : Int) * (10834915081188681961 : Int) * (28613724989493889745228102449940842010157408938443288272804164495145849 : Int) = (1271969025411002481301770405024169059756856733068447906681 : Int) * 93551250950333666963819597995659407192799683601 * 305861489812519004809449 := rfl
  have hBridge15 : (q11EdgeS003G016082P01LogP2 * (q11EdgeS003G016082P01LogY ^ 2)) = N3.frac (1271969025411002481301770405024169059756856733068447906681) (28613724989493889745228102449940842010157408938443288272804164495145849) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (28613724989493889745228102449940842010157408938443288272804164495145849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (28613724989493889745228102449940842010157408938443288272804164495145849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1271969025411002481301770405024169059756856733068447906681 : Int) * 28613724989493889745228102449940842010157408938443288272804164495145849 = (1271969025411002481301770405024169059756856733068447906681 : Int) * 28613724989493889745228102449940842010157408938443288272804164495145849 := rfl
  have hBridge19 : (q11EdgeS003G016082P01LogP2 * (q11EdgeS003G016082P01LogY ^ 2)) = q11EdgeS003G016082P01LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G016082P01LogY ^ 2) 2 q11EdgeS003G016082P01LogP2 q11EdgeS003G016082P01LogP3 q11EdgeS003G016082P01LogP2_exact hBridge19
theorem q11EdgeS003G016082P01LogP4_exact : (q11EdgeS003G016082P01LogY ^ 2) ^ (4 : Nat) = q11EdgeS003G016082P01LogP4 := by
  have hBridge1 : q11EdgeS003G016082P01LogP4 = N3.frac (13781676376230540618030779452543731387844881680870167540952255854419916081441) (8751836554372305826232134898882845014961533331310793911340662363603943919090287210645708327201) := rfl
  have hBridge2 : q11EdgeS003G016082P01LogP3 = N3.frac (1271969025411002481301770405024169059756856733068447906681) (28613724989493889745228102449940842010157408938443288272804164495145849) := rfl
  have hBridge3 : q11EdgeS003G016082P01LogY = N3.frac (3291643219) (553047457107) := rfl
  have hInt4 : (553047457107 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (553047457107 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (305861489812519004809449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (3291643219 : Int) * (3291643219 : Int) * (305861489812519004809449 : Int) = (10834915081188681961 : Int) * 553047457107 * 553047457107 := rfl
  have hBridge8 : (q11EdgeS003G016082P01LogY * q11EdgeS003G016082P01LogY) = N3.frac (10834915081188681961) (305861489812519004809449) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G016082P01LogY ^ 2) = (q11EdgeS003G016082P01LogY * q11EdgeS003G016082P01LogY) := pow_two q11EdgeS003G016082P01LogY
  have hBridge10 : (q11EdgeS003G016082P01LogY ^ 2) = N3.frac (10834915081188681961) (305861489812519004809449) := hBridge9.trans hBridge8
  have hInt11 : (28613724989493889745228102449940842010157408938443288272804164495145849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (305861489812519004809449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (8751836554372305826232134898882845014961533331310793911340662363603943919090287210645708327201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1271969025411002481301770405024169059756856733068447906681 : Int) * (10834915081188681961 : Int) * (8751836554372305826232134898882845014961533331310793911340662363603943919090287210645708327201 : Int) = (13781676376230540618030779452543731387844881680870167540952255854419916081441 : Int) * 28613724989493889745228102449940842010157408938443288272804164495145849 * 305861489812519004809449 := rfl
  have hBridge15 : (q11EdgeS003G016082P01LogP3 * (q11EdgeS003G016082P01LogY ^ 2)) = N3.frac (13781676376230540618030779452543731387844881680870167540952255854419916081441) (8751836554372305826232134898882845014961533331310793911340662363603943919090287210645708327201) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (8751836554372305826232134898882845014961533331310793911340662363603943919090287210645708327201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (8751836554372305826232134898882845014961533331310793911340662363603943919090287210645708327201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (13781676376230540618030779452543731387844881680870167540952255854419916081441 : Int) * 8751836554372305826232134898882845014961533331310793911340662363603943919090287210645708327201 = (13781676376230540618030779452543731387844881680870167540952255854419916081441 : Int) * 8751836554372305826232134898882845014961533331310793911340662363603943919090287210645708327201 := rfl
  have hBridge19 : (q11EdgeS003G016082P01LogP3 * (q11EdgeS003G016082P01LogY ^ 2)) = q11EdgeS003G016082P01LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G016082P01LogY ^ 2) 3 q11EdgeS003G016082P01LogP3 q11EdgeS003G016082P01LogP4 q11EdgeS003G016082P01LogP3_exact hBridge19
theorem q11EdgeS003G016082P01LogP5_exact : (q11EdgeS003G016082P01LogY ^ 2) ^ (5 : Nat) = q11EdgeS003G016082P01LogP5 := by
  have hBridge1 : q11EdgeS003G016082P01LogP5 = N3.frac (149323293212882068199619305004451198451638026289236631331819841456050308699545195395422723585801) (2676849767115976447788279162034811312404067168446579922679835453566131802482000944853698552248900081550820587548522249) := rfl
  have hBridge2 : q11EdgeS003G016082P01LogP4 = N3.frac (13781676376230540618030779452543731387844881680870167540952255854419916081441) (8751836554372305826232134898882845014961533331310793911340662363603943919090287210645708327201) := rfl
  have hBridge3 : q11EdgeS003G016082P01LogY = N3.frac (3291643219) (553047457107) := rfl
  have hInt4 : (553047457107 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (553047457107 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (305861489812519004809449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (3291643219 : Int) * (3291643219 : Int) * (305861489812519004809449 : Int) = (10834915081188681961 : Int) * 553047457107 * 553047457107 := rfl
  have hBridge8 : (q11EdgeS003G016082P01LogY * q11EdgeS003G016082P01LogY) = N3.frac (10834915081188681961) (305861489812519004809449) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G016082P01LogY ^ 2) = (q11EdgeS003G016082P01LogY * q11EdgeS003G016082P01LogY) := pow_two q11EdgeS003G016082P01LogY
  have hBridge10 : (q11EdgeS003G016082P01LogY ^ 2) = N3.frac (10834915081188681961) (305861489812519004809449) := hBridge9.trans hBridge8
  have hInt11 : (8751836554372305826232134898882845014961533331310793911340662363603943919090287210645708327201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (305861489812519004809449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2676849767115976447788279162034811312404067168446579922679835453566131802482000944853698552248900081550820587548522249 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (13781676376230540618030779452543731387844881680870167540952255854419916081441 : Int) * (10834915081188681961 : Int) * (2676849767115976447788279162034811312404067168446579922679835453566131802482000944853698552248900081550820587548522249 : Int) = (149323293212882068199619305004451198451638026289236631331819841456050308699545195395422723585801 : Int) * 8751836554372305826232134898882845014961533331310793911340662363603943919090287210645708327201 * 305861489812519004809449 := rfl
  have hBridge15 : (q11EdgeS003G016082P01LogP4 * (q11EdgeS003G016082P01LogY ^ 2)) = N3.frac (149323293212882068199619305004451198451638026289236631331819841456050308699545195395422723585801) (2676849767115976447788279162034811312404067168446579922679835453566131802482000944853698552248900081550820587548522249) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (2676849767115976447788279162034811312404067168446579922679835453566131802482000944853698552248900081550820587548522249 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (2676849767115976447788279162034811312404067168446579922679835453566131802482000944853698552248900081550820587548522249 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (149323293212882068199619305004451198451638026289236631331819841456050308699545195395422723585801 : Int) * 2676849767115976447788279162034811312404067168446579922679835453566131802482000944853698552248900081550820587548522249 = (149323293212882068199619305004451198451638026289236631331819841456050308699545195395422723585801 : Int) * 2676849767115976447788279162034811312404067168446579922679835453566131802482000944853698552248900081550820587548522249 := rfl
  have hBridge19 : (q11EdgeS003G016082P01LogP4 * (q11EdgeS003G016082P01LogY ^ 2)) = q11EdgeS003G016082P01LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G016082P01LogY ^ 2) 4 q11EdgeS003G016082P01LogP4 q11EdgeS003G016082P01LogP5 q11EdgeS003G016082P01LogP4_exact hBridge19
theorem q11EdgeS003G016082P01LogP6_exact : (q11EdgeS003G016082P01LogY ^ 2) ^ (6 : Nat) = q11EdgeS003G016082P01LogP6 := by
  have hBridge1 : q11EdgeS003G016082P01LogP6 = N3.frac (1617905201605015475996910305341106972153873666046979671257194636159910297808044402991042973425226182275010884435761) (818745257774387100810932324234290265142206434109486235377834453516860018526110493031411083374832133755755107855957316117619034199883781930801) := rfl
  have hBridge2 : q11EdgeS003G016082P01LogP5 = N3.frac (149323293212882068199619305004451198451638026289236631331819841456050308699545195395422723585801) (2676849767115976447788279162034811312404067168446579922679835453566131802482000944853698552248900081550820587548522249) := rfl
  have hBridge3 : q11EdgeS003G016082P01LogY = N3.frac (3291643219) (553047457107) := rfl
  have hInt4 : (553047457107 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (553047457107 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (305861489812519004809449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (3291643219 : Int) * (3291643219 : Int) * (305861489812519004809449 : Int) = (10834915081188681961 : Int) * 553047457107 * 553047457107 := rfl
  have hBridge8 : (q11EdgeS003G016082P01LogY * q11EdgeS003G016082P01LogY) = N3.frac (10834915081188681961) (305861489812519004809449) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G016082P01LogY ^ 2) = (q11EdgeS003G016082P01LogY * q11EdgeS003G016082P01LogY) := pow_two q11EdgeS003G016082P01LogY
  have hBridge10 : (q11EdgeS003G016082P01LogY ^ 2) = N3.frac (10834915081188681961) (305861489812519004809449) := hBridge9.trans hBridge8
  have hInt11 : (2676849767115976447788279162034811312404067168446579922679835453566131802482000944853698552248900081550820587548522249 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (305861489812519004809449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (818745257774387100810932324234290265142206434109486235377834453516860018526110493031411083374832133755755107855957316117619034199883781930801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (149323293212882068199619305004451198451638026289236631331819841456050308699545195395422723585801 : Int) * (10834915081188681961 : Int) * (818745257774387100810932324234290265142206434109486235377834453516860018526110493031411083374832133755755107855957316117619034199883781930801 : Int) = (1617905201605015475996910305341106972153873666046979671257194636159910297808044402991042973425226182275010884435761 : Int) * 2676849767115976447788279162034811312404067168446579922679835453566131802482000944853698552248900081550820587548522249 * 305861489812519004809449 := rfl
  have hBridge15 : (q11EdgeS003G016082P01LogP5 * (q11EdgeS003G016082P01LogY ^ 2)) = N3.frac (1617905201605015475996910305341106972153873666046979671257194636159910297808044402991042973425226182275010884435761) (818745257774387100810932324234290265142206434109486235377834453516860018526110493031411083374832133755755107855957316117619034199883781930801) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (818745257774387100810932324234290265142206434109486235377834453516860018526110493031411083374832133755755107855957316117619034199883781930801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (818745257774387100810932324234290265142206434109486235377834453516860018526110493031411083374832133755755107855957316117619034199883781930801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1617905201605015475996910305341106972153873666046979671257194636159910297808044402991042973425226182275010884435761 : Int) * 818745257774387100810932324234290265142206434109486235377834453516860018526110493031411083374832133755755107855957316117619034199883781930801 = (1617905201605015475996910305341106972153873666046979671257194636159910297808044402991042973425226182275010884435761 : Int) * 818745257774387100810932324234290265142206434109486235377834453516860018526110493031411083374832133755755107855957316117619034199883781930801 := rfl
  have hBridge19 : (q11EdgeS003G016082P01LogP5 * (q11EdgeS003G016082P01LogY ^ 2)) = q11EdgeS003G016082P01LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G016082P01LogY ^ 2) 5 q11EdgeS003G016082P01LogP5 q11EdgeS003G016082P01LogP6 q11EdgeS003G016082P01LogP5_exact hBridge19
def q11EdgeS003G016082P01LogPositive : QI := ⟨((1537335131823 : Rat) / 1099511627776), ((1537335131825 : Rat) / 1099511627776)⟩
theorem q11EdgeS003G016082P01LogPositive_exact : logPos q11EdgeS003G016082P01LogArgument q11EdgeS003G016082P01LogK = q11EdgeS003G016082P01LogPositive := by
  refine q11LogPos082_exact q11EdgeS003G016082P01LogArgument q11EdgeS003G016082P01LogK q11EdgeS003G016082P01LogDown q11EdgeS003G016082P01LogUp q11EdgeS003G016082P01LogY q11EdgeS003G016082P01LogH0 q11EdgeS003G016082P01LogP6 q11EdgeS003G016082P01LogPositive
    q11EdgeS003G016082P01LogDown_exact q11EdgeS003G016082P01LogUp_exact q11EdgeS003G016082P01LogY_exact q11EdgeS003G016082P01LogH0_exact q11EdgeS003G016082P01LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G016082P01LogDown = N3.frac (278169550163) (274877906944) := rfl
  have hBridge5 : q11EdgeS003G016082P01LogUp = N3.frac (1112678200653) (1099511627776) := rfl
  have hBridge6 : q11EdgeS003G016082P01LogY = N3.frac (3291643219) (553047457107) := rfl
  have hBridge7 : q11EdgeS003G016082P01LogH0 = N3.frac (114511036650969975582337581605741388719065635756636402479207678467564876074281743856062445924325074697084532816052061452) (114509684482183436933165275264822483919507317761325918914637405513662304883952262640963771401758503488562880689575673985) := rfl
  have hBridge8 : q11EdgeS003G016082P01LogP6 = N3.frac (1617905201605015475996910305341106972153873666046979671257194636159910297808044402991042973425226182275010884435761) (818745257774387100810932324234290265142206434109486235377834453516860018526110493031411083374832133755755107855957316117619034199883781930801) := rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : 0 < (274877906944 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 274877906943 rfl
  have hInt11 : (0 : Int) * 274877906944 < (278169550163 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 278169550162 rfl
  have hBridge12 : (0 : Rat) < q11EdgeS003G016082P01LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt14 : 0 < (553047457107 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 553047457106 rfl
  have hInt15 : (0 : Int) * 553047457107 ≤ (3291643219 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3291643219 rfl
  have hBridge16 : (0 : Rat) ≤ q11EdgeS003G016082P01LogY := by simpa only [hBridge1, hBridge6] using N3.le hInt13 hInt14 hInt15
  have hInt17 : (553047457107 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (114509684482183436933165275264822483919507317761325918914637405513662304883952262640963771401758503488562880689575673985 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (63329289816996447843000562197763760741442920560179515404390290520274918862790345585564009905454989222463489623240461140249903261395 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (3291643219 : Int) * (114511036650969975582337581605741388719065635756636402479207678467564876074281743856062445924325074697084532816052061452 : Int) * (63329289816996447843000562197763760741442920560179515404390290520274918862790345585564009905454989222463489623240461140249903261395 : Int) = (376929477292825789898197076661397773644755495954256148469238743320492235772484842459302862167358819278326781513740742429447093988 : Int) * 553047457107 * 114509684482183436933165275264822483919507317761325918914637405513662304883952262640963771401758503488562880689575673985 := rfl
  have hBridge21 : (q11EdgeS003G016082P01LogY * q11EdgeS003G016082P01LogH0) = N3.frac (376929477292825789898197076661397773644755495954256148469238743320492235772484842459302862167358819278326781513740742429447093988) (63329289816996447843000562197763760741442920560179515404390290520274918862790345585564009905454989222463489623240461140249903261395) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (63329289816996447843000562197763760741442920560179515404390290520274918862790345585564009905454989222463489623240461140249903261395 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (63329289816996447843000562197763760741442920560179515404390290520274918862790345585564009905454989222463489623240461140249903261395 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (2 : Int) * (376929477292825789898197076661397773644755495954256148469238743320492235772484842459302862167358819278326781513740742429447093988 : Int) * (63329289816996447843000562197763760741442920560179515404390290520274918862790345585564009905454989222463489623240461140249903261395 : Int) = (753858954585651579796394153322795547289510991908512296938477486640984471544969684918605724334717638556653563027481484858894187976 : Int) * 1 * 63329289816996447843000562197763760741442920560179515404390290520274918862790345585564009905454989222463489623240461140249903261395 := rfl
  have hBridge26 : ((2 : Rat) * (q11EdgeS003G016082P01LogY * q11EdgeS003G016082P01LogH0)) = N3.frac (753858954585651579796394153322795547289510991908512296938477486640984471544969684918605724334717638556653563027481484858894187976) (63329289816996447843000562197763760741442920560179515404390290520274918862790345585564009905454989222463489623240461140249903261395) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge21).trans (N3.mul hInt22 hInt23 hInt24 hInt25)
  have hInt27 : (553047457107 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (818745257774387100810932324234290265142206434109486235377834453516860018526110493031411083374832133755755107855957316117619034199883781930801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (452804982830540008418948179503643462029822070123505510501929805869912426397142318254331943536426875296611259826363712519981752583626991951759607689652707 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (3291643219 : Int) * (1617905201605015475996910305341106972153873666046979671257194636159910297808044402991042973425226182275010884435761 : Int) * (452804982830540008418948179503643462029822070123505510501929805869912426397142318254331943536426875296611259826363712519981752583626991951759607689652707 : Int) = (5325566685847977107955287071527274246843920077426211170324593929078940931428119922756369921212742966426797570904165336754659 : Int) * 553047457107 * 818745257774387100810932324234290265142206434109486235377834453516860018526110493031411083374832133755755107855957316117619034199883781930801 := rfl
  have hBridge31 : (q11EdgeS003G016082P01LogY * q11EdgeS003G016082P01LogP6) = N3.frac (5325566685847977107955287071527274246843920077426211170324593929078940931428119922756369921212742966426797570904165336754659) (452804982830540008418948179503643462029822070123505510501929805869912426397142318254331943536426875296611259826363712519981752583626991951759607689652707) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge8).trans (N3.mul hInt27 hInt28 hInt29 hInt30)
  have hInt32 : (553047457107 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (553047457107 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (305861489812519004809449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (3291643219 : Int) * (3291643219 : Int) * (305861489812519004809449 : Int) = (10834915081188681961 : Int) * 553047457107 * 553047457107 := rfl
  have hBridge36 : (q11EdgeS003G016082P01LogY * q11EdgeS003G016082P01LogY) = N3.frac (10834915081188681961) (305861489812519004809449) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt32 hInt33 hInt34 hInt35)
  have hBridge37 : (q11EdgeS003G016082P01LogY ^ 2) = (q11EdgeS003G016082P01LogY * q11EdgeS003G016082P01LogY) := pow_two q11EdgeS003G016082P01LogY
  have hBridge38 : (q11EdgeS003G016082P01LogY ^ 2) = N3.frac (10834915081188681961) (305861489812519004809449) := hBridge37.trans hBridge36
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (305861489812519004809449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (305861489812519004809449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((1 : Int) * 305861489812519004809449 - (10834915081188681961 : Int) * 1) * (305861489812519004809449 : Int) = (305850654897437816127488 : Int) * 1 * 305861489812519004809449 := rfl
  have hBridge43 : ((1 : Rat) - (q11EdgeS003G016082P01LogY ^ 2)) = N3.frac (305850654897437816127488) (305861489812519004809449) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge38).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (452804982830540008418948179503643462029822070123505510501929805869912426397142318254331943536426875296611259826363712519981752583626991951759607689652707 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (305861489812519004809449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (452788942551849431035215606297427841962867808280386480791868277406128998726742071467309378892394741280979679771306854935013601574148956892628753825398784 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (305850654897437816127488 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt48 : (5325566685847977107955287071527274246843920077426211170324593929078940931428119922756369921212742966426797570904165336754659 : Int) * 305861489812519004809449 * (452788942551849431035215606297427841962867808280386480791868277406128998726742071467309378892394741280979679771306854935013601574148956892628753825398784 : Int) = (5325566685847977107955287071527274246843920077426211170324593929078940931428119922756369921212742966426797570904165336754659 : Int) * 452804982830540008418948179503643462029822070123505510501929805869912426397142318254331943536426875296611259826363712519981752583626991951759607689652707 * (305850654897437816127488 : Int) := rfl
  have hBridge49 : ((q11EdgeS003G016082P01LogY * q11EdgeS003G016082P01LogP6) / ((1 : Rat) - (q11EdgeS003G016082P01LogY ^ 2))) = N3.frac (5325566685847977107955287071527274246843920077426211170324593929078940931428119922756369921212742966426797570904165336754659) (452788942551849431035215606297427841962867808280386480791868277406128998726742071467309378892394741280979679771306854935013601574148956892628753825398784) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge31 hBridge43).trans (N3.div hInt44 hInt47 hInt45 hInt46 hInt48)
  have hInt50 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (452788942551849431035215606297427841962867808280386480791868277406128998726742071467309378892394741280979679771306854935013601574148956892628753825398784 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt52 : (226394471275924715517607803148713920981433904140193240395934138703064499363371035733654689446197370640489839885653427467506800787074478446314376912699392 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt53 : (2 : Int) * (5325566685847977107955287071527274246843920077426211170324593929078940931428119922756369921212742966426797570904165336754659 : Int) * (226394471275924715517607803148713920981433904140193240395934138703064499363371035733654689446197370640489839885653427467506800787074478446314376912699392 : Int) = (5325566685847977107955287071527274246843920077426211170324593929078940931428119922756369921212742966426797570904165336754659 : Int) * 1 * 452788942551849431035215606297427841962867808280386480791868277406128998726742071467309378892394741280979679771306854935013601574148956892628753825398784 := rfl
  have hBridge54 : ((2 : Rat) * ((q11EdgeS003G016082P01LogY * q11EdgeS003G016082P01LogP6) / ((1 : Rat) - (q11EdgeS003G016082P01LogY ^ 2)))) = N3.frac (5325566685847977107955287071527274246843920077426211170324593929078940931428119922756369921212742966426797570904165336754659) (226394471275924715517607803148713920981433904140193240395934138703064499363371035733654689446197370640489839885653427467506800787074478446314376912699392) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge49).trans (N3.mul hInt50 hInt51 hInt52 hInt53)
  have hInt55 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge56 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt55
  have hBridge57 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge56, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge58 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge56, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge60 : (q11EdgeS003G016082P01LogK : Rat) = (2 : Rat) := by simp only [q11EdgeS003G016082P01LogK, Int.cast_ofNat]
  have hBridge61 : (q11EdgeS003G016082P01LogK : Rat) = N3.frac (2) (1) := hBridge60.trans hBridge59
  have hInt62 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt63 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt64 : (0 : Int) * 1 ≤ (2 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hBridge65 : (0 : Rat) ≤ (q11EdgeS003G016082P01LogK : Rat) := by simpa only [hBridge1, hBridge61] using N3.le hInt62 hInt63 hInt64
  have hInt66 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt67 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt68 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : ((1112678200653 : Int) * 274877906944 - (278169550163 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 274877906944 := rfl
  have hBridge70 : (q11EdgeS003G016082P01LogUp - q11EdgeS003G016082P01LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt66 hInt67 hInt68 hInt69)
  have hInt71 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt72 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt73 : (1112678200652 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (278169550163 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (1 : Int) * 274877906944 * (1112678200652 : Int) = (1 : Int) * 1099511627776 * (278169550163 : Int) := rfl
  have hBridge76 : ((q11EdgeS003G016082P01LogUp - q11EdgeS003G016082P01LogDown) / q11EdgeS003G016082P01LogDown) = N3.frac (1) (1112678200652) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge70 hBridge4).trans (N3.div hInt71 hInt74 hInt72 hInt73 hInt75)
  have hInt77 : (63329289816996447843000562197763760741442920560179515404390290520274918862790345585564009905454989222463489623240461140249903261395 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt78 : (226394471275924715517607803148713920981433904140193240395934138703064499363371035733654689446197370640489839885653427467506800787074478446314376912699392 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt79 : (87161871441231015474279004212254859577852053093974397552434643400679832254897848757457055436785987696588588355976569574990118303023674201831035111389265920 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt80 : ((753858954585651579796394153322795547289510991908512296938477486640984471544969684918605724334717638556653563027481484858894187976 : Int) * 226394471275924715517607803148713920981433904140193240395934138703064499363371035733654689446197370640489839885653427467506800787074478446314376912699392 - (5325566685847977107955287071527274246843920077426211170324593929078940931428119922756369921212742966426797570904165336754659 : Int) * 63329289816996447843000562197763760741442920560179515404390290520274918862790345585564009905454989222463489623240461140249903261395) * (87161871441231015474279004212254859577852053093974397552434643400679832254897848757457055436785987696588588355976569574990118303023674201831035111389265920 : Int) = (1037557147321437158557613912812032226631237347974326954884002893800681027004899899091943132881725106273946474085284741652925356296874173552741557286535581 : Int) * 63329289816996447843000562197763760741442920560179515404390290520274918862790345585564009905454989222463489623240461140249903261395 * 226394471275924715517607803148713920981433904140193240395934138703064499363371035733654689446197370640489839885653427467506800787074478446314376912699392 := rfl
  have hBridge81 : (((2 : Rat) * (q11EdgeS003G016082P01LogY * q11EdgeS003G016082P01LogH0)) - ((2 : Rat) * ((q11EdgeS003G016082P01LogY * q11EdgeS003G016082P01LogP6) / ((1 : Rat) - (q11EdgeS003G016082P01LogY ^ 2))))) = N3.frac (1037557147321437158557613912812032226631237347974326954884002893800681027004899899091943132881725106273946474085284741652925356296874173552741557286535581) (87161871441231015474279004212254859577852053093974397552434643400679832254897848757457055436785987696588588355976569574990118303023674201831035111389265920) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge26 hBridge54).trans (N3.sub hInt77 hInt78 hInt79 hInt80)
  have hInt82 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt83 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt84 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt85 : (2 : Int) * (693147180559945309417 : Int) * (500000000000000000000 : Int) = (693147180559945309417 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge86 : ((q11EdgeS003G016082P01LogK : Rat) * L2.lo) = N3.frac (693147180559945309417) (500000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge61 hBridge57).trans (N3.mul hInt82 hInt83 hInt84 hInt85)
  have hInt87 : (87161871441231015474279004212254859577852053093974397552434643400679832254897848757457055436785987696588588355976569574990118303023674201831035111389265920 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (8312403816340543315341854497170911748681264218709411387675728168552382684221062541719155830076788682612284503553063352107059316923491878684142600192000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt90 : ((1037557147321437158557613912812032226631237347974326954884002893800681027004899899091943132881725106273946474085284741652925356296874173552741557286535581 : Int) * 500000000000000000000 + (693147180559945309417 : Int) * 87161871441231015474279004212254859577852053093974397552434643400679832254897848757457055436785987696588588355976569574990118303023674201831035111389265920) * (8312403816340543315341854497170911748681264218709411387675728168552382684221062541719155830076788682612284503553063352107059316923491878684142600192000000000000000000000 : Int) = (11622387698264773131816203680126355264590731319974526596653973173172256508735973507683614015536250702129917305172899234799042758870268308814683879891243516658469994794253 : Int) * 87161871441231015474279004212254859577852053093974397552434643400679832254897848757457055436785987696588588355976569574990118303023674201831035111389265920 * 500000000000000000000 := rfl
  have hBridge91 : ((((2 : Rat) * (q11EdgeS003G016082P01LogY * q11EdgeS003G016082P01LogH0)) - ((2 : Rat) * ((q11EdgeS003G016082P01LogY * q11EdgeS003G016082P01LogP6) / ((1 : Rat) - (q11EdgeS003G016082P01LogY ^ 2))))) + ((q11EdgeS003G016082P01LogK : Rat) * L2.lo)) = N3.frac (11622387698264773131816203680126355264590731319974526596653973173172256508735973507683614015536250702129917305172899234799042758870268308814683879891243516658469994794253) (8312403816340543315341854497170911748681264218709411387675728168552382684221062541719155830076788682612284503553063352107059316923491878684142600192000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge81 hBridge86).trans (N3.add hInt87 hInt88 hInt89 hInt90)
  have hInt92 : (63329289816996447843000562197763760741442920560179515404390290520274918862790345585564009905454989222463489623240461140249903261395 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (226394471275924715517607803148713920981433904140193240395934138703064499363371035733654689446197370640489839885653427467506800787074478446314376912699392 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (87161871441231015474279004212254859577852053093974397552434643400679832254897848757457055436785987696588588355976569574990118303023674201831035111389265920 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt95 : ((753858954585651579796394153322795547289510991908512296938477486640984471544969684918605724334717638556653563027481484858894187976 : Int) * 226394471275924715517607803148713920981433904140193240395934138703064499363371035733654689446197370640489839885653427467506800787074478446314376912699392 + (5325566685847977107955287071527274246843920077426211170324593929078940931428119922756369921212742966426797570904165336754659 : Int) * 63329289816996447843000562197763760741442920560179515404390290520274918862790345585564009905454989222463489623240461140249903261395) * (87161871441231015474279004212254859577852053093974397552434643400679832254897848757457055436785987696588588355976569574990118303023674201831035111389265920 : Int) = (1037557147321437158557613916912718574734179721099897999960004063870499486623082500241880458272509623473598814607689580986737440445508303148948866587623011 : Int) * 63329289816996447843000562197763760741442920560179515404390290520274918862790345585564009905454989222463489623240461140249903261395 * 226394471275924715517607803148713920981433904140193240395934138703064499363371035733654689446197370640489839885653427467506800787074478446314376912699392 := rfl
  have hBridge96 : (((2 : Rat) * (q11EdgeS003G016082P01LogY * q11EdgeS003G016082P01LogH0)) + ((2 : Rat) * ((q11EdgeS003G016082P01LogY * q11EdgeS003G016082P01LogP6) / ((1 : Rat) - (q11EdgeS003G016082P01LogY ^ 2))))) = N3.frac (1037557147321437158557613916912718574734179721099897999960004063870499486623082500241880458272509623473598814607689580986737440445508303148948866587623011) (87161871441231015474279004212254859577852053093974397552434643400679832254897848757457055436785987696588588355976569574990118303023674201831035111389265920) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge26 hBridge54).trans (N3.add hInt92 hInt93 hInt94 hInt95)
  have hInt97 : (87161871441231015474279004212254859577852053093974397552434643400679832254897848757457055436785987696588588355976569574990118303023674201831035111389265920 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (1112678200652 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (87161871441231015474279004212254859577852053093974397552434643400679832254897848757457055436785987696588588355976569574990118303023674201831035111389265920 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt100 : ((1037557147321437158557613916912718574734179721099897999960004063870499486623082500241880458272509623473598814607689580986737440445508303148948866587623011 : Int) * 1112678200652 + (1 : Int) * 87161871441231015474279004212254859577852053093974397552434643400679832254897848757457055436785987696588588355976569574990118303023674201831035111389265920) * (87161871441231015474279004212254859577852053093974397552434643400679832254897848757457055436785987696588588355976569574990118303023674201831035111389265920 : Int) = (1037557147399772360406770720621669435993094381274816223989132805213183026253184145457965015403735816444060993052317370054663145382211977836107182716943971 : Int) * 87161871441231015474279004212254859577852053093974397552434643400679832254897848757457055436785987696588588355976569574990118303023674201831035111389265920 * 1112678200652 := rfl
  have hBridge101 : ((((2 : Rat) * (q11EdgeS003G016082P01LogY * q11EdgeS003G016082P01LogH0)) + ((2 : Rat) * ((q11EdgeS003G016082P01LogY * q11EdgeS003G016082P01LogP6) / ((1 : Rat) - (q11EdgeS003G016082P01LogY ^ 2))))) + ((q11EdgeS003G016082P01LogUp - q11EdgeS003G016082P01LogDown) / q11EdgeS003G016082P01LogDown)) = N3.frac (1037557147399772360406770720621669435993094381274816223989132805213183026253184145457965015403735816444060993052317370054663145382211977836107182716943971) (87161871441231015474279004212254859577852053093974397552434643400679832254897848757457055436785987696588588355976569574990118303023674201831035111389265920) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge96 hBridge76).trans (N3.add hInt97 hInt98 hInt99 hInt100)
  have hInt102 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (250000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt105 : (2 : Int) * (693147180559945309418 : Int) * (250000000000000000000 : Int) = (346573590279972654709 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge106 : ((q11EdgeS003G016082P01LogK : Rat) * L2.hi) = N3.frac (346573590279972654709) (250000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge61 hBridge58).trans (N3.mul hInt102 hInt103 hInt104 hInt105)
  have hInt107 : (87161871441231015474279004212254859577852053093974397552434643400679832254897848757457055436785987696588588355976569574990118303023674201831035111389265920 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (250000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (8312403816340543315341854497170911748681264218709411387675728168552382684221062541719155830076788682612284503553063352107059316923491878684142600192000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt110 : ((1037557147399772360406770720621669435993094381274816223989132805213183026253184145457965015403735816444060993052317370054663145382211977836107182716943971 : Int) * 250000000000000000000 + (346573590279972654709 : Int) * 87161871441231015474279004212254859577852053093974397552434643400679832254897848757457055436785987696588588355976569574990118303023674201831035111389265920) * (8312403816340543315341854497170911748681264218709411387675728168552382684221062541719155830076788682612284503553063352107059316923491878684142600192000000000000000000000 : Int) = (11622387698272243758840232510720618268923313320871457194747085548202817077960631857022849468858833558087428122685469101341373974327926212813377905125127921642339744838387 : Int) * 87161871441231015474279004212254859577852053093974397552434643400679832254897848757457055436785987696588588355976569574990118303023674201831035111389265920 * 250000000000000000000 := rfl
  have hBridge111 : (((((2 : Rat) * (q11EdgeS003G016082P01LogY * q11EdgeS003G016082P01LogH0)) + ((2 : Rat) * ((q11EdgeS003G016082P01LogY * q11EdgeS003G016082P01LogP6) / ((1 : Rat) - (q11EdgeS003G016082P01LogY ^ 2))))) + ((q11EdgeS003G016082P01LogUp - q11EdgeS003G016082P01LogDown) / q11EdgeS003G016082P01LogDown)) + ((q11EdgeS003G016082P01LogK : Rat) * L2.hi)) = N3.frac (11622387698272243758840232510720618268923313320871457194747085548202817077960631857022849468858833558087428122685469101341373974327926212813377905125127921642339744838387) (8312403816340543315341854497170911748681264218709411387675728168552382684221062541719155830076788682612284503553063352107059316923491878684142600192000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge101 hBridge106).trans (N3.add hInt107 hInt108 hInt109 hInt110)
  have hInt112 : 0 < (8312403816340543315341854497170911748681264218709411387675728168552382684221062541719155830076788682612284503553063352107059316923491878684142600192000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt113 : (1537335131823 : Int) * 8312403816340543315341854497170911748681264218709411387675728168552382684221062541719155830076788682612284503553063352107059316923491878684142600192000000000000000000000 ≤ (11622387698264773131816203680126355264590731319974526596653973173172256508735973507683614015536250702129917305172899234799042758870268308814683879891243516658469994794253 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2961197652072181870961504608211393987530782538812517073472090635571230994277024349371845438617381169997022488144028260617848912343433864190127739944916233883362239971328 rfl
  have hInt114 : (11622387698264773131816203680126355264590731319974526596653973173172256508735973507683614015536250702129917305172899234799042758870268308814683879891243516658469994794253 : Int) * 1099511627776 < ((1537335131823 : Int)+1) * 8312403816340543315341854497170911748681264218709411387675728168552382684221062541719155830076788682612284503553063352107059316923491878684142600192000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 5351206164268361444380349888959517761150481679896894314203637532981151689944038192347310391459407512615262015409035091489210404580058014494014860247083766116637760028671 rfl
  have hBridge115 : (rdn ((((2 : Rat) * (q11EdgeS003G016082P01LogY * q11EdgeS003G016082P01LogH0)) - ((2 : Rat) * ((q11EdgeS003G016082P01LogY * q11EdgeS003G016082P01LogP6) / ((1 : Rat) - (q11EdgeS003G016082P01LogY ^ 2))))) + ((q11EdgeS003G016082P01LogK : Rat) * L2.lo))) = N3.frac (1537335131823) 1099511627776 := root129_rdn_cert (1537335131823 : Int) hInt112 hBridge91 hInt113 hInt114
  have hInt116 : 0 < (8312403816340543315341854497170911748681264218709411387675728168552382684221062541719155830076788682612284503553063352107059316923491878684142600192000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt117 : ((1537335131825 : Int)-1) * 8312403816340543315341854497170911748681264218709411387675728168552382684221062541719155830076788682612284503553063352107059316923491878684142600192000000000000000000000 < (11622387698272243758840232510720618268923313320871457194747085548202817077960631857022849468858833558087428122685469101341373974327926212813377905125127921642339744838387 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2862835115428952747871515411813858518032772231562334769737391680984080229507989113695033183014250543758919287476640426096804425576349048579846374988752128475384420237311 rfl
  have hInt118 : (11622387698272243758840232510720618268923313320871457194747085548202817077960631857022849468858833558087428122685469101341373974327926212813377905125127921642339744838387 : Int) * 1099511627776 ≤ (1537335131825 : Int) * 8312403816340543315341854497170911748681264218709411387675728168552382684221062541719155830076788682612284503553063352107059316923491878684142600192000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 5449568700911590567470339085357053230648491987147076617938336487568302454713073428024122647062538138853365216076422926010254891347142830104296225203247871524615579762688 rfl
  have hBridge119 : (rup (((((2 : Rat) * (q11EdgeS003G016082P01LogY * q11EdgeS003G016082P01LogH0)) + ((2 : Rat) * ((q11EdgeS003G016082P01LogY * q11EdgeS003G016082P01LogP6) / ((1 : Rat) - (q11EdgeS003G016082P01LogY ^ 2))))) + ((q11EdgeS003G016082P01LogUp - q11EdgeS003G016082P01LogDown) / q11EdgeS003G016082P01LogDown)) + ((q11EdgeS003G016082P01LogK : Rat) * L2.hi))) = N3.frac (1537335131825) 1099511627776 := root129_rup_cert (1537335131825 : Int) hInt116 hBridge111 hInt117 hInt118
  have hBridge120 : q11EdgeS003G016082P01LogPositive.lo = N3.frac (1537335131823) (1099511627776) := rfl
  have hBridge121 : q11EdgeS003G016082P01LogPositive.hi = N3.frac (1537335131825) (1099511627776) := rfl
  have hInt122 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt123 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt124 : (1537335131823 : Int) * 1099511627776 = (1537335131823 : Int) * 1099511627776 := rfl
  have hBridge125 : (rdn ((((2 : Rat) * (q11EdgeS003G016082P01LogY * q11EdgeS003G016082P01LogH0)) - ((2 : Rat) * ((q11EdgeS003G016082P01LogY * q11EdgeS003G016082P01LogP6) / ((1 : Rat) - (q11EdgeS003G016082P01LogY ^ 2))))) + ((q11EdgeS003G016082P01LogK : Rat) * L2.lo))) = q11EdgeS003G016082P01LogPositive.lo := by simpa only [hBridge115, hBridge120] using N3.eq hInt122 hInt123 hInt124
  have hInt126 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt127 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt128 : (1537335131825 : Int) * 1099511627776 = (1537335131825 : Int) * 1099511627776 := rfl
  have hBridge129 : (rup (((((2 : Rat) * (q11EdgeS003G016082P01LogY * q11EdgeS003G016082P01LogH0)) + ((2 : Rat) * ((q11EdgeS003G016082P01LogY * q11EdgeS003G016082P01LogP6) / ((1 : Rat) - (q11EdgeS003G016082P01LogY ^ 2))))) + ((q11EdgeS003G016082P01LogUp - q11EdgeS003G016082P01LogDown) / q11EdgeS003G016082P01LogDown)) + ((q11EdgeS003G016082P01LogK : Rat) * L2.hi))) = q11EdgeS003G016082P01LogPositive.hi := by simpa only [hBridge119, hBridge121] using N3.eq hInt126 hInt127 hInt128
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge65, abs_of_nonneg hBridge16]
  exact ⟨hBridge125, hBridge129⟩
def q11EdgeS003G016082P01LogValue : QI := ⟨((1537335131823 : Rat) / 1099511627776), ((1537335131825 : Rat) / 1099511627776)⟩
theorem q11EdgeS003G016082P01LogValue_exact : logI q11EdgeS003G016082P01LogArgument = q11EdgeS003G016082P01LogValue := by
  refine q11LogI082_exact q11EdgeS003G016082P01LogArgument q11EdgeS003G016082P01LogK q11EdgeS003G016082P01LogPositive q11EdgeS003G016082P01LogValue q11EdgeS003G016082P01LogK_exact q11EdgeS003G016082P01LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G016082P01LogArgument = N3.frac (6370805108139031789950514821921133156049) (1573854482496917099025412333114506250000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (1573854482496917099025412333114506250000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1573854482496917099025412333114506249999 rfl
  have hInt7 : (0 : Int) * 1573854482496917099025412333114506250000 < (6370805108139031789950514821921133156049 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 6370805108139031789950514821921133156048 rfl
  have hBridge8 : (0 : Rat) < q11EdgeS003G016082P01LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS003G016082P01LogPositive.lo = N3.frac (1537335131823) (1099511627776) := rfl
  have hBridge10 : q11EdgeS003G016082P01LogPositive.hi = N3.frac (1537335131825) (1099511627776) := rfl
  have hBridge11 : q11EdgeS003G016082P01LogValue.lo = N3.frac (1537335131823) (1099511627776) := rfl
  have hBridge12 : q11EdgeS003G016082P01LogValue.hi = N3.frac (1537335131825) (1099511627776) := rfl
  have hInt13 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1537335131823 : Int) * 1099511627776 = (1537335131823 : Int) * 1099511627776 := rfl
  have hBridge16 : q11EdgeS003G016082P01LogPositive.lo = q11EdgeS003G016082P01LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1537335131825 : Int) * 1099511627776 = (1537335131825 : Int) * 1099511627776 := rfl
  have hBridge20 : q11EdgeS003G016082P01LogPositive.hi = q11EdgeS003G016082P01LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS003G016082P01AtanMagnitude : Rat := ((11290219974667522001 : Rat) / 1596046271875000000)
def q11EdgeS003G016082P01AtanReduced : Rat := ((1596046271875000000 : Rat) / 11290219974667522001)
def q11EdgeS003G016082P01AtanRatio : Rat := ((-4906034887167522001 : Rat) / 46756926170545088004)
def q11EdgeS003G016082P01AtanDown : Rat := ((-115367772147 : Rat) / 1099511627776)
def q11EdgeS003G016082P01AtanUp : Rat := ((-57683886073 : Rat) / 549755813888)
def q11EdgeS003G016082P01AtanIndex : Nat := 1
theorem q11EdgeS003G016082P01AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS003G016082P01AtanArgument = q11EdgeS003G016082P01AtanMagnitude := by
  have hBridge1 : q11EdgeS003G016082P01AtanArgument = N3.frac (11290219974667522001) (1596046271875000000) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (1596046271875000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1596046271874999999 rfl
  have hInt5 : (0 : Int) * 1596046271875000000 ≤ (11290219974667522001 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 11290219974667522001 rfl
  have hBridge6 : (0 : Rat) ≤ q11EdgeS003G016082P01AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS003G016082P01AtanMagnitude = N3.frac (11290219974667522001) (1596046271875000000) := rfl
  have hInt8 : (1596046271875000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (1596046271875000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (11290219974667522001 : Int) * 1596046271875000000 = (11290219974667522001 : Int) * 1596046271875000000 := rfl
  have hBridge11 : q11EdgeS003G016082P01AtanArgument = q11EdgeS003G016082P01AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS003G016082P01AtanReduced_exact : q11AtanPArg082 q11EdgeS003G016082P01AtanMagnitude = q11EdgeS003G016082P01AtanReduced := by
  have hBridge1 : q11EdgeS003G016082P01AtanMagnitude = N3.frac (11290219974667522001) (1596046271875000000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (1596046271875000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1596046271874999999 rfl
  have hInt5 : (1 : Int) * 1596046271875000000 < (11290219974667522001 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 9694173702792522000 rfl
  have hBridge6 : (1 : Rat) < q11EdgeS003G016082P01AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1596046271875000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (11290219974667522001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (11290219974667522001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) * 1596046271875000000 * (11290219974667522001 : Int) = (1596046271875000000 : Int) * 1 * (11290219974667522001 : Int) := rfl
  have hBridge12 : ((1 : Rat) / q11EdgeS003G016082P01AtanMagnitude) = N3.frac (1596046271875000000) (11290219974667522001) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS003G016082P01AtanReduced = N3.frac (1596046271875000000) (11290219974667522001) := rfl
  have hInt14 : (11290219974667522001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11290219974667522001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1596046271875000000 : Int) * 11290219974667522001 = (1596046271875000000 : Int) * 11290219974667522001 := rfl
  have hBridge17 : ((1 : Rat) / q11EdgeS003G016082P01AtanMagnitude) = q11EdgeS003G016082P01AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS003G016082P01AtanIndex_exact : atIdx q11EdgeS003G016082P01AtanReduced = q11EdgeS003G016082P01AtanIndex := by
  have hBridge1 : q11EdgeS003G016082P01AtanReduced = N3.frac (1596046271875000000) (11290219974667522001) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt11 : 0 < (11290219974667522001 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 11290219974667522000 rfl
  have hInt12 : (1 : Int) * 11290219974667522001 ≤ (1596046271875000000 : Int) * 8 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1478150200332477999 rfl
  have hBridge13 : ((1 : Rat) / (8 : Rat)) ≤ q11EdgeS003G016082P01AtanReduced := by simpa only [hBridge9, hBridge1] using N3.le hInt10 hInt11 hInt12
  have hBridge14 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hBridge15 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (3 : Int) * 1 * (8 : Int) = (3 : Int) * 1 * (8 : Int) := rfl
  have hBridge21 : ((3 : Rat) / (8 : Rat)) = N3.frac (3) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge14 hBridge15).trans (N3.div hInt16 hInt19 hInt17 hInt18 hInt20)
  have hInt22 : 0 < (11290219974667522001 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 11290219974667522000 rfl
  have hInt23 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt24 : (1596046271875000000 : Int) * 8 < (3 : Int) * 11290219974667522001 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 21102289749002566002 rfl
  have hBridge25 : q11EdgeS003G016082P01AtanReduced < ((3 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge21] using N3.lt hInt22 hInt23 hInt24
  simp only [atIdx, if_neg (not_lt_of_ge hBridge13), if_pos hBridge25, q11EdgeS003G016082P01AtanIndex]
theorem q11EdgeS003G016082P01AtanRatio_exact : (q11EdgeS003G016082P01AtanReduced - (q11EdgeS003G016082P01AtanIndex : Rat) / 4) / (1 + q11EdgeS003G016082P01AtanReduced * ((q11EdgeS003G016082P01AtanIndex : Rat) / 4)) = q11EdgeS003G016082P01AtanRatio := by
  have hBridge1 : q11EdgeS003G016082P01AtanReduced = N3.frac (1596046271875000000) (11290219974667522001) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (q11EdgeS003G016082P01AtanIndex : Rat) = (1 : Rat) := by simp only [q11EdgeS003G016082P01AtanIndex, Nat.cast_one]
  have hBridge4 : (q11EdgeS003G016082P01AtanIndex : Rat) = N3.frac (1) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) * 1 * (4 : Int) = (1 : Int) * 1 * (4 : Int) := rfl
  have hBridge11 : ((q11EdgeS003G016082P01AtanIndex : Rat) / (4 : Rat)) = N3.frac (1) (4) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (11290219974667522001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (45160879898670088004 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : ((1596046271875000000 : Int) * 4 - (1 : Int) * 11290219974667522001) * (45160879898670088004 : Int) = (-4906034887167522001 : Int) * 11290219974667522001 * 4 := rfl
  have hBridge16 : (q11EdgeS003G016082P01AtanReduced - ((q11EdgeS003G016082P01AtanIndex : Rat) / (4 : Rat))) = N3.frac (-4906034887167522001) (45160879898670088004) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (11290219974667522001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11290219974667522001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1596046271875000000 : Int) * (1 : Int) * (11290219974667522001 : Int) = (399011567968750000 : Int) * 11290219974667522001 * 4 := rfl
  have hBridge22 : (q11EdgeS003G016082P01AtanReduced * ((q11EdgeS003G016082P01AtanIndex : Rat) / (4 : Rat))) = N3.frac (399011567968750000) (11290219974667522001) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (11290219974667522001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (11290219974667522001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : ((1 : Int) * 11290219974667522001 + (399011567968750000 : Int) * 1) * (11290219974667522001 : Int) = (11689231542636272001 : Int) * 1 * 11290219974667522001 := rfl
  have hBridge27 : ((1 : Rat) + (q11EdgeS003G016082P01AtanReduced * ((q11EdgeS003G016082P01AtanIndex : Rat) / (4 : Rat)))) = N3.frac (11689231542636272001) (11290219974667522001) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (45160879898670088004 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (11290219974667522001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (46756926170545088004 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11689231542636272001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (-4906034887167522001 : Int) * 11290219974667522001 * (46756926170545088004 : Int) = (-4906034887167522001 : Int) * 45160879898670088004 * (11689231542636272001 : Int) := rfl
  have hBridge33 : ((q11EdgeS003G016082P01AtanReduced - ((q11EdgeS003G016082P01AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS003G016082P01AtanReduced * ((q11EdgeS003G016082P01AtanIndex : Rat) / (4 : Rat))))) = N3.frac (-4906034887167522001) (46756926170545088004) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS003G016082P01AtanRatio = N3.frac (-4906034887167522001) (46756926170545088004) := rfl
  have hInt35 : (46756926170545088004 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (46756926170545088004 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (-4906034887167522001 : Int) * 46756926170545088004 = (-4906034887167522001 : Int) * 46756926170545088004 := rfl
  have hBridge38 : ((q11EdgeS003G016082P01AtanReduced - ((q11EdgeS003G016082P01AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS003G016082P01AtanReduced * ((q11EdgeS003G016082P01AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS003G016082P01AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS003G016082P01AtanDown_exact : rdn q11EdgeS003G016082P01AtanRatio = q11EdgeS003G016082P01AtanDown := by
  have hBridge1 : q11EdgeS003G016082P01AtanRatio = N3.frac (-4906034887167522001) (46756926170545088004) := rfl
  have hInt2 : 0 < (46756926170545088004 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : (-115367772147 : Int) * 46756926170545088004 ≤ (-4906034887167522001 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 22140366315732324812 rfl
  have hInt4 : (-4906034887167522001 : Int) * 1099511627776 < ((-115367772147 : Int)+1) * 46756926170545088004 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 24616559854812763191 rfl
  have hBridge5 : (rdn q11EdgeS003G016082P01AtanRatio) = N3.frac (-115367772147) 1099511627776 := root129_rdn_cert (-115367772147 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS003G016082P01AtanDown = N3.frac (-115367772147) (1099511627776) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (-115367772147 : Int) * 1099511627776 = (-115367772147 : Int) * 1099511627776 := rfl
  have hBridge10 : (rdn q11EdgeS003G016082P01AtanRatio) = q11EdgeS003G016082P01AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS003G016082P01AtanUp_exact : rup q11EdgeS003G016082P01AtanRatio = q11EdgeS003G016082P01AtanUp := by
  have hBridge1 : q11EdgeS003G016082P01AtanRatio = N3.frac (-4906034887167522001) (46756926170545088004) := rfl
  have hInt2 : 0 < (46756926170545088004 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : ((-115367772146 : Int)-1) * 46756926170545088004 < (-4906034887167522001 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 22140366315732324811 rfl
  have hInt4 : (-4906034887167522001 : Int) * 1099511627776 ≤ (-115367772146 : Int) * 46756926170545088004 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 24616559854812763192 rfl
  have hBridge5 : (rup q11EdgeS003G016082P01AtanRatio) = N3.frac (-115367772146) 1099511627776 := root129_rup_cert (-115367772146 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS003G016082P01AtanUp = N3.frac (-57683886073) (549755813888) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (-115367772146 : Int) * 549755813888 = (-57683886073 : Int) * 1099511627776 := rfl
  have hBridge10 : (rup q11EdgeS003G016082P01AtanRatio) = q11EdgeS003G016082P01AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS003G016082P01AtanH0 : Rat := ((990541676653566737817078485930736165386343102668804976763290992296604651735587277765236030652215662259662571348230739678597 : Rat) / (385 * 2 ^ 400))
def q11EdgeS003G016082P01AtanH1 : Rat := ((816965112804491658695105512292638509583201182391338120323170062817271499778416615091949859576061321 : Rat) / (1155 * 2 ^ 320))
def q11EdgeS003G016082P01AtanH2 : Rat := ((134986432743866275279822985357544778255544265750789228564371233754939339957 : Rat) / (385 * 2 ^ 240))
def q11EdgeS003G016082P01AtanH3 : Rat := ((15940095162182853935021770080935913984652177378551 : Rat) / (77 * 2 ^ 160))
def q11EdgeS003G016082P01AtanH4 : Rat := ((13178396510109461940861455 : Rat) / (99 * 2 ^ 80))
def q11EdgeS003G016082P01AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS003G016082P01AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS003G016082P01AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS003G016082P01AtanP1 : Rat := ((13309722850162108989609 : Rat) / (1 * 2 ^ 80))
def q11EdgeS003G016082P01AtanP2 : Rat := ((177148722348127373946404919055812050869972881 : Rat) / (1 * 2 ^ 160))
def q11EdgeS003G016082P01AtanP3 : Rat := ((2357800397713893964115340433053228291115565554971568263176140793529 : Rat) / (1 * 2 ^ 240))
def q11EdgeS003G016082P01AtanP4 : Rat := ((31381669829573922896836124301321149393666618202866371256299338972315718622884913675440161 : Rat) / (1 * 2 ^ 320))
def q11EdgeS003G016082P01AtanP5 : Rat := ((417681328006922898132473424186514961726486936168946315467209153191729003386438566035188012929993641058050287049 : Rat) / (1 * 2 ^ 400))
def q11EdgeS003G016082P01AtanP6 : Rat := ((5559222715459796553523751445686422147784819027762758338832708056487658591975196448674491895053346968661459778787849919399025808273841 : Rat) / (1 * 2 ^ 480))
theorem q11EdgeS003G016082P01AtanH6_exact : hsum (-q11EdgeS003G016082P01AtanDown ^ 2) 6 0 = q11EdgeS003G016082P01AtanH6 := by
  have hBridge1 : q11EdgeS003G016082P01AtanDown = N3.frac (-115367772147) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-115367772147 : Int) * (-115367772147 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (13309722850162108989609 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS003G016082P01AtanDown * q11EdgeS003G016082P01AtanDown) = N3.frac (13309722850162108989609) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G016082P01AtanDown ^ 2) = (q11EdgeS003G016082P01AtanDown * q11EdgeS003G016082P01AtanDown) := pow_two q11EdgeS003G016082P01AtanDown
  have hBridge8 : (q11EdgeS003G016082P01AtanDown ^ 2) = N3.frac (13309722850162108989609) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G016082P01AtanDown ^ 2)) = N3.frac (-13309722850162108989609) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (13309722850162108989609) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G016082P01AtanH6 = N3.frac (0) (1) := rfl
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge15 : (0 : Rat) = q11EdgeS003G016082P01AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS003G016082P01AtanH5_exact : hsum (-q11EdgeS003G016082P01AtanDown ^ 2) 5 1 = q11EdgeS003G016082P01AtanH5 := by
  have hBridge1 : q11EdgeS003G016082P01AtanDown = N3.frac (-115367772147) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-115367772147 : Int) * (-115367772147 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (13309722850162108989609 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS003G016082P01AtanDown * q11EdgeS003G016082P01AtanDown) = N3.frac (13309722850162108989609) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G016082P01AtanDown ^ 2) = (q11EdgeS003G016082P01AtanDown * q11EdgeS003G016082P01AtanDown) := pow_two q11EdgeS003G016082P01AtanDown
  have hBridge8 : (q11EdgeS003G016082P01AtanDown ^ 2) = N3.frac (13309722850162108989609) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G016082P01AtanDown ^ 2)) = N3.frac (-13309722850162108989609) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (13309722850162108989609) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G016082P01AtanH5 = N3.frac (1) (11) := rfl
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G016082P01AtanH6 = N3.frac (0) (1) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (-13309722850162108989609 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS003G016082P01AtanDown ^ 2)) * q11EdgeS003G016082P01AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS003G016082P01AtanDown ^ 2)) * q11EdgeS003G016082P01AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS003G016082P01AtanDown ^ 2)) * q11EdgeS003G016082P01AtanH6)) = q11EdgeS003G016082P01AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G016082P01AtanDown ^ 2) 5 0 q11EdgeS003G016082P01AtanH6 q11EdgeS003G016082P01AtanH5 q11EdgeS003G016082P01AtanH6_exact hBridge33
private theorem root158SharedFracBridge_2044788a3357b37e : q11EdgeS003G016082P01AtanH4 = N3.frac (13178396510109461940861455) (((99 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS003G016082P01AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G016082P01AtanH4_exact : hsum (-q11EdgeS003G016082P01AtanDown ^ 2) 4 2 = q11EdgeS003G016082P01AtanH4 := by
  have hBridge1 : q11EdgeS003G016082P01AtanDown = N3.frac (-115367772147) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-115367772147 : Int) * (-115367772147 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (13309722850162108989609 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS003G016082P01AtanDown * q11EdgeS003G016082P01AtanDown) = N3.frac (13309722850162108989609) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G016082P01AtanDown ^ 2) = (q11EdgeS003G016082P01AtanDown * q11EdgeS003G016082P01AtanDown) := pow_two q11EdgeS003G016082P01AtanDown
  have hBridge8 : (q11EdgeS003G016082P01AtanDown ^ 2) = N3.frac (13309722850162108989609) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G016082P01AtanDown ^ 2)) = N3.frac (-13309722850162108989609) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (13309722850162108989609) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G016082P01AtanH4 = N3.frac (13178396510109461940861455) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_2044788a3357b37e
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G016082P01AtanH5 = N3.frac (1) (11) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-13309722850162108989609 : Int) * (1 : Int) * (((11 * 2 ^ 80 : Nat) : Int) : Int) = (-13309722850162108989609 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS003G016082P01AtanDown ^ 2)) * q11EdgeS003G016082P01AtanH5) = N3.frac (-13309722850162108989609) (((11 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 80 : Nat) : Int) + (-13309722850162108989609 : Int) * 9) * (((99 * 2 ^ 80 : Nat) : Int) : Int) = (13178396510109461940861455 : Int) * 9 * ((11 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS003G016082P01AtanDown ^ 2)) * q11EdgeS003G016082P01AtanH5)) = N3.frac (13178396510109461940861455) (((99 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (13178396510109461940861455 : Int) * ((99 * 2 ^ 80 : Nat) : Int) = (13178396510109461940861455 : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS003G016082P01AtanDown ^ 2)) * q11EdgeS003G016082P01AtanH5)) = q11EdgeS003G016082P01AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G016082P01AtanDown ^ 2) 4 1 q11EdgeS003G016082P01AtanH5 q11EdgeS003G016082P01AtanH4 q11EdgeS003G016082P01AtanH5_exact hBridge33
private theorem root158SharedFracBridge_d837a851f29984aa : q11EdgeS003G016082P01AtanH3 = N3.frac (15940095162182853935021770080935913984652177378551) (((77 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS003G016082P01AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G016082P01AtanH3_exact : hsum (-q11EdgeS003G016082P01AtanDown ^ 2) 3 3 = q11EdgeS003G016082P01AtanH3 := by
  have hBridge1 : q11EdgeS003G016082P01AtanDown = N3.frac (-115367772147) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-115367772147 : Int) * (-115367772147 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (13309722850162108989609 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS003G016082P01AtanDown * q11EdgeS003G016082P01AtanDown) = N3.frac (13309722850162108989609) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G016082P01AtanDown ^ 2) = (q11EdgeS003G016082P01AtanDown * q11EdgeS003G016082P01AtanDown) := pow_two q11EdgeS003G016082P01AtanDown
  have hBridge8 : (q11EdgeS003G016082P01AtanDown ^ 2) = N3.frac (13309722850162108989609) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G016082P01AtanDown ^ 2)) = N3.frac (-13309722850162108989609) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (13309722850162108989609) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G016082P01AtanH3 = N3.frac (15940095162182853935021770080935913984652177378551) (((77 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_d837a851f29984aa
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G016082P01AtanH4 = N3.frac (13178396510109461940861455) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_2044788a3357b37e
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((11 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-13309722850162108989609 : Int) * (13178396510109461940861455 : Int) * (((11 * 2 ^ 160 : Nat) : Int) : Int) = (-19488978351011166459823296991885604509011513455 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS003G016082P01AtanDown ^ 2)) * q11EdgeS003G016082P01AtanH4) = N3.frac (-19488978351011166459823296991885604509011513455) (((11 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((77 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 160 : Nat) : Int) + (-19488978351011166459823296991885604509011513455 : Int) * 7) * (((77 * 2 ^ 160 : Nat) : Int) : Int) = (15940095162182853935021770080935913984652177378551 : Int) * 7 * ((11 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS003G016082P01AtanDown ^ 2)) * q11EdgeS003G016082P01AtanH4)) = N3.frac (15940095162182853935021770080935913984652177378551) (((77 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((77 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt31 : (((77 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt32 : (15940095162182853935021770080935913984652177378551 : Int) * ((77 * 2 ^ 160 : Nat) : Int) = (15940095162182853935021770080935913984652177378551 : Int) * ((77 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS003G016082P01AtanDown ^ 2)) * q11EdgeS003G016082P01AtanH4)) = q11EdgeS003G016082P01AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G016082P01AtanDown ^ 2) 3 2 q11EdgeS003G016082P01AtanH4 q11EdgeS003G016082P01AtanH3 q11EdgeS003G016082P01AtanH4_exact hBridge33
private theorem root158SharedFracBridge_c9368907c422ac78 : q11EdgeS003G016082P01AtanH2 = N3.frac (134986432743866275279822985357544778255544265750789228564371233754939339957) (((385 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS003G016082P01AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G016082P01AtanH2_exact : hsum (-q11EdgeS003G016082P01AtanDown ^ 2) 2 4 = q11EdgeS003G016082P01AtanH2 := by
  have hBridge1 : q11EdgeS003G016082P01AtanDown = N3.frac (-115367772147) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-115367772147 : Int) * (-115367772147 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (13309722850162108989609 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS003G016082P01AtanDown * q11EdgeS003G016082P01AtanDown) = N3.frac (13309722850162108989609) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G016082P01AtanDown ^ 2) = (q11EdgeS003G016082P01AtanDown * q11EdgeS003G016082P01AtanDown) := pow_two q11EdgeS003G016082P01AtanDown
  have hBridge8 : (q11EdgeS003G016082P01AtanDown ^ 2) = N3.frac (13309722850162108989609) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G016082P01AtanDown ^ 2)) = N3.frac (-13309722850162108989609) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (13309722850162108989609) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G016082P01AtanH2 = N3.frac (134986432743866275279822985357544778255544265750789228564371233754939339957) (((385 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_c9368907c422ac78
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G016082P01AtanH3 = N3.frac (15940095162182853935021770080935913984652177378551) (((77 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_d837a851f29984aa
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((77 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt22 : (((77 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt23 : (-13309722850162108989609 : Int) * (15940095162182853935021770080935913984652177378551 : Int) * (((77 * 2 ^ 240 : Nat) : Int) : Int) = (-212158248813863619618184439931989492634398861726686242198488748918476559 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((77 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS003G016082P01AtanDown ^ 2)) * q11EdgeS003G016082P01AtanH3) = N3.frac (-212158248813863619618184439931989492634398861726686242198488748918476559) (((77 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((77 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt27 : (((385 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt28 : ((1 : Int) * ((77 * 2 ^ 240 : Nat) : Int) + (-212158248813863619618184439931989492634398861726686242198488748918476559 : Int) * 5) * (((385 * 2 ^ 240 : Nat) : Int) : Int) = (134986432743866275279822985357544778255544265750789228564371233754939339957 : Int) * 5 * ((77 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS003G016082P01AtanDown ^ 2)) * q11EdgeS003G016082P01AtanH3)) = N3.frac (134986432743866275279822985357544778255544265750789228564371233754939339957) (((385 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((385 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt31 : (((385 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt32 : (134986432743866275279822985357544778255544265750789228564371233754939339957 : Int) * ((385 * 2 ^ 240 : Nat) : Int) = (134986432743866275279822985357544778255544265750789228564371233754939339957 : Int) * ((385 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS003G016082P01AtanDown ^ 2)) * q11EdgeS003G016082P01AtanH3)) = q11EdgeS003G016082P01AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G016082P01AtanDown ^ 2) 2 3 q11EdgeS003G016082P01AtanH3 q11EdgeS003G016082P01AtanH2 q11EdgeS003G016082P01AtanH3_exact hBridge33
private theorem root158SharedFracBridge_bc73fe0a78567293 : q11EdgeS003G016082P01AtanH1 = N3.frac (816965112804491658695105512292638509583201182391338120323170062817271499778416615091949859576061321) (((1155 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS003G016082P01AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G016082P01AtanH1_exact : hsum (-q11EdgeS003G016082P01AtanDown ^ 2) 1 5 = q11EdgeS003G016082P01AtanH1 := by
  have hBridge1 : q11EdgeS003G016082P01AtanDown = N3.frac (-115367772147) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-115367772147 : Int) * (-115367772147 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (13309722850162108989609 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS003G016082P01AtanDown * q11EdgeS003G016082P01AtanDown) = N3.frac (13309722850162108989609) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G016082P01AtanDown ^ 2) = (q11EdgeS003G016082P01AtanDown * q11EdgeS003G016082P01AtanDown) := pow_two q11EdgeS003G016082P01AtanDown
  have hBridge8 : (q11EdgeS003G016082P01AtanDown ^ 2) = N3.frac (13309722850162108989609) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G016082P01AtanDown ^ 2)) = N3.frac (-13309722850162108989609) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (13309722850162108989609) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G016082P01AtanH1 = N3.frac (816965112804491658695105512292638509583201182391338120323170062817271499778416615091949859576061321) (((1155 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_bc73fe0a78567293
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G016082P01AtanH2 = N3.frac (134986432743866275279822985357544778255544265750789228564371233754939339957) (((385 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_c9368907c422ac78
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((385 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt22 : (((385 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt23 : (-13309722850162108989609 : Int) * (134986432743866275279822985357544778255544265750789228564371233754939339957 : Int) * (((385 * 2 ^ 320 : Nat) : Int) : Int) = (-1796632008352907675659281527546351512946686238657732035480318731427698215709998888963514631506813 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((385 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS003G016082P01AtanDown ^ 2)) * q11EdgeS003G016082P01AtanH2) = N3.frac (-1796632008352907675659281527546351512946686238657732035480318731427698215709998888963514631506813) (((385 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((385 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt27 : (((1155 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt28 : ((1 : Int) * ((385 * 2 ^ 320 : Nat) : Int) + (-1796632008352907675659281527546351512946686238657732035480318731427698215709998888963514631506813 : Int) * 3) * (((1155 * 2 ^ 320 : Nat) : Int) : Int) = (816965112804491658695105512292638509583201182391338120323170062817271499778416615091949859576061321 : Int) * 3 * ((385 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS003G016082P01AtanDown ^ 2)) * q11EdgeS003G016082P01AtanH2)) = N3.frac (816965112804491658695105512292638509583201182391338120323170062817271499778416615091949859576061321) (((1155 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((1155 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt31 : (((1155 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt32 : (816965112804491658695105512292638509583201182391338120323170062817271499778416615091949859576061321 : Int) * ((1155 * 2 ^ 320 : Nat) : Int) = (816965112804491658695105512292638509583201182391338120323170062817271499778416615091949859576061321 : Int) * ((1155 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS003G016082P01AtanDown ^ 2)) * q11EdgeS003G016082P01AtanH2)) = q11EdgeS003G016082P01AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G016082P01AtanDown ^ 2) 1 4 q11EdgeS003G016082P01AtanH2 q11EdgeS003G016082P01AtanH1 q11EdgeS003G016082P01AtanH2_exact hBridge33
private theorem root158SharedFracBridge_4a34f53334d5f622 : q11EdgeS003G016082P01AtanH0 = N3.frac (990541676653566737817078485930736165386343102668804976763290992296604651735587277765236030652215662259662571348230739678597) (((385 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS003G016082P01AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G016082P01AtanH0_exact : hsum (-q11EdgeS003G016082P01AtanDown ^ 2) 0 6 = q11EdgeS003G016082P01AtanH0 := by
  have hBridge1 : q11EdgeS003G016082P01AtanDown = N3.frac (-115367772147) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-115367772147 : Int) * (-115367772147 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (13309722850162108989609 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS003G016082P01AtanDown * q11EdgeS003G016082P01AtanDown) = N3.frac (13309722850162108989609) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G016082P01AtanDown ^ 2) = (q11EdgeS003G016082P01AtanDown * q11EdgeS003G016082P01AtanDown) := pow_two q11EdgeS003G016082P01AtanDown
  have hBridge8 : (q11EdgeS003G016082P01AtanDown ^ 2) = N3.frac (13309722850162108989609) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G016082P01AtanDown ^ 2)) = N3.frac (-13309722850162108989609) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (13309722850162108989609) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G016082P01AtanH0 = N3.frac (990541676653566737817078485930736165386343102668804976763290992296604651735587277765236030652215662259662571348230739678597) (((385 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_4a34f53334d5f622
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G016082P01AtanH1 = N3.frac (816965112804491658695105512292638509583201182391338120323170062817271499778416615091949859576061321) (((1155 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_bc73fe0a78567293
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((1155 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt22 : (((385 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt23 : (-13309722850162108989609 : Int) * (816965112804491658695105512292638509583201182391338120323170062817271499778416615091949859576061321 : Int) * (((385 * 2 ^ 400 : Nat) : Int) : Int) = (-3624526409893069200450395290423406230593627570446075676512859971544682740896582167177430360637402843160149861277045271163 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((1155 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS003G016082P01AtanDown ^ 2)) * q11EdgeS003G016082P01AtanH1) = N3.frac (-3624526409893069200450395290423406230593627570446075676512859971544682740896582167177430360637402843160149861277045271163) (((385 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((385 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt27 : (((385 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt28 : ((1 : Int) * ((385 * 2 ^ 400 : Nat) : Int) + (-3624526409893069200450395290423406230593627570446075676512859971544682740896582167177430360637402843160149861277045271163 : Int) * 1) * (((385 * 2 ^ 400 : Nat) : Int) : Int) = (990541676653566737817078485930736165386343102668804976763290992296604651735587277765236030652215662259662571348230739678597 : Int) * 1 * ((385 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS003G016082P01AtanDown ^ 2)) * q11EdgeS003G016082P01AtanH1)) = N3.frac (990541676653566737817078485930736165386343102668804976763290992296604651735587277765236030652215662259662571348230739678597) (((385 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((385 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt31 : (((385 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt32 : (990541676653566737817078485930736165386343102668804976763290992296604651735587277765236030652215662259662571348230739678597 : Int) * ((385 * 2 ^ 400 : Nat) : Int) = (990541676653566737817078485930736165386343102668804976763290992296604651735587277765236030652215662259662571348230739678597 : Int) * ((385 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS003G016082P01AtanDown ^ 2)) * q11EdgeS003G016082P01AtanH1)) = q11EdgeS003G016082P01AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G016082P01AtanDown ^ 2) 0 5 q11EdgeS003G016082P01AtanH1 q11EdgeS003G016082P01AtanH0 q11EdgeS003G016082P01AtanH1_exact hBridge33
theorem q11EdgeS003G016082P01AtanP0_exact : (q11EdgeS003G016082P01AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS003G016082P01AtanP0 := by
  have hBridge1 : q11EdgeS003G016082P01AtanP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS003G016082P01AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_51ee959dc0840293 : q11EdgeS003G016082P01AtanP1 = N3.frac (13309722850162108989609) (((1 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS003G016082P01AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G016082P01AtanP1_exact : (q11EdgeS003G016082P01AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS003G016082P01AtanP1 := by
  have hBridge1 : q11EdgeS003G016082P01AtanP1 = N3.frac (13309722850162108989609) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_51ee959dc0840293
  have hBridge2 : q11EdgeS003G016082P01AtanP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS003G016082P01AtanDown = N3.frac (-115367772147) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-115367772147 : Int) * (-115367772147 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (13309722850162108989609 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS003G016082P01AtanDown * q11EdgeS003G016082P01AtanDown) = N3.frac (13309722850162108989609) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G016082P01AtanDown ^ 2) = (q11EdgeS003G016082P01AtanDown * q11EdgeS003G016082P01AtanDown) := pow_two q11EdgeS003G016082P01AtanDown
  have hBridge10 : (q11EdgeS003G016082P01AtanDown ^ 2) = N3.frac (13309722850162108989609) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (13309722850162108989609 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (13309722850162108989609 : Int) * 1 * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G016082P01AtanP0 * (q11EdgeS003G016082P01AtanDown ^ 2)) = N3.frac (13309722850162108989609) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (13309722850162108989609 : Int) * ((1 * 2 ^ 80 : Nat) : Int) = (13309722850162108989609 : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G016082P01AtanP0 * (q11EdgeS003G016082P01AtanDown ^ 2)) = q11EdgeS003G016082P01AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G016082P01AtanDown ^ 2) 0 q11EdgeS003G016082P01AtanP0 q11EdgeS003G016082P01AtanP1 q11EdgeS003G016082P01AtanP0_exact hBridge19
private theorem root158SharedFracBridge_49038560d9039c43 : q11EdgeS003G016082P01AtanP2 = N3.frac (177148722348127373946404919055812050869972881) (((1 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS003G016082P01AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G016082P01AtanP2_exact : (q11EdgeS003G016082P01AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS003G016082P01AtanP2 := by
  have hBridge1 : q11EdgeS003G016082P01AtanP2 = N3.frac (177148722348127373946404919055812050869972881) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_49038560d9039c43
  have hBridge2 : q11EdgeS003G016082P01AtanP1 = N3.frac (13309722850162108989609) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_51ee959dc0840293
  have hBridge3 : q11EdgeS003G016082P01AtanDown = N3.frac (-115367772147) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-115367772147 : Int) * (-115367772147 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (13309722850162108989609 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS003G016082P01AtanDown * q11EdgeS003G016082P01AtanDown) = N3.frac (13309722850162108989609) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G016082P01AtanDown ^ 2) = (q11EdgeS003G016082P01AtanDown * q11EdgeS003G016082P01AtanDown) := pow_two q11EdgeS003G016082P01AtanDown
  have hBridge10 : (q11EdgeS003G016082P01AtanDown ^ 2) = N3.frac (13309722850162108989609) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (13309722850162108989609 : Int) * (13309722850162108989609 : Int) * (((1 * 2 ^ 160 : Nat) : Int) : Int) = (177148722348127373946404919055812050869972881 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G016082P01AtanP1 * (q11EdgeS003G016082P01AtanDown ^ 2)) = N3.frac (177148722348127373946404919055812050869972881) (((1 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (177148722348127373946404919055812050869972881 : Int) * ((1 * 2 ^ 160 : Nat) : Int) = (177148722348127373946404919055812050869972881 : Int) * ((1 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G016082P01AtanP1 * (q11EdgeS003G016082P01AtanDown ^ 2)) = q11EdgeS003G016082P01AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G016082P01AtanDown ^ 2) 1 q11EdgeS003G016082P01AtanP1 q11EdgeS003G016082P01AtanP2 q11EdgeS003G016082P01AtanP1_exact hBridge19
private theorem root158SharedFracBridge_38f34b7e5e52e8f6 : q11EdgeS003G016082P01AtanP3 = N3.frac (2357800397713893964115340433053228291115565554971568263176140793529) (((1 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS003G016082P01AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G016082P01AtanP3_exact : (q11EdgeS003G016082P01AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS003G016082P01AtanP3 := by
  have hBridge1 : q11EdgeS003G016082P01AtanP3 = N3.frac (2357800397713893964115340433053228291115565554971568263176140793529) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_38f34b7e5e52e8f6
  have hBridge2 : q11EdgeS003G016082P01AtanP2 = N3.frac (177148722348127373946404919055812050869972881) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_49038560d9039c43
  have hBridge3 : q11EdgeS003G016082P01AtanDown = N3.frac (-115367772147) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-115367772147 : Int) * (-115367772147 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (13309722850162108989609 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS003G016082P01AtanDown * q11EdgeS003G016082P01AtanDown) = N3.frac (13309722850162108989609) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G016082P01AtanDown ^ 2) = (q11EdgeS003G016082P01AtanDown * q11EdgeS003G016082P01AtanDown) := pow_two q11EdgeS003G016082P01AtanDown
  have hBridge10 : (q11EdgeS003G016082P01AtanDown ^ 2) = N3.frac (13309722850162108989609) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (177148722348127373946404919055812050869972881 : Int) * (13309722850162108989609 : Int) * (((1 * 2 ^ 240 : Nat) : Int) : Int) = (2357800397713893964115340433053228291115565554971568263176140793529 : Int) * ((1 * 2 ^ 160 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G016082P01AtanP2 * (q11EdgeS003G016082P01AtanDown ^ 2)) = N3.frac (2357800397713893964115340433053228291115565554971568263176140793529) (((1 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (2357800397713893964115340433053228291115565554971568263176140793529 : Int) * ((1 * 2 ^ 240 : Nat) : Int) = (2357800397713893964115340433053228291115565554971568263176140793529 : Int) * ((1 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G016082P01AtanP2 * (q11EdgeS003G016082P01AtanDown ^ 2)) = q11EdgeS003G016082P01AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G016082P01AtanDown ^ 2) 2 q11EdgeS003G016082P01AtanP2 q11EdgeS003G016082P01AtanP3 q11EdgeS003G016082P01AtanP2_exact hBridge19
private theorem root158SharedFracBridge_f30f998100c54b26 : q11EdgeS003G016082P01AtanP4 = N3.frac (31381669829573922896836124301321149393666618202866371256299338972315718622884913675440161) (((1 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS003G016082P01AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G016082P01AtanP4_exact : (q11EdgeS003G016082P01AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS003G016082P01AtanP4 := by
  have hBridge1 : q11EdgeS003G016082P01AtanP4 = N3.frac (31381669829573922896836124301321149393666618202866371256299338972315718622884913675440161) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_f30f998100c54b26
  have hBridge2 : q11EdgeS003G016082P01AtanP3 = N3.frac (2357800397713893964115340433053228291115565554971568263176140793529) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_38f34b7e5e52e8f6
  have hBridge3 : q11EdgeS003G016082P01AtanDown = N3.frac (-115367772147) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-115367772147 : Int) * (-115367772147 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (13309722850162108989609 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS003G016082P01AtanDown * q11EdgeS003G016082P01AtanDown) = N3.frac (13309722850162108989609) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G016082P01AtanDown ^ 2) = (q11EdgeS003G016082P01AtanDown * q11EdgeS003G016082P01AtanDown) := pow_two q11EdgeS003G016082P01AtanDown
  have hBridge10 : (q11EdgeS003G016082P01AtanDown ^ 2) = N3.frac (13309722850162108989609) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (2357800397713893964115340433053228291115565554971568263176140793529 : Int) * (13309722850162108989609 : Int) * (((1 * 2 ^ 320 : Nat) : Int) : Int) = (31381669829573922896836124301321149393666618202866371256299338972315718622884913675440161 : Int) * ((1 * 2 ^ 240 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G016082P01AtanP3 * (q11EdgeS003G016082P01AtanDown ^ 2)) = N3.frac (31381669829573922896836124301321149393666618202866371256299338972315718622884913675440161) (((1 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (31381669829573922896836124301321149393666618202866371256299338972315718622884913675440161 : Int) * ((1 * 2 ^ 320 : Nat) : Int) = (31381669829573922896836124301321149393666618202866371256299338972315718622884913675440161 : Int) * ((1 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G016082P01AtanP3 * (q11EdgeS003G016082P01AtanDown ^ 2)) = q11EdgeS003G016082P01AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G016082P01AtanDown ^ 2) 3 q11EdgeS003G016082P01AtanP3 q11EdgeS003G016082P01AtanP4 q11EdgeS003G016082P01AtanP3_exact hBridge19
private theorem root158SharedFracBridge_663f4ea55a8b38e1 : q11EdgeS003G016082P01AtanP5 = N3.frac (417681328006922898132473424186514961726486936168946315467209153191729003386438566035188012929993641058050287049) (((1 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS003G016082P01AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G016082P01AtanP5_exact : (q11EdgeS003G016082P01AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS003G016082P01AtanP5 := by
  have hBridge1 : q11EdgeS003G016082P01AtanP5 = N3.frac (417681328006922898132473424186514961726486936168946315467209153191729003386438566035188012929993641058050287049) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_663f4ea55a8b38e1
  have hBridge2 : q11EdgeS003G016082P01AtanP4 = N3.frac (31381669829573922896836124301321149393666618202866371256299338972315718622884913675440161) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_f30f998100c54b26
  have hBridge3 : q11EdgeS003G016082P01AtanDown = N3.frac (-115367772147) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-115367772147 : Int) * (-115367772147 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (13309722850162108989609 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS003G016082P01AtanDown * q11EdgeS003G016082P01AtanDown) = N3.frac (13309722850162108989609) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G016082P01AtanDown ^ 2) = (q11EdgeS003G016082P01AtanDown * q11EdgeS003G016082P01AtanDown) := pow_two q11EdgeS003G016082P01AtanDown
  have hBridge10 : (q11EdgeS003G016082P01AtanDown ^ 2) = N3.frac (13309722850162108989609) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (31381669829573922896836124301321149393666618202866371256299338972315718622884913675440161 : Int) * (13309722850162108989609 : Int) * (((1 * 2 ^ 400 : Nat) : Int) : Int) = (417681328006922898132473424186514961726486936168946315467209153191729003386438566035188012929993641058050287049 : Int) * ((1 * 2 ^ 320 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G016082P01AtanP4 * (q11EdgeS003G016082P01AtanDown ^ 2)) = N3.frac (417681328006922898132473424186514961726486936168946315467209153191729003386438566035188012929993641058050287049) (((1 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (417681328006922898132473424186514961726486936168946315467209153191729003386438566035188012929993641058050287049 : Int) * ((1 * 2 ^ 400 : Nat) : Int) = (417681328006922898132473424186514961726486936168946315467209153191729003386438566035188012929993641058050287049 : Int) * ((1 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G016082P01AtanP4 * (q11EdgeS003G016082P01AtanDown ^ 2)) = q11EdgeS003G016082P01AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G016082P01AtanDown ^ 2) 4 q11EdgeS003G016082P01AtanP4 q11EdgeS003G016082P01AtanP5 q11EdgeS003G016082P01AtanP4_exact hBridge19
private theorem root158SharedFracBridge_4f62804d5649be7a : q11EdgeS003G016082P01AtanP6 = N3.frac (5559222715459796553523751445686422147784819027762758338832708056487658591975196448674491895053346968661459778787849919399025808273841) (((1 * 2 ^ 480 : Nat) : Int)) := by simp only [q11EdgeS003G016082P01AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G016082P01AtanP6_exact : (q11EdgeS003G016082P01AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS003G016082P01AtanP6 := by
  have hBridge1 : q11EdgeS003G016082P01AtanP6 = N3.frac (5559222715459796553523751445686422147784819027762758338832708056487658591975196448674491895053346968661459778787849919399025808273841) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_4f62804d5649be7a
  have hBridge2 : q11EdgeS003G016082P01AtanP5 = N3.frac (417681328006922898132473424186514961726486936168946315467209153191729003386438566035188012929993641058050287049) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_663f4ea55a8b38e1
  have hBridge3 : q11EdgeS003G016082P01AtanDown = N3.frac (-115367772147) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-115367772147 : Int) * (-115367772147 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (13309722850162108989609 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS003G016082P01AtanDown * q11EdgeS003G016082P01AtanDown) = N3.frac (13309722850162108989609) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G016082P01AtanDown ^ 2) = (q11EdgeS003G016082P01AtanDown * q11EdgeS003G016082P01AtanDown) := pow_two q11EdgeS003G016082P01AtanDown
  have hBridge10 : (q11EdgeS003G016082P01AtanDown ^ 2) = N3.frac (13309722850162108989609) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (417681328006922898132473424186514961726486936168946315467209153191729003386438566035188012929993641058050287049 : Int) * (13309722850162108989609 : Int) * (((1 * 2 ^ 480 : Nat) : Int) : Int) = (5559222715459796553523751445686422147784819027762758338832708056487658591975196448674491895053346968661459778787849919399025808273841 : Int) * ((1 * 2 ^ 400 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G016082P01AtanP5 * (q11EdgeS003G016082P01AtanDown ^ 2)) = N3.frac (5559222715459796553523751445686422147784819027762758338832708056487658591975196448674491895053346968661459778787849919399025808273841) (((1 * 2 ^ 480 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (5559222715459796553523751445686422147784819027762758338832708056487658591975196448674491895053346968661459778787849919399025808273841 : Int) * ((1 * 2 ^ 480 : Nat) : Int) = (5559222715459796553523751445686422147784819027762758338832708056487658591975196448674491895053346968661459778787849919399025808273841 : Int) * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G016082P01AtanP5 * (q11EdgeS003G016082P01AtanDown ^ 2)) = q11EdgeS003G016082P01AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G016082P01AtanDown ^ 2) 5 q11EdgeS003G016082P01AtanP5 q11EdgeS003G016082P01AtanP6 q11EdgeS003G016082P01AtanP5_exact hBridge19
def q11EdgeS003G016082P01AtanSeries : QI := ⟨((-1795974907246216864919044470782244917095307222461624462750916958355918824922556239038058501630314328041956951790437262665924550749807217647957840336061948345987 : Rat) / (5005 * 2 ^ 520)), ((-1795974907230098669967258203498373076844203693094157613157845743488039603754172137146067053295556189378062149642274822175830417298333491003723516541285215912317 : Rat) / (5005 * 2 ^ 520))⟩
def q11EdgeS003G016082P01AtanShifted : QI := ⟨((230078868739640807633380732259276778471420276960700023335192391474568230558700828098463641957252031382455991139457951153076410008899572091722602103243302793988087354280052461 : Rat) / (477313995361328125 * 2 ^ 520)), ((230078868741177958491892140070711099100024016018896017010949297845217231178818339037605401063665243892065996818557322160781669474116026439210063130838375944236799227486861587 : Rat) / (477313995361328125 * 2 ^ 520))⟩
def q11EdgeS003G016082P01AtanPositive : QI := ⟨((2343407017754432811505104374136555396114357407751318044976582071785073563730592955696684148680766684050898094958981910551466021132520873050468133755674395627261525187196028653 : Rat) / (477313995361328125 * 2 ^ 520)), ((2343407017755969962371807441944249811772669154025825105530761124875945333986392403284486482612682594634103484044126856712441374524766546475656160967775546973626191700695251219 : Rat) / (477313995361328125 * 2 ^ 520))⟩
def q11EdgeS003G016082P01AtanValue : QI := ⟨((1572699102385 : Rat) / 1099511627776), ((1572699102387 : Rat) / 1099511627776)⟩
private theorem root158SharedFracBridge_6645bf54be464500 : q11EdgeS003G016082P01AtanSeries.lo = N3.frac (-1795974907246216864919044470782244917095307222461624462750916958355918824922556239038058501630314328041956951790437262665924550749807217647957840336061948345987) (((5005 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS003G016082P01AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_7d9968ffb76b4298 : q11EdgeS003G016082P01AtanSeries.hi = N3.frac (-1795974907230098669967258203498373076844203693094157613157845743488039603754172137146067053295556189378062149642274822175830417298333491003723516541285215912317) (((5005 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS003G016082P01AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G016082P01AtanSeries_exact : atser q11EdgeS003G016082P01AtanRatio = q11EdgeS003G016082P01AtanSeries := by
  refine q11Atser082_exact q11EdgeS003G016082P01AtanRatio q11EdgeS003G016082P01AtanDown q11EdgeS003G016082P01AtanUp q11EdgeS003G016082P01AtanH0 q11EdgeS003G016082P01AtanP6 q11EdgeS003G016082P01AtanSeries
    q11EdgeS003G016082P01AtanDown_exact q11EdgeS003G016082P01AtanUp_exact q11EdgeS003G016082P01AtanH0_exact q11EdgeS003G016082P01AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G016082P01AtanDown = N3.frac (-115367772147) (1099511627776) := rfl
  have hBridge5 : q11EdgeS003G016082P01AtanUp = N3.frac (-57683886073) (549755813888) := rfl
  have hBridge6 : q11EdgeS003G016082P01AtanH0 = N3.frac (990541676653566737817078485930736165386343102668804976763290992296604651735587277765236030652215662259662571348230739678597) (((385 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_4a34f53334d5f622
  have hBridge7 : q11EdgeS003G016082P01AtanP6 = N3.frac (5559222715459796553523751445686422147784819027762758338832708056487658591975196448674491895053346968661459778787849919399025808273841) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_4f62804d5649be7a
  have hInt8 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : (-115367772147 : Int) * 1 < (0 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 115367772146 rfl
  have hBridge11 : q11EdgeS003G016082P01AtanDown < (0 : Rat) := by simpa only [hBridge4, hBridge1] using N3.lt hInt8 hInt9 hInt10
  have hInt12 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((385 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt14 : (((385 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt15 : (-115367772147 : Int) * (990541676653566737817078485930736165386343102668804976763290992296604651735587277765236030652215662259662571348230739678597 : Int) * (((385 * 2 ^ 440 : Nat) : Int) : Int) = (-114276586454276036863338798930072915152264139294259720164006984753132217703171521152451749741959524324277458680406814566821650708637759 : Int) * 1099511627776 * ((385 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS003G016082P01AtanDown * q11EdgeS003G016082P01AtanH0) = N3.frac (-114276586454276036863338798930072915152264139294259720164006984753132217703171521152451749741959524324277458680406814566821650708637759) (((385 * 2 ^ 440 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (-q11EdgeS003G016082P01AtanDown) = N3.frac (115367772147) (1099511627776) := (congrArg (fun a : Rat => -a) hBridge4).trans (N3.neg (-115367772147) (1099511627776))
  have hInt18 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (115367772147 : Int) * (5559222715459796553523751445686422147784819027762758338832708056487658591975196448674491895053346968661459778787849919399025808273841 : Int) * (((1 * 2 ^ 520 : Nat) : Int) : Int) = (641355139551592423125904046738612996357293362380563971206676085011839401556521306566242361119512769490268441339601693353259124622708995868506627 : Int) * 1099511627776 * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge22 : ((-q11EdgeS003G016082P01AtanDown) * q11EdgeS003G016082P01AtanP6) = N3.frac (641355139551592423125904046738612996357293362380563971206676085011839401556521306566242361119512769490268441339601693353259124622708995868506627) (((1 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hBridge23 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt24 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt27 : (13 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (641355139551592423125904046738612996357293362380563971206676085011839401556521306566242361119512769490268441339601693353259124622708995868506627 : Int) * 1 * (((13 * 2 ^ 520 : Nat) : Int) : Int) = (641355139551592423125904046738612996357293362380563971206676085011839401556521306566242361119512769490268441339601693353259124622708995868506627 : Int) * ((1 * 2 ^ 520 : Nat) : Int) * (13 : Int) := rfl
  have hBridge29 : (((-q11EdgeS003G016082P01AtanDown) * q11EdgeS003G016082P01AtanP6) / (13 : Rat)) = N3.frac (641355139551592423125904046738612996357293362380563971206676085011839401556521306566242361119512769490268441339601693353259124622708995868506627) (((13 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge22 hBridge23).trans (N3.div hInt24 hInt27 hInt25 hInt26 hInt28)
  have hInt30 : (((385 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt31 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt32 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt33 : ((-114276586454276036863338798930072915152264139294259720164006984753132217703171521152451749741959524324277458680406814566821650708637759 : Int) * ((13 * 2 ^ 520 : Nat) : Int) - (641355139551592423125904046738612996357293362380563971206676085011839401556521306566242361119512769490268441339601693353259124622708995868506627 : Int) * ((385 * 2 ^ 440 : Nat) : Int)) * (((5005 * 2 ^ 520 : Nat) : Int) : Int) = (-1795974907246216864919044470782244917095307222461624462750916958355918824922556239038058501630314328041956951790437262665924550749807217647957840336061948345987 : Int) * ((385 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge34 : ((q11EdgeS003G016082P01AtanDown * q11EdgeS003G016082P01AtanH0) - (((-q11EdgeS003G016082P01AtanDown) * q11EdgeS003G016082P01AtanP6) / (13 : Rat))) = N3.frac (-1795974907246216864919044470782244917095307222461624462750916958355918824922556239038058501630314328041956951790437262665924550749807217647957840336061948345987) (((5005 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge29).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (((385 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt36 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt37 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt38 : ((-114276586454276036863338798930072915152264139294259720164006984753132217703171521152451749741959524324277458680406814566821650708637759 : Int) * ((13 * 2 ^ 520 : Nat) : Int) + (641355139551592423125904046738612996357293362380563971206676085011839401556521306566242361119512769490268441339601693353259124622708995868506627 : Int) * ((385 * 2 ^ 440 : Nat) : Int)) * (((5005 * 2 ^ 520 : Nat) : Int) : Int) = (-1795974907245723021461589744616437970979318490454429346861883924098089684337097122698859980224258321423894926957929755966093057445925208121998354409243198243197 : Int) * ((385 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge39 : ((q11EdgeS003G016082P01AtanDown * q11EdgeS003G016082P01AtanH0) + (((-q11EdgeS003G016082P01AtanDown) * q11EdgeS003G016082P01AtanP6) / (13 : Rat))) = N3.frac (-1795974907245723021461589744616437970979318490454429346861883924098089684337097122698859980224258321423894926957929755966093057445925208121998354409243198243197) (((5005 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge29).trans (N3.add hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt43 : ((-57683886073 : Int) * 1099511627776 - (-115367772147 : Int) * 549755813888) * (1099511627776 : Int) = (1 : Int) * 549755813888 * 1099511627776 := rfl
  have hBridge44 : (q11EdgeS003G016082P01AtanUp - q11EdgeS003G016082P01AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt46 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt48 : ((-1795974907245723021461589744616437970979318490454429346861883924098089684337097122698859980224258321423894926957929755966093057445925208121998354409243198243197 : Int) * 1099511627776 + (1 : Int) * ((5005 * 2 ^ 520 : Nat) : Int)) * (((5005 * 2 ^ 520 : Nat) : Int) : Int) = (-1795974907230098669967258203498373076844203693094157613157845743488039603754172137146067053295556189378062149642274822175830417298333491003723516541285215912317 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) * 1099511627776 := rfl
  have hBridge49 : (((q11EdgeS003G016082P01AtanDown * q11EdgeS003G016082P01AtanH0) + (((-q11EdgeS003G016082P01AtanDown) * q11EdgeS003G016082P01AtanP6) / (13 : Rat))) + (q11EdgeS003G016082P01AtanUp - q11EdgeS003G016082P01AtanDown)) = N3.frac (-1795974907230098669967258203498373076844203693094157613157845743488039603754172137146067053295556189378062149642274822175830417298333491003723516541285215912317) (((5005 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge39 hBridge44).trans (N3.add hInt45 hInt46 hInt47 hInt48)
  have hInt50 : (2 : Nat) * 6 + 1 = 13 := rfl
  have hBridge51 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt50
  have hBridge52 : q11EdgeS003G016082P01AtanSeries.lo = N3.frac (-1795974907246216864919044470782244917095307222461624462750916958355918824922556239038058501630314328041956951790437262665924550749807217647957840336061948345987) (((5005 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_6645bf54be464500
  have hBridge53 : q11EdgeS003G016082P01AtanSeries.hi = N3.frac (-1795974907230098669967258203498373076844203693094157613157845743488039603754172137146067053295556189378062149642274822175830417298333491003723516541285215912317) (((5005 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_7d9968ffb76b4298
  have hInt54 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt55 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt56 : (-1795974907246216864919044470782244917095307222461624462750916958355918824922556239038058501630314328041956951790437262665924550749807217647957840336061948345987 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) = (-1795974907246216864919044470782244917095307222461624462750916958355918824922556239038058501630314328041956951790437262665924550749807217647957840336061948345987 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge57 : ((q11EdgeS003G016082P01AtanDown * q11EdgeS003G016082P01AtanH0) - (((-q11EdgeS003G016082P01AtanDown) * q11EdgeS003G016082P01AtanP6) / (13 : Rat))) = q11EdgeS003G016082P01AtanSeries.lo := by simpa only [hBridge34, hBridge52] using N3.eq hInt54 hInt55 hInt56
  have hInt58 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt59 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt60 : (-1795974907230098669967258203498373076844203693094157613157845743488039603754172137146067053295556189378062149642274822175830417298333491003723516541285215912317 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) = (-1795974907230098669967258203498373076844203693094157613157845743488039603754172137146067053295556189378062149642274822175830417298333491003723516541285215912317 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge61 : (((q11EdgeS003G016082P01AtanDown * q11EdgeS003G016082P01AtanH0) + (((-q11EdgeS003G016082P01AtanDown) * q11EdgeS003G016082P01AtanP6) / (13 : Rat))) + (q11EdgeS003G016082P01AtanUp - q11EdgeS003G016082P01AtanDown)) = q11EdgeS003G016082P01AtanSeries.hi := by simpa only [hBridge49, hBridge53] using N3.eq hInt58 hInt59 hInt60
  simp only [q11QIFields082, q11AtserFinish082, abs_of_neg hBridge11, nAtan, hBridge51]
  exact ⟨hBridge57, hBridge61⟩
private theorem root158SharedFracBridge_8f5f7a23a9e2b7ef : q11EdgeS003G016082P01AtanShifted.lo = N3.frac (230078868739640807633380732259276778471420276960700023335192391474568230558700828098463641957252031382455991139457951153076410008899572091722602103243302793988087354280052461) (((477313995361328125 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS003G016082P01AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_bb21c334235c3e65 : q11EdgeS003G016082P01AtanShifted.hi = N3.frac (230078868741177958491892140070711099100024016018896017010949297845217231178818339037605401063665243892065996818557322160781669474116026439210063130838375944236799227486861587) (((477313995361328125 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS003G016082P01AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G016082P01AtanShifted_exact : atanS q11EdgeS003G016082P01AtanReduced = q11EdgeS003G016082P01AtanShifted := by
  refine q11AtanS082_exact q11EdgeS003G016082P01AtanReduced q11EdgeS003G016082P01AtanRatio q11EdgeS003G016082P01AtanIndex q11EdgeS003G016082P01AtanSeries q11EdgeS003G016082P01AtanShifted
    q11EdgeS003G016082P01AtanIndex_exact q11EdgeS003G016082P01AtanRatio_exact q11EdgeS003G016082P01AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt4 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge5 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt4
  have hBridge6 : (atTab 1).lo = N3.frac (244978663126864154172) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge7 : (atTab 1).hi = N3.frac (244978663126864154174) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge8 : q11EdgeS003G016082P01AtanSeries.lo = N3.frac (-1795974907246216864919044470782244917095307222461624462750916958355918824922556239038058501630314328041956951790437262665924550749807217647957840336061948345987) (((5005 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_6645bf54be464500
  have hBridge9 : q11EdgeS003G016082P01AtanSeries.hi = N3.frac (-1795974907230098669967258203498373076844203693094157613157845743488039603754172137146067053295556189378062149642274822175830417298333491003723516541285215912317) (((5005 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_7d9968ffb76b4298
  have hInt10 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt12 : (((477313995361328125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt13 : ((244978663126864154172 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) + (-1795974907246216864919044470782244917095307222461624462750916958355918824922556239038058501630314328041956951790437262665924550749807217647957840336061948345987 : Int) * 1000000000000000000000) * (((477313995361328125 * 2 ^ 520 : Nat) : Int) : Int) = (230078868739640807633380732259276778471420276960700023335192391474568230558700828098463641957252031382455991139457951153076410008899572091722602103243302793988087354280052461 : Int) * 1000000000000000000000 * ((5005 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge14 : ((atTab 1).lo + q11EdgeS003G016082P01AtanSeries.lo) = N3.frac (230078868739640807633380732259276778471420276960700023335192391474568230558700828098463641957252031382455991139457951153076410008899572091722602103243302793988087354280052461) (((477313995361328125 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge6 hBridge8).trans (N3.add hInt10 hInt11 hInt12 hInt13)
  have hInt15 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt17 : (((477313995361328125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt18 : ((244978663126864154174 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) + (-1795974907230098669967258203498373076844203693094157613157845743488039603754172137146067053295556189378062149642274822175830417298333491003723516541285215912317 : Int) * 1000000000000000000000) * (((477313995361328125 * 2 ^ 520 : Nat) : Int) : Int) = (230078868741177958491892140070711099100024016018896017010949297845217231178818339037605401063665243892065996818557322160781669474116026439210063130838375944236799227486861587 : Int) * 1000000000000000000000 * ((5005 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge19 : ((atTab 1).hi + q11EdgeS003G016082P01AtanSeries.hi) = N3.frac (230078868741177958491892140070711099100024016018896017010949297845217231178818339037605401063665243892065996818557322160781669474116026439210063130838375944236799227486861587) (((477313995361328125 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge7 hBridge9).trans (N3.add hInt15 hInt16 hInt17 hInt18)
  have hBridge20 : q11EdgeS003G016082P01AtanShifted.lo = N3.frac (230078868739640807633380732259276778471420276960700023335192391474568230558700828098463641957252031382455991139457951153076410008899572091722602103243302793988087354280052461) (((477313995361328125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_8f5f7a23a9e2b7ef
  have hBridge21 : q11EdgeS003G016082P01AtanShifted.hi = N3.frac (230078868741177958491892140070711099100024016018896017010949297845217231178818339037605401063665243892065996818557322160781669474116026439210063130838375944236799227486861587) (((477313995361328125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_bb21c334235c3e65
  have hInt22 : (((477313995361328125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt23 : (((477313995361328125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt24 : (230078868739640807633380732259276778471420276960700023335192391474568230558700828098463641957252031382455991139457951153076410008899572091722602103243302793988087354280052461 : Int) * ((477313995361328125 * 2 ^ 520 : Nat) : Int) = (230078868739640807633380732259276778471420276960700023335192391474568230558700828098463641957252031382455991139457951153076410008899572091722602103243302793988087354280052461 : Int) * ((477313995361328125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge25 : ((atTab 1).lo + q11EdgeS003G016082P01AtanSeries.lo) = q11EdgeS003G016082P01AtanShifted.lo := by simpa only [hBridge14, hBridge20] using N3.eq hInt22 hInt23 hInt24
  have hInt26 : (((477313995361328125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt27 : (((477313995361328125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt28 : (230078868741177958491892140070711099100024016018896017010949297845217231178818339037605401063665243892065996818557322160781669474116026439210063130838375944236799227486861587 : Int) * ((477313995361328125 * 2 ^ 520 : Nat) : Int) = (230078868741177958491892140070711099100024016018896017010949297845217231178818339037605401063665243892065996818557322160781669474116026439210063130838375944236799227486861587 : Int) * ((477313995361328125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge29 : ((atTab 1).hi + q11EdgeS003G016082P01AtanSeries.hi) = q11EdgeS003G016082P01AtanShifted.hi := by simpa only [hBridge19, hBridge21] using N3.eq hInt26 hInt27 hInt28
  simp only [q11QIFields082, q11EdgeS003G016082P01AtanIndex, add]
  exact ⟨hBridge25, hBridge29⟩
private theorem root158SharedFracBridge_bf779c18d1364729 : q11EdgeS003G016082P01AtanPositive.lo = N3.frac (2343407017754432811505104374136555396114357407751318044976582071785073563730592955696684148680766684050898094958981910551466021132520873050468133755674395627261525187196028653) (((477313995361328125 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS003G016082P01AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_8a028a19f2370d70 : q11EdgeS003G016082P01AtanPositive.hi = N3.frac (2343407017755969962371807441944249811772669154025825105530761124875945333986392403284486482612682594634103484044126856712441374524766546475656160967775546973626191700695251219) (((477313995361328125 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS003G016082P01AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G016082P01AtanPositive_exact : atanP q11EdgeS003G016082P01AtanMagnitude = q11EdgeS003G016082P01AtanPositive := by
  refine q11AtanP082_exact q11EdgeS003G016082P01AtanMagnitude q11EdgeS003G016082P01AtanReduced q11EdgeS003G016082P01AtanShifted q11EdgeS003G016082P01AtanPositive
    q11EdgeS003G016082P01AtanReduced_exact q11EdgeS003G016082P01AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G016082P01AtanMagnitude = N3.frac (11290219974667522001) (1596046271875000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (1596046271875000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1596046271874999999 rfl
  have hInt7 : (1 : Int) * 1596046271875000000 < (11290219974667522001 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 9694173702792522000 rfl
  have hBridge8 : (1 : Rat) < q11EdgeS003G016082P01AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS003G016082P01AtanShifted.lo = N3.frac (230078868739640807633380732259276778471420276960700023335192391474568230558700828098463641957252031382455991139457951153076410008899572091722602103243302793988087354280052461) (((477313995361328125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_8f5f7a23a9e2b7ef
  have hBridge24 : q11EdgeS003G016082P01AtanShifted.hi = N3.frac (230078868741177958491892140070711099100024016018896017010949297845217231178818339037605401063665243892065996818557322160781669474116026439210063130838375944236799227486861587) (((477313995361328125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_bb21c334235c3e65
  have hInt25 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (((477313995361328125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt32 : (((477313995361328125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt33 : ((157079632679489661923 : Int) * ((477313995361328125 * 2 ^ 520 : Nat) : Int) - (230078868741177958491892140070711099100024016018896017010949297845217231178818339037605401063665243892065996818557322160781669474116026439210063130838375944236799227486861587 : Int) * 100000000000000000000) * (((477313995361328125 * 2 ^ 520 : Nat) : Int) : Int) = (2343407017754432811505104374136555396114357407751318044976582071785073563730592955696684148680766684050898094958981910551466021132520873050468133755674395627261525187196028653 : Int) * 100000000000000000000 * ((477313995361328125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS003G016082P01AtanShifted.hi) = N3.frac (2343407017754432811505104374136555396114357407751318044976582071785073563730592955696684148680766684050898094958981910551466021132520873050468133755674395627261525187196028653) (((477313995361328125 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (((477313995361328125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt42 : (((477313995361328125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt43 : ((314159265358979323847 : Int) * ((477313995361328125 * 2 ^ 520 : Nat) : Int) - (230078868739640807633380732259276778471420276960700023335192391474568230558700828098463641957252031382455991139457951153076410008899572091722602103243302793988087354280052461 : Int) * 200000000000000000000) * (((477313995361328125 * 2 ^ 520 : Nat) : Int) : Int) = (2343407017755969962371807441944249811772669154025825105530761124875945333986392403284486482612682594634103484044126856712441374524766546475656160967775546973626191700695251219 : Int) * 200000000000000000000 * ((477313995361328125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS003G016082P01AtanShifted.lo) = N3.frac (2343407017755969962371807441944249811772669154025825105530761124875945333986392403284486482612682594634103484044126856712441374524766546475656160967775546973626191700695251219) (((477313995361328125 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS003G016082P01AtanPositive.lo = N3.frac (2343407017754432811505104374136555396114357407751318044976582071785073563730592955696684148680766684050898094958981910551466021132520873050468133755674395627261525187196028653) (((477313995361328125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_bf779c18d1364729
  have hBridge46 : q11EdgeS003G016082P01AtanPositive.hi = N3.frac (2343407017755969962371807441944249811772669154025825105530761124875945333986392403284486482612682594634103484044126856712441374524766546475656160967775546973626191700695251219) (((477313995361328125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_8a028a19f2370d70
  have hInt47 : (((477313995361328125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt48 : (((477313995361328125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt49 : (2343407017754432811505104374136555396114357407751318044976582071785073563730592955696684148680766684050898094958981910551466021132520873050468133755674395627261525187196028653 : Int) * ((477313995361328125 * 2 ^ 520 : Nat) : Int) = (2343407017754432811505104374136555396114357407751318044976582071785073563730592955696684148680766684050898094958981910551466021132520873050468133755674395627261525187196028653 : Int) * ((477313995361328125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS003G016082P01AtanShifted.hi) = q11EdgeS003G016082P01AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((477313995361328125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt52 : (((477313995361328125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt53 : (2343407017755969962371807441944249811772669154025825105530761124875945333986392403284486482612682594634103484044126856712441374524766546475656160967775546973626191700695251219 : Int) * ((477313995361328125 * 2 ^ 520 : Nat) : Int) = (2343407017755969962371807441944249811772669154025825105530761124875945333986392403284486482612682594634103484044126856712441374524766546475656160967775546973626191700695251219 : Int) * ((477313995361328125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS003G016082P01AtanShifted.lo) = q11EdgeS003G016082P01AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS003G016082P01AtanValue_exact : atanI q11EdgeS003G016082P01AtanArgument = q11EdgeS003G016082P01AtanValue := by
  refine q11AtanI082_exact q11EdgeS003G016082P01AtanArgument q11EdgeS003G016082P01AtanMagnitude q11EdgeS003G016082P01AtanPositive q11EdgeS003G016082P01AtanValue
    q11EdgeS003G016082P01AtanMagnitude_exact q11EdgeS003G016082P01AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G016082P01AtanArgument = N3.frac (11290219974667522001) (1596046271875000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (1596046271875000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1596046271874999999 rfl
  have hInt7 : (0 : Int) * 1596046271875000000 ≤ (11290219974667522001 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 11290219974667522001 rfl
  have hBridge8 : (0 : Rat) ≤ q11EdgeS003G016082P01AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS003G016082P01AtanPositive.lo = N3.frac (2343407017754432811505104374136555396114357407751318044976582071785073563730592955696684148680766684050898094958981910551466021132520873050468133755674395627261525187196028653) (((477313995361328125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_bf779c18d1364729
  have hBridge10 : q11EdgeS003G016082P01AtanPositive.hi = N3.frac (2343407017755969962371807441944249811772669154025825105530761124875945333986392403284486482612682594634103484044126856712441374524766546475656160967775546973626191700695251219) (((477313995361328125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_8a028a19f2370d70
  have hInt11 : 0 < ((477313995361328125 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 477313995361328125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt12 : (1572699102385 : Int) * ((477313995361328125 * 2 ^ 520 : Nat) : Int) ≤ (2343407017754432811505104374136555396114357407751318044976582071785073563730592955696684148680766684050898094958981910551466021132520873050468133755674395627261525187196028653 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 605370774284919391758255960050764441071156786560686607880487956085282499914609968166574574685758722349113788741233082773345416380497111467612810113325239830328577462766665728 rfl
  have hInt13 : (2343407017754432811505104374136555396114357407751318044976582071785073563730592955696684148680766684050898094958981910551466021132520873050468133755674395627261525187196028653 : Int) * 1099511627776 < ((1572699102385 : Int)+1) * ((477313995361328125 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 1032961224967099614183345483211448934613272557483867319255899373646832465185929646552502106523356308304904996664610732766767820520718527755578117945157448169671422537233334271 rfl
  have hBridge14 : (rdn q11EdgeS003G016082P01AtanPositive.lo) = N3.frac (1572699102385) 1099511627776 := root129_rdn_cert (1572699102385 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((477313995361328125 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 477313995361328125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt16 : ((1572699102387 : Int)-1) * ((477313995361328125 * 2 ^ 520 : Nat) : Int) < (2343407017755969962371807441944249811772669154025825105530761124875945333986392403284486482612682594634103484044126856712441374524766546475656160967775546973626191700695251219 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 657154026618879669507645214844041835731089324446543984050844787193918056280211217460279097170066532438238217689282203358115983301074631087942004059991010179257458715938258943 rfl
  have hInt17 : (2343407017755969962371807441944249811772669154025825105530761124875945333986392403284486482612682594634103484044126856712441374524766546475656160967775546973626191700695251219 : Int) * 1099511627776 ≤ (1572699102387 : Int) * ((477313995361328125 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 981177972633139336433956228418171539953340019598009943085542542538196908820328397258797584039048498215780567716561612181997253600141008135248923998491677820742541284061741056 rfl
  have hBridge18 : (rup q11EdgeS003G016082P01AtanPositive.hi) = N3.frac (1572699102387) 1099511627776 := root129_rup_cert (1572699102387 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS003G016082P01AtanValue.lo = N3.frac (1572699102385) (1099511627776) := rfl
  have hBridge20 : q11EdgeS003G016082P01AtanValue.hi = N3.frac (1572699102387) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1572699102385 : Int) * 1099511627776 = (1572699102385 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn q11EdgeS003G016082P01AtanPositive.lo) = q11EdgeS003G016082P01AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1572699102387 : Int) * 1099511627776 = (1572699102387 : Int) * 1099511627776 := rfl
  have hBridge28 : (rup q11EdgeS003G016082P01AtanPositive.hi) = q11EdgeS003G016082P01AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS003G016082P01 : EV := ⟨⟨((-216183897291 : Rat) / 1099511627776), ((-216183897287 : Rat) / 1099511627776)⟩, ⟨((1537335131823 : Rat) / 2199023255552), ((1537335131825 : Rat) / 2199023255552)⟩, ⟨((1572699102385 : Rat) / 1099511627776), ((1572699102387 : Rat) / 1099511627776)⟩⟩
theorem q11EdgeS003G016082P01AtU_exact : edge q11EdgeS003G016082P01U q11EdgeS003G016082Y = q11EdgeS003G016082P01 := by
  refine q11Edge082_exact q11EdgeS003G016082P01U q11EdgeS003G016082Y q11EdgeS003G016082P01LogArgument q11EdgeS003G016082P01AtanArgument q11EdgeS003G016082P01LogValue q11EdgeS003G016082P01AtanValue q11EdgeS003G016082P01
    q11EdgeS003G016082P01LogArgument_exact q11EdgeS003G016082P01AtanArgument_exact q11EdgeS003G016082P01LogValue_exact q11EdgeS003G016082P01AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G016082P01U = N3.frac (79031539822672654007) (39671834876860902500) := rfl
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
  have hInt17 : 0 < (39671834876860902500 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 39671834876860902499 rfl
  have hInt18 : (0 : Int) * 39671834876860902500 ≤ (79031539822672654007 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 79031539822672654007 rfl
  have hBridge19 : (0 : Rat) ≤ q11EdgeS003G016082P01U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt21 : 0 < (15868733950744361 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 15868733950744360 rfl
  have hInt22 : (0 : Int) * 15868733950744361 ≤ (4468929561250000 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 4468929561250000 rfl
  have hBridge23 : (0 : Rat) ≤ q11EdgeS003G016082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS003G016082P01LogValue.lo = N3.frac (1537335131823) (1099511627776) := rfl
  have hBridge25 : q11EdgeS003G016082P01LogValue.hi = N3.frac (1537335131825) (1099511627776) := rfl
  have hInt26 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) * (1537335131823 : Int) * (2199023255552 : Int) = (1537335131823 : Int) * 2 * 1099511627776 := rfl
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS003G016082P01LogValue.lo) = N3.frac (1537335131823) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1 : Int) * (1537335131825 : Int) * (2199023255552 : Int) = (1537335131825 : Int) * 2 * 1099511627776 := rfl
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS003G016082P01LogValue.hi) = N3.frac (1537335131825) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS003G016082P01AtanValue.lo = N3.frac (1572699102385) (1099511627776) := rfl
  have hBridge37 : q11EdgeS003G016082P01AtanValue.hi = N3.frac (1572699102387) (1099511627776) := rfl
  have hInt38 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : ((1537335131823 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (-661688123729 : Int) * 2199023255552 * 1 := rfl
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G016082P01LogValue.lo) - (1 : Rat)) = N3.frac (-661688123729) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (39671834876860902500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt44 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (87239287484636038849814855680000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (79031539822672654007 : Int) * (-661688123729 : Int) * (87239287484636038849814855680000 : Int) = (-52294231300678013804048623632103 : Int) * 39671834876860902500 * 2199023255552 := rfl
  have hBridge47 : (q11EdgeS003G016082P01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G016082P01LogValue.lo) - (1 : Rat))) = N3.frac (-52294231300678013804048623632103) (87239287484636038849814855680000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (15868733950744361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt50 : (1090491093557950485622685696 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (4468929561250000 : Int) * (1572699102385 : Int) * (1090491093557950485622685696 : Int) = (439267594349979179911328125 : Int) * 15868733950744361 * 1099511627776 := rfl
  have hBridge52 : (q11EdgeS003G016082Y * q11EdgeS003G016082P01AtanValue.lo) = N3.frac (439267594349979179911328125) (1090491093557950485622685696) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (87239287484636038849814855680000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (1090491093557950485622685696 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt55 : (87239287484636038849814855680000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt56 : ((-52294231300678013804048623632103 : Int) * 1090491093557950485622685696 + (439267594349979179911328125 : Int) * 87239287484636038849814855680000) * (87239287484636038849814855680000 : Int) = (-17152823752679679411142373632103 : Int) * 87239287484636038849814855680000 * 1090491093557950485622685696 := rfl
  have hBridge57 : ((q11EdgeS003G016082P01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G016082P01LogValue.lo) - (1 : Rat))) + (q11EdgeS003G016082Y * q11EdgeS003G016082P01AtanValue.lo)) = N3.frac (-17152823752679679411142373632103) (87239287484636038849814855680000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt59 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt60 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt61 : ((1537335131825 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (-661688123727 : Int) * 2199023255552 * 1 := rfl
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G016082P01LogValue.hi) - (1 : Rat)) = N3.frac (-661688123727) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (39671834876860902500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt64 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt65 : (87239287484636038849814855680000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt66 : (79031539822672654007 : Int) * (-661688123727 : Int) * (87239287484636038849814855680000 : Int) = (-52294231300519950724403278324089 : Int) * 39671834876860902500 * 2199023255552 := rfl
  have hBridge67 : (q11EdgeS003G016082P01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G016082P01LogValue.hi) - (1 : Rat))) = N3.frac (-52294231300519950724403278324089) (87239287484636038849814855680000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (15868733950744361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : (1090491093557950485622685696 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt71 : (4468929561250000 : Int) * (1572699102387 : Int) * (1090491093557950485622685696 : Int) = (439267594350537796106484375 : Int) * 15868733950744361 * 1099511627776 := rfl
  have hBridge72 : (q11EdgeS003G016082Y * q11EdgeS003G016082P01AtanValue.hi) = N3.frac (439267594350537796106484375) (1090491093557950485622685696) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (87239287484636038849814855680000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (1090491093557950485622685696 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (87239287484636038849814855680000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : ((-52294231300519950724403278324089 : Int) * 1090491093557950485622685696 + (439267594350537796106484375 : Int) * 87239287484636038849814855680000) * (87239287484636038849814855680000 : Int) = (-17152823752476927035884528324089 : Int) * 87239287484636038849814855680000 * 1090491093557950485622685696 := rfl
  have hBridge77 : ((q11EdgeS003G016082P01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G016082P01LogValue.hi) - (1 : Rat))) + (q11EdgeS003G016082Y * q11EdgeS003G016082P01AtanValue.hi)) = N3.frac (-17152823752476927035884528324089) (87239287484636038849814855680000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (87239287484636038849814855680000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt79 : (-216183897291 : Int) * 87239287484636038849814855680000 ≤ (-17152823752679679411142373632103 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 54908011962476150769157062787072 rfl
  have hInt80 : (-17152823752679679411142373632103 : Int) * 1099511627776 < ((-216183897291 : Int)+1) * 87239287484636038849814855680000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 32331275522159888080657792892927 rfl
  have hBridge81 : (rdn ((q11EdgeS003G016082P01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G016082P01LogValue.lo) - (1 : Rat))) + (q11EdgeS003G016082Y * q11EdgeS003G016082P01AtanValue.lo))) = N3.frac (-216183897291) 1099511627776 := root129_rdn_cert (-216183897291 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (87239287484636038849814855680000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt83 : ((-216183897287 : Int)-1) * 87239287484636038849814855680000 < (-17152823752476927035884528324089 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 16118743663771916548589733543935 rfl
  have hInt84 : (-17152823752476927035884528324089 : Int) * 1099511627776 ≤ (-216183897287 : Int) * 87239287484636038849814855680000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 71120543820864122301225122136064 rfl
  have hBridge85 : (rup ((q11EdgeS003G016082P01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G016082P01LogValue.hi) - (1 : Rat))) + (q11EdgeS003G016082Y * q11EdgeS003G016082P01AtanValue.hi))) = N3.frac (-216183897287) 1099511627776 := root129_rup_cert (-216183897287 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS003G016082P01.g.lo = N3.frac (-216183897291) (1099511627776) := rfl
  have hInt87 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (-216183897291 : Int) * 1099511627776 = (-216183897291 : Int) * 1099511627776 := rfl
  have hBridge90 : (rdn ((q11EdgeS003G016082P01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G016082P01LogValue.lo) - (1 : Rat))) + (q11EdgeS003G016082Y * q11EdgeS003G016082P01AtanValue.lo))) = q11EdgeS003G016082P01.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS003G016082P01.g.hi = N3.frac (-216183897287) (1099511627776) := rfl
  have hInt92 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (-216183897287 : Int) * 1099511627776 = (-216183897287 : Int) * 1099511627776 := rfl
  have hBridge95 : (rup ((q11EdgeS003G016082P01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G016082P01LogValue.hi) - (1 : Rat))) + (q11EdgeS003G016082Y * q11EdgeS003G016082P01AtanValue.hi))) = q11EdgeS003G016082P01.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS003G016082P01.l.lo = N3.frac (1537335131823) (2199023255552) := rfl
  have hInt97 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (1537335131823 : Int) * 2199023255552 = (1537335131823 : Int) * 2199023255552 := rfl
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS003G016082P01LogValue.lo) = q11EdgeS003G016082P01.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS003G016082P01.l.hi = N3.frac (1537335131825) (2199023255552) := rfl
  have hInt102 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (1537335131825 : Int) * 2199023255552 = (1537335131825 : Int) * 2199023255552 := rfl
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS003G016082P01LogValue.hi) = q11EdgeS003G016082P01.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS003G016082P01.a.lo = N3.frac (1572699102385) (1099511627776) := rfl
  have hInt107 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (1572699102385 : Int) * 1099511627776 = (1572699102385 : Int) * 1099511627776 := rfl
  have hBridge110 : q11EdgeS003G016082P01AtanValue.lo = q11EdgeS003G016082P01.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS003G016082P01.a.hi = N3.frac (1572699102387) (1099511627776) := rfl
  have hInt112 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt113 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt114 : (1572699102387 : Int) * 1099511627776 = (1572699102387 : Int) * 1099511627776 := rfl
  have hBridge115 : q11EdgeS003G016082P01AtanValue.hi = q11EdgeS003G016082P01.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS003G016082P01_exact : edge (q11EdgeS003G016082X - pinnedEdge 1) q11EdgeS003G016082Y = q11EdgeS003G016082P01 := by
  rw [q11EdgeS003G016082P01U_exact]
  exact q11EdgeS003G016082P01AtU_exact

end Li2Lean.P0.Q11Data
end
