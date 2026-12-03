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
def q11EdgeS003G016082F00U : Rat := ((227488790679851887389 : Rat) / 79343669753721805000)
def q11EdgeS003G016082F00LogArgument : Rat := ((52250433170566819882417389906385537237321 : Rat) / 6295417929987668396101649332458025000000)
def q11EdgeS003G016082F00AtanArgument : Rat := ((32498398668550269627 : Rat) / 3192092543750000000)
theorem q11EdgeS003G016082F00U_exact : q11EdgeS003G016082X + frequencyEdge 0 = q11EdgeS003G016082F00U := by
  have hBridge1 : q11EdgeS003G016082X = N3.frac (187816955802990984889) (79343669753721805000) := rfl
  have hBridge2 : frequencyEdge 0 = N3.frac (1) (2) := by simp only [frequencyEdge, frequencyEdge2Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, Nat.cast_one, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (79343669753721805000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (79343669753721805000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((187816955802990984889 : Int) * 2 + (1 : Int) * 79343669753721805000) * (79343669753721805000 : Int) = (227488790679851887389 : Int) * 79343669753721805000 * 2 := rfl
  have hBridge7 : (q11EdgeS003G016082X + frequencyEdge 0) = N3.frac (227488790679851887389) (79343669753721805000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge2).trans (N3.add hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS003G016082F00U = N3.frac (227488790679851887389) (79343669753721805000) := rfl
  have hInt9 : (79343669753721805000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (79343669753721805000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (227488790679851887389 : Int) * 79343669753721805000 = (227488790679851887389 : Int) * 79343669753721805000 := rfl
  have hBridge12 : (q11EdgeS003G016082X + frequencyEdge 0) = q11EdgeS003G016082F00U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS003G016082F00LogArgument_exact : q11EdgeS003G016082F00U ^ 2 + q11EdgeS003G016082Y ^ 2 = q11EdgeS003G016082F00LogArgument := by
  have hBridge1 : q11EdgeS003G016082F00U = N3.frac (227488790679851887389) (79343669753721805000) := rfl
  have hInt2 : (79343669753721805000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (79343669753721805000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (6295417929987668396101649332458025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (227488790679851887389 : Int) * (227488790679851887389 : Int) * (6295417929987668396101649332458025000000 : Int) = (51751149884981466944878327406385537237321 : Int) * 79343669753721805000 * 79343669753721805000 := rfl
  have hBridge6 : (q11EdgeS003G016082F00U * q11EdgeS003G016082F00U) = N3.frac (51751149884981466944878327406385537237321) (6295417929987668396101649332458025000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G016082F00U ^ 2) = (q11EdgeS003G016082F00U * q11EdgeS003G016082F00U) := pow_two q11EdgeS003G016082F00U
  have hBridge8 : (q11EdgeS003G016082F00U ^ 2) = N3.frac (51751149884981466944878327406385537237321) (6295417929987668396101649332458025000000) := hBridge7.trans hBridge6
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
  have hInt20 : ((51751149884981466944878327406385537237321 : Int) * 251816717199506735844065973298321 + (19971331423414117501562500000000 : Int) * 6295417929987668396101649332458025000000) * (6295417929987668396101649332458025000000 : Int) = (52250433170566819882417389906385537237321 : Int) * 6295417929987668396101649332458025000000 * 251816717199506735844065973298321 := rfl
  have hBridge21 : ((q11EdgeS003G016082F00U ^ 2) + (q11EdgeS003G016082Y ^ 2)) = N3.frac (52250433170566819882417389906385537237321) (6295417929987668396101649332458025000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS003G016082F00LogArgument = N3.frac (52250433170566819882417389906385537237321) (6295417929987668396101649332458025000000) := rfl
  have hInt23 : (6295417929987668396101649332458025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (6295417929987668396101649332458025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (52250433170566819882417389906385537237321 : Int) * 6295417929987668396101649332458025000000 = (52250433170566819882417389906385537237321 : Int) * 6295417929987668396101649332458025000000 := rfl
  have hBridge26 : ((q11EdgeS003G016082F00U ^ 2) + (q11EdgeS003G016082Y ^ 2)) = q11EdgeS003G016082F00LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS003G016082F00AtanArgument_exact : q11EdgeS003G016082F00U / q11EdgeS003G016082Y = q11EdgeS003G016082F00AtanArgument := by
  have hBridge1 : q11EdgeS003G016082F00U = N3.frac (227488790679851887389) (79343669753721805000) := rfl
  have hBridge2 : q11EdgeS003G016082Y = N3.frac (4468929561250000) (15868733950744361) := rfl
  have hInt3 : (79343669753721805000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (15868733950744361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (3192092543750000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4468929561250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (227488790679851887389 : Int) * 15868733950744361 * (3192092543750000000 : Int) = (32498398668550269627 : Int) * 79343669753721805000 * (4468929561250000 : Int) := rfl
  have hBridge8 : (q11EdgeS003G016082F00U / q11EdgeS003G016082Y) = N3.frac (32498398668550269627) (3192092543750000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS003G016082F00AtanArgument = N3.frac (32498398668550269627) (3192092543750000000) := rfl
  have hInt10 : (3192092543750000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (3192092543750000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (32498398668550269627 : Int) * 3192092543750000000 = (32498398668550269627 : Int) * 3192092543750000000 := rfl
  have hBridge13 : (q11EdgeS003G016082F00U / q11EdgeS003G016082Y) = q11EdgeS003G016082F00AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS003G016082F00LogK : Int := 3
def q11EdgeS003G016082F00LogDown : Rat := ((285177447045 : Rat) / 274877906944)
def q11EdgeS003G016082F00LogUp : Rat := ((1140709788181 : Rat) / 1099511627776)
def q11EdgeS003G016082F00LogY : Rat := ((10299540101 : Rat) / 560055353989)
theorem q11EdgeS003G016082F00LogK_exact : logRed q11EdgeS003G016082F00LogArgument = q11EdgeS003G016082F00LogK := by
  have hBridge1 : q11EdgeS003G016082F00LogArgument = N3.frac (52250433170566819882417389906385537237321) (6295417929987668396101649332458025000000) := rfl
  have hInt2 : (6295417929987668396101649332458025000000 : Nat) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.natNe0 _ rfl
  have hInt3 : (1028334137783261967772109451782959937081 : Int) * 52250433170566819882417389906385537237321 + (-8534922500905675520469803747728922678029 : Int) * 6295417929987668396101649332458025000000 = 1 := rfl
  have hBridge4 : q11EdgeS003G016082F00LogArgument.num = (52250433170566819882417389906385537237321 : Int) ∧ q11EdgeS003G016082F00LogArgument.den = (6295417929987668396101649332458025000000 : Nat) := N3.canonical hInt2 (1028334137783261967772109451782959937081) (-8534922500905675520469803747728922678029) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 135 ≤ 52250433170566819882417389906385537237321 := Nat.le_of_ble_eq_true rfl
  have hInt6 : (52250433170566819882417389906385537237321 : Nat) < 2 ^ (135 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge7 : Nat.log2 52250433170566819882417389906385537237321 = 135 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 132 ≤ 6295417929987668396101649332458025000000 := Nat.le_of_ble_eq_true rfl
  have hInt9 : (6295417929987668396101649332458025000000 : Nat) < 2 ^ (132 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge10 : Nat.log2 6295417929987668396101649332458025000000 = 132 := N3.log2 hInt8 hInt9
  have hBridge11 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt12 : 0 ≤ (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3 rfl
  have hInt13 : ((2 : Int) ^ 3) = 8 := rfl
  have hBridge14 : pow2z (3 : Int) = (8 : Rat) := by rw [root129_pow2z_nonneg _ hInt12]; exact_mod_cast hInt13
  have hBridge15 : pow2z (3 : Int) = (8 : Rat) := hBridge14
  have hBridge16 : pow2z (3 : Int) = N3.frac (8) (1) := hBridge15.trans hBridge11
  have hInt17 : (6295417929987668396101649332458025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (50363343439901347168813194659664200000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (52250433170566819882417389906385537237321 : Int) * 1 * (50363343439901347168813194659664200000000 : Int) = (52250433170566819882417389906385537237321 : Int) * 6295417929987668396101649332458025000000 * (8 : Int) := rfl
  have hBridge22 : (q11EdgeS003G016082F00LogArgument / pow2z (3 : Int)) = N3.frac (52250433170566819882417389906385537237321) (50363343439901347168813194659664200000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt39 : 0 < (50363343439901347168813194659664200000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 50363343439901347168813194659664199999999 rfl
  have hInt40 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt41 : (52250433170566819882417389906385537237321 : Int) * 3 ≤ (4 : Int) * 50363343439901347168813194659664200000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 44702074247904929028000608919500188288037 rfl
  have hBridge42 : (q11EdgeS003G016082F00LogArgument / pow2z (3 : Int)) ≤ ((4 : Rat) / (3 : Rat)) := by simpa only [hBridge22, hBridge30] using N3.le hInt39 hInt40 hInt41
  have hInt43 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt44 : 0 < (50363343439901347168813194659664200000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 50363343439901347168813194659664199999999 rfl
  have hInt45 : (2 : Int) * 50363343439901347168813194659664200000000 ≤ (52250433170566819882417389906385537237321 : Int) * 3 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 56024612631897765309625780399828211711963 rfl
  have hBridge46 : ((2 : Rat) / (3 : Rat)) ≤ (q11EdgeS003G016082F00LogArgument / pow2z (3 : Int)) := by simpa only [hBridge38, hBridge22] using N3.le hInt43 hInt44 hInt45
  have hInt47 : (135 : Int) - 132 = 3 := rfl
  have he : (Nat.log2 q11EdgeS003G016082F00LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS003G016082F00LogArgument.den : Int) = 3 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 52250433170566819882417389906385537237321 : Int) - (Nat.log2 6295417929987668396101649332458025000000 : Int)) = 3
    rw [hBridge7, hBridge10]
    exact hInt47
  exact root129_logRed_middle q11EdgeS003G016082F00LogArgument (3) he hBridge42 hBridge46
theorem q11EdgeS003G016082F00LogDown_exact : rdn (q11EdgeS003G016082F00LogArgument / pow2z q11EdgeS003G016082F00LogK) = q11EdgeS003G016082F00LogDown := by
  have hBridge1 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt2 : 0 ≤ (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3 rfl
  have hInt3 : ((2 : Int) ^ 3) = 8 := rfl
  have hBridge4 : pow2z (3 : Int) = (8 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (3 : Int) = (8 : Rat) := hBridge4
  have hBridge6 : pow2z (3 : Int) = N3.frac (8) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS003G016082F00LogK = pow2z (3 : Int) := by simp only [q11EdgeS003G016082F00LogK]
  have hBridge8 : pow2z q11EdgeS003G016082F00LogK = N3.frac (8) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G016082F00LogArgument = N3.frac (52250433170566819882417389906385537237321) (6295417929987668396101649332458025000000) := rfl
  have hInt10 : (6295417929987668396101649332458025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (50363343439901347168813194659664200000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (52250433170566819882417389906385537237321 : Int) * 1 * (50363343439901347168813194659664200000000 : Int) = (52250433170566819882417389906385537237321 : Int) * 6295417929987668396101649332458025000000 * (8 : Int) := rfl
  have hBridge15 : (q11EdgeS003G016082F00LogArgument / pow2z q11EdgeS003G016082F00LogK) = N3.frac (52250433170566819882417389906385537237321) (50363343439901347168813194659664200000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (50363343439901347168813194659664200000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : (1140709788180 : Int) * 50363343439901347168813194659664200000000 ≤ (52250433170566819882417389906385537237321 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 4570492459003315604577532501918727428096 rfl
  have hInt18 : (52250433170566819882417389906385537237321 : Int) * 1099511627776 < ((1140709788180 : Int)+1) * 50363343439901347168813194659664200000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 45792850980898031564235662157745472571903 rfl
  have hBridge19 : (rdn (q11EdgeS003G016082F00LogArgument / pow2z q11EdgeS003G016082F00LogK)) = N3.frac (1140709788180) 1099511627776 := root129_rdn_cert (1140709788180 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS003G016082F00LogDown = N3.frac (285177447045) (274877906944) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1140709788180 : Int) * 274877906944 = (285177447045 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn (q11EdgeS003G016082F00LogArgument / pow2z q11EdgeS003G016082F00LogK)) = q11EdgeS003G016082F00LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS003G016082F00LogUp_exact : rup (q11EdgeS003G016082F00LogArgument / pow2z q11EdgeS003G016082F00LogK) = q11EdgeS003G016082F00LogUp := by
  have hBridge1 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt2 : 0 ≤ (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3 rfl
  have hInt3 : ((2 : Int) ^ 3) = 8 := rfl
  have hBridge4 : pow2z (3 : Int) = (8 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (3 : Int) = (8 : Rat) := hBridge4
  have hBridge6 : pow2z (3 : Int) = N3.frac (8) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS003G016082F00LogK = pow2z (3 : Int) := by simp only [q11EdgeS003G016082F00LogK]
  have hBridge8 : pow2z q11EdgeS003G016082F00LogK = N3.frac (8) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G016082F00LogArgument = N3.frac (52250433170566819882417389906385537237321) (6295417929987668396101649332458025000000) := rfl
  have hInt10 : (6295417929987668396101649332458025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (50363343439901347168813194659664200000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (52250433170566819882417389906385537237321 : Int) * 1 * (50363343439901347168813194659664200000000 : Int) = (52250433170566819882417389906385537237321 : Int) * 6295417929987668396101649332458025000000 * (8 : Int) := rfl
  have hBridge15 : (q11EdgeS003G016082F00LogArgument / pow2z q11EdgeS003G016082F00LogK) = N3.frac (52250433170566819882417389906385537237321) (50363343439901347168813194659664200000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (50363343439901347168813194659664200000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : ((1140709788181 : Int)-1) * 50363343439901347168813194659664200000000 < (52250433170566819882417389906385537237321 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 4570492459003315604577532501918727428095 rfl
  have hInt18 : (52250433170566819882417389906385537237321 : Int) * 1099511627776 ≤ (1140709788181 : Int) * 50363343439901347168813194659664200000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 45792850980898031564235662157745472571904 rfl
  have hBridge19 : (rup (q11EdgeS003G016082F00LogArgument / pow2z q11EdgeS003G016082F00LogK)) = N3.frac (1140709788181) 1099511627776 := root129_rup_cert (1140709788181 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS003G016082F00LogUp = N3.frac (1140709788181) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1140709788181 : Int) * 1099511627776 = (1140709788181 : Int) * 1099511627776 := rfl
  have hBridge24 : (rup (q11EdgeS003G016082F00LogArgument / pow2z q11EdgeS003G016082F00LogK)) = q11EdgeS003G016082F00LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS003G016082F00LogY_exact : logCoordinate q11EdgeS003G016082F00LogDown = q11EdgeS003G016082F00LogY := by
  have hBridge1 : q11EdgeS003G016082F00LogDown = N3.frac (285177447045) (274877906944) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((285177447045 : Int) * 1 - (1 : Int) * 274877906944) * (274877906944 : Int) = (10299540101 : Int) * 274877906944 * 1 := rfl
  have hBridge7 : (q11EdgeS003G016082F00LogDown - (1 : Rat)) = N3.frac (10299540101) (274877906944) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : ((285177447045 : Int) * 1 + (1 : Int) * 274877906944) * (274877906944 : Int) = (560055353989 : Int) * 274877906944 * 1 := rfl
  have hBridge13 : (q11EdgeS003G016082F00LogDown + (1 : Rat)) = N3.frac (560055353989) (274877906944) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (560055353989 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (560055353989 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (10299540101 : Int) * 274877906944 * (560055353989 : Int) = (10299540101 : Int) * 274877906944 * (560055353989 : Int) := rfl
  have hBridge19 : ((q11EdgeS003G016082F00LogDown - (1 : Rat)) / (q11EdgeS003G016082F00LogDown + (1 : Rat))) = N3.frac (10299540101) (560055353989) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS003G016082F00LogDown = ((q11EdgeS003G016082F00LogDown - (1 : Rat)) / (q11EdgeS003G016082F00LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS003G016082F00LogDown = N3.frac (10299540101) (560055353989) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS003G016082F00LogY = N3.frac (10299540101) (560055353989) := rfl
  have hInt23 : (560055353989 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (560055353989 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (10299540101 : Int) * 560055353989 = (10299540101 : Int) * 560055353989 := rfl
  have hBridge26 : logCoordinate q11EdgeS003G016082F00LogDown = q11EdgeS003G016082F00LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS003G016082F00LogH0 : Rat := ((10521114305041997106442566658945823268636847215746881503363134057946911058461706979244979017197192648621412726040005234188 : Rat) / 10519928117342910359232911426973076594962450165931942712186834407333074604523530215003637271953142891951979623798651142465)
def q11EdgeS003G016082F00LogH1 : Rat := ((11181955261236344129154494194648554484131363175446245902631405443159994560511750590109912932597123 : Rat) / 33539058391031659529180363784590726669519567678112472183708181136753457401320665784087143111042665)
def q11EdgeS003G016082F00LogH2 : Rat := ((21390645123773804845938366010667265193827822647835065630775084347361935968 : Rat) / 106927388211198806746873650695411084447521939628401703250958560982685798865)
def q11EdgeS003G016082F00LogH3 : Rat := ((9742563908127937812324193315340075882243830957439 : Rat) / 68180008015524521576056339347883590082416943818213)
def q11EdgeS003G016082F00LogH4 : Rat := ((3451236719585814044145140 : Rat) / 31052537953642665722999979)
def q11EdgeS003G016082F00LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS003G016082F00LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS003G016082F00LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS003G016082F00LogP1 : Rat := ((106080526292107090201 : Rat) / 313661999531744098212121)
def q11EdgeS003G016082F00LogP2 : Rat := ((11253078058410423639029603597695150220401 : Rat) / 98383849950251834886084183763179783668711318641)
def q11EdgeS003G016082F00LogP3 : Rat := ((1193732442842340350958082043819637005250365372056919937390601 : Rat) / 30859275097027072654220389811085450057004888781645513203739844439447561)
def q11EdgeS003G016082F00LogP4 : Rat := ((126631765788678109857865536878796610990004661627729757221919658593717558876600801 : Rat) / 9679381931033667973789426777659661376484723716626976099194280270347318153339297484585034086881)
def q11EdgeS003G016082F00LogP5 : Rat := ((13433164360161815369953463930180858411221008898711988435455275789037095828275961844786084405975851001 : Rat) / 3036054290719454649129267367091796997103160221048179714916835326791652122517613337663387380073057111674452993881284601)
def q11EdgeS003G016082F00LogP6 : Rat := ((1424997145094341372998193902462517408819588900396193252661299183811723270385510103696125384181278936609693937776843141201 : Rat) / 952294859513995244377386667422330063756586244749861540205329073654598536428703830372845907974233868529001485690632721097877241755126868848721)
theorem q11EdgeS003G016082F00LogH6_exact : hsum (q11EdgeS003G016082F00LogY ^ 2) 6 0 = q11EdgeS003G016082F00LogH6 := by
  have hBridge1 : q11EdgeS003G016082F00LogY = N3.frac (10299540101) (560055353989) := rfl
  have hInt2 : (560055353989 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (560055353989 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (313661999531744098212121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (10299540101 : Int) * (10299540101 : Int) * (313661999531744098212121 : Int) = (106080526292107090201 : Int) * 560055353989 * 560055353989 := rfl
  have hBridge6 : (q11EdgeS003G016082F00LogY * q11EdgeS003G016082F00LogY) = N3.frac (106080526292107090201) (313661999531744098212121) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G016082F00LogY ^ 2) = (q11EdgeS003G016082F00LogY * q11EdgeS003G016082F00LogY) := pow_two q11EdgeS003G016082F00LogY
  have hBridge8 : (q11EdgeS003G016082F00LogY ^ 2) = N3.frac (106080526292107090201) (313661999531744098212121) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G016082F00LogH6 = N3.frac (0) (1) := rfl
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge14 : (0 : Rat) = q11EdgeS003G016082F00LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS003G016082F00LogH5_exact : hsum (q11EdgeS003G016082F00LogY ^ 2) 5 1 = q11EdgeS003G016082F00LogH5 := by
  have hBridge1 : q11EdgeS003G016082F00LogY = N3.frac (10299540101) (560055353989) := rfl
  have hInt2 : (560055353989 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (560055353989 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (313661999531744098212121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (10299540101 : Int) * (10299540101 : Int) * (313661999531744098212121 : Int) = (106080526292107090201 : Int) * 560055353989 * 560055353989 := rfl
  have hBridge6 : (q11EdgeS003G016082F00LogY * q11EdgeS003G016082F00LogY) = N3.frac (106080526292107090201) (313661999531744098212121) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G016082F00LogY ^ 2) = (q11EdgeS003G016082F00LogY * q11EdgeS003G016082F00LogY) := pow_two q11EdgeS003G016082F00LogY
  have hBridge8 : (q11EdgeS003G016082F00LogY ^ 2) = N3.frac (106080526292107090201) (313661999531744098212121) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G016082F00LogH5 = N3.frac (1) (11) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G016082F00LogH6 = N3.frac (0) (1) := rfl
  have hInt19 : (313661999531744098212121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (106080526292107090201 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 313661999531744098212121 * 1 := rfl
  have hBridge23 : ((q11EdgeS003G016082F00LogY ^ 2) * q11EdgeS003G016082F00LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS003G016082F00LogY ^ 2) * q11EdgeS003G016082F00LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS003G016082F00LogY ^ 2) * q11EdgeS003G016082F00LogH6)) = q11EdgeS003G016082F00LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G016082F00LogY ^ 2) 5 0 q11EdgeS003G016082F00LogH6 q11EdgeS003G016082F00LogH5 q11EdgeS003G016082F00LogH6_exact hBridge32
theorem q11EdgeS003G016082F00LogH4_exact : hsum (q11EdgeS003G016082F00LogY ^ 2) 4 2 = q11EdgeS003G016082F00LogH4 := by
  have hBridge1 : q11EdgeS003G016082F00LogY = N3.frac (10299540101) (560055353989) := rfl
  have hInt2 : (560055353989 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (560055353989 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (313661999531744098212121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (10299540101 : Int) * (10299540101 : Int) * (313661999531744098212121 : Int) = (106080526292107090201 : Int) * 560055353989 * 560055353989 := rfl
  have hBridge6 : (q11EdgeS003G016082F00LogY * q11EdgeS003G016082F00LogY) = N3.frac (106080526292107090201) (313661999531744098212121) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G016082F00LogY ^ 2) = (q11EdgeS003G016082F00LogY * q11EdgeS003G016082F00LogY) := pow_two q11EdgeS003G016082F00LogY
  have hBridge8 : (q11EdgeS003G016082F00LogY ^ 2) = N3.frac (106080526292107090201) (313661999531744098212121) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G016082F00LogH4 = N3.frac (3451236719585814044145140) (31052537953642665722999979) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G016082F00LogH5 = N3.frac (1) (11) := rfl
  have hInt19 : (313661999531744098212121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (3450281994849185080333331 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (106080526292107090201 : Int) * (1 : Int) * (3450281994849185080333331 : Int) = (106080526292107090201 : Int) * 313661999531744098212121 * 11 := rfl
  have hBridge23 : ((q11EdgeS003G016082F00LogY ^ 2) * q11EdgeS003G016082F00LogH5) = N3.frac (106080526292107090201) (3450281994849185080333331) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (3450281994849185080333331 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (31052537953642665722999979 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 3450281994849185080333331 + (106080526292107090201 : Int) * 9) * (31052537953642665722999979 : Int) = (3451236719585814044145140 : Int) * 9 * 3450281994849185080333331 := rfl
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS003G016082F00LogY ^ 2) * q11EdgeS003G016082F00LogH5)) = N3.frac (3451236719585814044145140) (31052537953642665722999979) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (31052537953642665722999979 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (31052537953642665722999979 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (3451236719585814044145140 : Int) * 31052537953642665722999979 = (3451236719585814044145140 : Int) * 31052537953642665722999979 := rfl
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS003G016082F00LogY ^ 2) * q11EdgeS003G016082F00LogH5)) = q11EdgeS003G016082F00LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G016082F00LogY ^ 2) 4 1 q11EdgeS003G016082F00LogH5 q11EdgeS003G016082F00LogH4 q11EdgeS003G016082F00LogH5_exact hBridge32
theorem q11EdgeS003G016082F00LogH3_exact : hsum (q11EdgeS003G016082F00LogY ^ 2) 3 3 = q11EdgeS003G016082F00LogH3 := by
  have hBridge1 : q11EdgeS003G016082F00LogY = N3.frac (10299540101) (560055353989) := rfl
  have hInt2 : (560055353989 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (560055353989 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (313661999531744098212121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (10299540101 : Int) * (10299540101 : Int) * (313661999531744098212121 : Int) = (106080526292107090201 : Int) * 560055353989 * 560055353989 := rfl
  have hBridge6 : (q11EdgeS003G016082F00LogY * q11EdgeS003G016082F00LogY) = N3.frac (106080526292107090201) (313661999531744098212121) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G016082F00LogY ^ 2) = (q11EdgeS003G016082F00LogY * q11EdgeS003G016082F00LogY) := pow_two q11EdgeS003G016082F00LogY
  have hBridge8 : (q11EdgeS003G016082F00LogY ^ 2) = N3.frac (106080526292107090201) (313661999531744098212121) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G016082F00LogH3 = N3.frac (9742563908127937812324193315340075882243830957439) (68180008015524521576056339347883590082416943818213) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G016082F00LogH4 = N3.frac (3451236719585814044145140) (31052537953642665722999979) := rfl
  have hInt19 : (313661999531744098212121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (31052537953642665722999979 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (9740001145074931653722334192554798583202420545459 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (106080526292107090201 : Int) * (3451236719585814044145140 : Int) * (9740001145074931653722334192554798583202420545459 : Int) = (366109007572308371694160397896757005915773140 : Int) * 313661999531744098212121 * 31052537953642665722999979 := rfl
  have hBridge23 : ((q11EdgeS003G016082F00LogY ^ 2) * q11EdgeS003G016082F00LogH4) = N3.frac (366109007572308371694160397896757005915773140) (9740001145074931653722334192554798583202420545459) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (9740001145074931653722334192554798583202420545459 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (68180008015524521576056339347883590082416943818213 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 9740001145074931653722334192554798583202420545459 + (366109007572308371694160397896757005915773140 : Int) * 7) * (68180008015524521576056339347883590082416943818213 : Int) = (9742563908127937812324193315340075882243830957439 : Int) * 7 * 9740001145074931653722334192554798583202420545459 := rfl
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS003G016082F00LogY ^ 2) * q11EdgeS003G016082F00LogH4)) = N3.frac (9742563908127937812324193315340075882243830957439) (68180008015524521576056339347883590082416943818213) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (68180008015524521576056339347883590082416943818213 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (68180008015524521576056339347883590082416943818213 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (9742563908127937812324193315340075882243830957439 : Int) * 68180008015524521576056339347883590082416943818213 = (9742563908127937812324193315340075882243830957439 : Int) * 68180008015524521576056339347883590082416943818213 := rfl
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS003G016082F00LogY ^ 2) * q11EdgeS003G016082F00LogH4)) = q11EdgeS003G016082F00LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G016082F00LogY ^ 2) 3 2 q11EdgeS003G016082F00LogH4 q11EdgeS003G016082F00LogH3 q11EdgeS003G016082F00LogH4_exact hBridge32
theorem q11EdgeS003G016082F00LogH2_exact : hsum (q11EdgeS003G016082F00LogY ^ 2) 2 4 = q11EdgeS003G016082F00LogH2 := by
  have hBridge1 : q11EdgeS003G016082F00LogY = N3.frac (10299540101) (560055353989) := rfl
  have hInt2 : (560055353989 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (560055353989 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (313661999531744098212121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (10299540101 : Int) * (10299540101 : Int) * (313661999531744098212121 : Int) = (106080526292107090201 : Int) * 560055353989 * 560055353989 := rfl
  have hBridge6 : (q11EdgeS003G016082F00LogY * q11EdgeS003G016082F00LogY) = N3.frac (106080526292107090201) (313661999531744098212121) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G016082F00LogY ^ 2) = (q11EdgeS003G016082F00LogY * q11EdgeS003G016082F00LogY) := pow_two q11EdgeS003G016082F00LogY
  have hBridge8 : (q11EdgeS003G016082F00LogY ^ 2) = N3.frac (106080526292107090201) (313661999531744098212121) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G016082F00LogH2 = N3.frac (21390645123773804845938366010667265193827822647835065630775084347361935968) (106927388211198806746873650695411084447521939628401703250958560982685798865) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G016082F00LogH3 = N3.frac (9742563908127937812324193315340075882243830957439) (68180008015524521576056339347883590082416943818213) := rfl
  have hInt19 : (313661999531744098212121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (68180008015524521576056339347883590082416943818213 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (21385477642239761349374730139082216889504387925680340650191712196537159773 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (106080526292107090201 : Int) * (9742563908127937812324193315340075882243830957439 : Int) * (21385477642239761349374730139082216889504387925680340650191712196537159773 : Int) = (1033496306808699312727174317009660864686944430944996116674430164955239 : Int) * 313661999531744098212121 * 68180008015524521576056339347883590082416943818213 := rfl
  have hBridge23 : ((q11EdgeS003G016082F00LogY ^ 2) * q11EdgeS003G016082F00LogH3) = N3.frac (1033496306808699312727174317009660864686944430944996116674430164955239) (21385477642239761349374730139082216889504387925680340650191712196537159773) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (21385477642239761349374730139082216889504387925680340650191712196537159773 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (106927388211198806746873650695411084447521939628401703250958560982685798865 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 21385477642239761349374730139082216889504387925680340650191712196537159773 + (1033496306808699312727174317009660864686944430944996116674430164955239 : Int) * 5) * (106927388211198806746873650695411084447521939628401703250958560982685798865 : Int) = (21390645123773804845938366010667265193827822647835065630775084347361935968 : Int) * 5 * 21385477642239761349374730139082216889504387925680340650191712196537159773 := rfl
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS003G016082F00LogY ^ 2) * q11EdgeS003G016082F00LogH3)) = N3.frac (21390645123773804845938366010667265193827822647835065630775084347361935968) (106927388211198806746873650695411084447521939628401703250958560982685798865) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (106927388211198806746873650695411084447521939628401703250958560982685798865 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (106927388211198806746873650695411084447521939628401703250958560982685798865 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (21390645123773804845938366010667265193827822647835065630775084347361935968 : Int) * 106927388211198806746873650695411084447521939628401703250958560982685798865 = (21390645123773804845938366010667265193827822647835065630775084347361935968 : Int) * 106927388211198806746873650695411084447521939628401703250958560982685798865 := rfl
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS003G016082F00LogY ^ 2) * q11EdgeS003G016082F00LogH3)) = q11EdgeS003G016082F00LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G016082F00LogY ^ 2) 2 3 q11EdgeS003G016082F00LogH3 q11EdgeS003G016082F00LogH2 q11EdgeS003G016082F00LogH3_exact hBridge32
theorem q11EdgeS003G016082F00LogH1_exact : hsum (q11EdgeS003G016082F00LogY ^ 2) 1 5 = q11EdgeS003G016082F00LogH1 := by
  have hBridge1 : q11EdgeS003G016082F00LogY = N3.frac (10299540101) (560055353989) := rfl
  have hInt2 : (560055353989 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (560055353989 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (313661999531744098212121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (10299540101 : Int) * (10299540101 : Int) * (313661999531744098212121 : Int) = (106080526292107090201 : Int) * 560055353989 * 560055353989 := rfl
  have hBridge6 : (q11EdgeS003G016082F00LogY * q11EdgeS003G016082F00LogY) = N3.frac (106080526292107090201) (313661999531744098212121) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G016082F00LogY ^ 2) = (q11EdgeS003G016082F00LogY * q11EdgeS003G016082F00LogY) := pow_two q11EdgeS003G016082F00LogY
  have hBridge8 : (q11EdgeS003G016082F00LogY ^ 2) = N3.frac (106080526292107090201) (313661999531744098212121) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G016082F00LogH1 = N3.frac (11181955261236344129154494194648554484131363175446245902631405443159994560511750590109912932597123) (33539058391031659529180363784590726669519567678112472183708181136753457401320665784087143111042665) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G016082F00LogH2 = N3.frac (21390645123773804845938366010667265193827822647835065630775084347361935968) (106927388211198806746873650695411084447521939628401703250958560982685798865) := rfl
  have hInt19 : (313661999531744098212121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (106927388211198806746873650695411084447521939628401703250958560982685798865 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (33539058391031659529180363784590726669519567678112472183708181136753457401320665784087143111042665 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (106080526292107090201 : Int) * (21390645123773804845938366010667265193827822647835065630775084347361935968 : Int) * (33539058391031659529180363784590726669519567678112472183708181136753457401320665784087143111042665 : Int) = (2269130892457619427706266451645594291507282742088508062011730908842093404861995414198562249568 : Int) * 313661999531744098212121 * 106927388211198806746873650695411084447521939628401703250958560982685798865 := rfl
  have hBridge23 : ((q11EdgeS003G016082F00LogY ^ 2) * q11EdgeS003G016082F00LogH2) = N3.frac (2269130892457619427706266451645594291507282742088508062011730908842093404861995414198562249568) (33539058391031659529180363784590726669519567678112472183708181136753457401320665784087143111042665) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (33539058391031659529180363784590726669519567678112472183708181136753457401320665784087143111042665 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (33539058391031659529180363784590726669519567678112472183708181136753457401320665784087143111042665 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 33539058391031659529180363784590726669519567678112472183708181136753457401320665784087143111042665 + (2269130892457619427706266451645594291507282742088508062011730908842093404861995414198562249568 : Int) * 3) * (33539058391031659529180363784590726669519567678112472183708181136753457401320665784087143111042665 : Int) = (11181955261236344129154494194648554484131363175446245902631405443159994560511750590109912932597123 : Int) * 3 * 33539058391031659529180363784590726669519567678112472183708181136753457401320665784087143111042665 := rfl
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS003G016082F00LogY ^ 2) * q11EdgeS003G016082F00LogH2)) = N3.frac (11181955261236344129154494194648554484131363175446245902631405443159994560511750590109912932597123) (33539058391031659529180363784590726669519567678112472183708181136753457401320665784087143111042665) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (33539058391031659529180363784590726669519567678112472183708181136753457401320665784087143111042665 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (33539058391031659529180363784590726669519567678112472183708181136753457401320665784087143111042665 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11181955261236344129154494194648554484131363175446245902631405443159994560511750590109912932597123 : Int) * 33539058391031659529180363784590726669519567678112472183708181136753457401320665784087143111042665 = (11181955261236344129154494194648554484131363175446245902631405443159994560511750590109912932597123 : Int) * 33539058391031659529180363784590726669519567678112472183708181136753457401320665784087143111042665 := rfl
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS003G016082F00LogY ^ 2) * q11EdgeS003G016082F00LogH2)) = q11EdgeS003G016082F00LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G016082F00LogY ^ 2) 1 4 q11EdgeS003G016082F00LogH2 q11EdgeS003G016082F00LogH1 q11EdgeS003G016082F00LogH2_exact hBridge32
theorem q11EdgeS003G016082F00LogH0_exact : hsum (q11EdgeS003G016082F00LogY ^ 2) 0 6 = q11EdgeS003G016082F00LogH0 := by
  have hBridge1 : q11EdgeS003G016082F00LogY = N3.frac (10299540101) (560055353989) := rfl
  have hInt2 : (560055353989 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (560055353989 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (313661999531744098212121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (10299540101 : Int) * (10299540101 : Int) * (313661999531744098212121 : Int) = (106080526292107090201 : Int) * 560055353989 * 560055353989 := rfl
  have hBridge6 : (q11EdgeS003G016082F00LogY * q11EdgeS003G016082F00LogY) = N3.frac (106080526292107090201) (313661999531744098212121) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G016082F00LogY ^ 2) = (q11EdgeS003G016082F00LogY * q11EdgeS003G016082F00LogY) := pow_two q11EdgeS003G016082F00LogY
  have hBridge8 : (q11EdgeS003G016082F00LogY ^ 2) = N3.frac (106080526292107090201) (313661999531744098212121) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G016082F00LogH0 = N3.frac (10521114305041997106442566658945823268636847215746881503363134057946911058461706979244979017197192648621412726040005234188) (10519928117342910359232911426973076594962450165931942712186834407333074604523530215003637271953142891951979623798651142465) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G016082F00LogH1 = N3.frac (11181955261236344129154494194648554484131363175446245902631405443159994560511750590109912932597123) (33539058391031659529180363784590726669519567678112472183708181136753457401320665784087143111042665) := rfl
  have hInt19 : (313661999531744098212121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (33539058391031659529180363784590726669519567678112472183708181136753457401320665784087143111042665 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (10519928117342910359232911426973076594962450165931942712186834407333074604523530215003637271953142891951979623798651142465 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (106080526292107090201 : Int) * (11181955261236344129154494194648554484131363175446245902631405443159994560511750590109912932597123 : Int) * (10519928117342910359232911426973076594962450165931942712186834407333074604523530215003637271953142891951979623798651142465 : Int) = (1186187699086747209655231972746673674397049814938791176299650613836453938176764241341745244049756669433102241354091723 : Int) * 313661999531744098212121 * 33539058391031659529180363784590726669519567678112472183708181136753457401320665784087143111042665 := rfl
  have hBridge23 : ((q11EdgeS003G016082F00LogY ^ 2) * q11EdgeS003G016082F00LogH1) = N3.frac (1186187699086747209655231972746673674397049814938791176299650613836453938176764241341745244049756669433102241354091723) (10519928117342910359232911426973076594962450165931942712186834407333074604523530215003637271953142891951979623798651142465) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (10519928117342910359232911426973076594962450165931942712186834407333074604523530215003637271953142891951979623798651142465 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (10519928117342910359232911426973076594962450165931942712186834407333074604523530215003637271953142891951979623798651142465 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 10519928117342910359232911426973076594962450165931942712186834407333074604523530215003637271953142891951979623798651142465 + (1186187699086747209655231972746673674397049814938791176299650613836453938176764241341745244049756669433102241354091723 : Int) * 1) * (10519928117342910359232911426973076594962450165931942712186834407333074604523530215003637271953142891951979623798651142465 : Int) = (10521114305041997106442566658945823268636847215746881503363134057946911058461706979244979017197192648621412726040005234188 : Int) * 1 * 10519928117342910359232911426973076594962450165931942712186834407333074604523530215003637271953142891951979623798651142465 := rfl
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS003G016082F00LogY ^ 2) * q11EdgeS003G016082F00LogH1)) = N3.frac (10521114305041997106442566658945823268636847215746881503363134057946911058461706979244979017197192648621412726040005234188) (10519928117342910359232911426973076594962450165931942712186834407333074604523530215003637271953142891951979623798651142465) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (10519928117342910359232911426973076594962450165931942712186834407333074604523530215003637271953142891951979623798651142465 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (10519928117342910359232911426973076594962450165931942712186834407333074604523530215003637271953142891951979623798651142465 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (10521114305041997106442566658945823268636847215746881503363134057946911058461706979244979017197192648621412726040005234188 : Int) * 10519928117342910359232911426973076594962450165931942712186834407333074604523530215003637271953142891951979623798651142465 = (10521114305041997106442566658945823268636847215746881503363134057946911058461706979244979017197192648621412726040005234188 : Int) * 10519928117342910359232911426973076594962450165931942712186834407333074604523530215003637271953142891951979623798651142465 := rfl
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS003G016082F00LogY ^ 2) * q11EdgeS003G016082F00LogH1)) = q11EdgeS003G016082F00LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G016082F00LogY ^ 2) 0 5 q11EdgeS003G016082F00LogH1 q11EdgeS003G016082F00LogH0 q11EdgeS003G016082F00LogH1_exact hBridge32
theorem q11EdgeS003G016082F00LogP0_exact : (q11EdgeS003G016082F00LogY ^ 2) ^ (0 : Nat) = q11EdgeS003G016082F00LogP0 := by
  have hBridge1 : q11EdgeS003G016082F00LogP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS003G016082F00LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS003G016082F00LogP1_exact : (q11EdgeS003G016082F00LogY ^ 2) ^ (1 : Nat) = q11EdgeS003G016082F00LogP1 := by
  have hBridge1 : q11EdgeS003G016082F00LogP1 = N3.frac (106080526292107090201) (313661999531744098212121) := rfl
  have hBridge2 : q11EdgeS003G016082F00LogP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS003G016082F00LogY = N3.frac (10299540101) (560055353989) := rfl
  have hInt4 : (560055353989 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (560055353989 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (313661999531744098212121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (10299540101 : Int) * (10299540101 : Int) * (313661999531744098212121 : Int) = (106080526292107090201 : Int) * 560055353989 * 560055353989 := rfl
  have hBridge8 : (q11EdgeS003G016082F00LogY * q11EdgeS003G016082F00LogY) = N3.frac (106080526292107090201) (313661999531744098212121) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G016082F00LogY ^ 2) = (q11EdgeS003G016082F00LogY * q11EdgeS003G016082F00LogY) := pow_two q11EdgeS003G016082F00LogY
  have hBridge10 : (q11EdgeS003G016082F00LogY ^ 2) = N3.frac (106080526292107090201) (313661999531744098212121) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (313661999531744098212121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (313661999531744098212121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) * (106080526292107090201 : Int) * (313661999531744098212121 : Int) = (106080526292107090201 : Int) * 1 * 313661999531744098212121 := rfl
  have hBridge15 : (q11EdgeS003G016082F00LogP0 * (q11EdgeS003G016082F00LogY ^ 2)) = N3.frac (106080526292107090201) (313661999531744098212121) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (313661999531744098212121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (313661999531744098212121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (106080526292107090201 : Int) * 313661999531744098212121 = (106080526292107090201 : Int) * 313661999531744098212121 := rfl
  have hBridge19 : (q11EdgeS003G016082F00LogP0 * (q11EdgeS003G016082F00LogY ^ 2)) = q11EdgeS003G016082F00LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G016082F00LogY ^ 2) 0 q11EdgeS003G016082F00LogP0 q11EdgeS003G016082F00LogP1 q11EdgeS003G016082F00LogP0_exact hBridge19
theorem q11EdgeS003G016082F00LogP2_exact : (q11EdgeS003G016082F00LogY ^ 2) ^ (2 : Nat) = q11EdgeS003G016082F00LogP2 := by
  have hBridge1 : q11EdgeS003G016082F00LogP2 = N3.frac (11253078058410423639029603597695150220401) (98383849950251834886084183763179783668711318641) := rfl
  have hBridge2 : q11EdgeS003G016082F00LogP1 = N3.frac (106080526292107090201) (313661999531744098212121) := rfl
  have hBridge3 : q11EdgeS003G016082F00LogY = N3.frac (10299540101) (560055353989) := rfl
  have hInt4 : (560055353989 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (560055353989 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (313661999531744098212121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (10299540101 : Int) * (10299540101 : Int) * (313661999531744098212121 : Int) = (106080526292107090201 : Int) * 560055353989 * 560055353989 := rfl
  have hBridge8 : (q11EdgeS003G016082F00LogY * q11EdgeS003G016082F00LogY) = N3.frac (106080526292107090201) (313661999531744098212121) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G016082F00LogY ^ 2) = (q11EdgeS003G016082F00LogY * q11EdgeS003G016082F00LogY) := pow_two q11EdgeS003G016082F00LogY
  have hBridge10 : (q11EdgeS003G016082F00LogY ^ 2) = N3.frac (106080526292107090201) (313661999531744098212121) := hBridge9.trans hBridge8
  have hInt11 : (313661999531744098212121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (313661999531744098212121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (98383849950251834886084183763179783668711318641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (106080526292107090201 : Int) * (106080526292107090201 : Int) * (98383849950251834886084183763179783668711318641 : Int) = (11253078058410423639029603597695150220401 : Int) * 313661999531744098212121 * 313661999531744098212121 := rfl
  have hBridge15 : (q11EdgeS003G016082F00LogP1 * (q11EdgeS003G016082F00LogY ^ 2)) = N3.frac (11253078058410423639029603597695150220401) (98383849950251834886084183763179783668711318641) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (98383849950251834886084183763179783668711318641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (98383849950251834886084183763179783668711318641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (11253078058410423639029603597695150220401 : Int) * 98383849950251834886084183763179783668711318641 = (11253078058410423639029603597695150220401 : Int) * 98383849950251834886084183763179783668711318641 := rfl
  have hBridge19 : (q11EdgeS003G016082F00LogP1 * (q11EdgeS003G016082F00LogY ^ 2)) = q11EdgeS003G016082F00LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G016082F00LogY ^ 2) 1 q11EdgeS003G016082F00LogP1 q11EdgeS003G016082F00LogP2 q11EdgeS003G016082F00LogP1_exact hBridge19
theorem q11EdgeS003G016082F00LogP3_exact : (q11EdgeS003G016082F00LogY ^ 2) ^ (3 : Nat) = q11EdgeS003G016082F00LogP3 := by
  have hBridge1 : q11EdgeS003G016082F00LogP3 = N3.frac (1193732442842340350958082043819637005250365372056919937390601) (30859275097027072654220389811085450057004888781645513203739844439447561) := rfl
  have hBridge2 : q11EdgeS003G016082F00LogP2 = N3.frac (11253078058410423639029603597695150220401) (98383849950251834886084183763179783668711318641) := rfl
  have hBridge3 : q11EdgeS003G016082F00LogY = N3.frac (10299540101) (560055353989) := rfl
  have hInt4 : (560055353989 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (560055353989 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (313661999531744098212121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (10299540101 : Int) * (10299540101 : Int) * (313661999531744098212121 : Int) = (106080526292107090201 : Int) * 560055353989 * 560055353989 := rfl
  have hBridge8 : (q11EdgeS003G016082F00LogY * q11EdgeS003G016082F00LogY) = N3.frac (106080526292107090201) (313661999531744098212121) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G016082F00LogY ^ 2) = (q11EdgeS003G016082F00LogY * q11EdgeS003G016082F00LogY) := pow_two q11EdgeS003G016082F00LogY
  have hBridge10 : (q11EdgeS003G016082F00LogY ^ 2) = N3.frac (106080526292107090201) (313661999531744098212121) := hBridge9.trans hBridge8
  have hInt11 : (98383849950251834886084183763179783668711318641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (313661999531744098212121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (30859275097027072654220389811085450057004888781645513203739844439447561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11253078058410423639029603597695150220401 : Int) * (106080526292107090201 : Int) * (30859275097027072654220389811085450057004888781645513203739844439447561 : Int) = (1193732442842340350958082043819637005250365372056919937390601 : Int) * 98383849950251834886084183763179783668711318641 * 313661999531744098212121 := rfl
  have hBridge15 : (q11EdgeS003G016082F00LogP2 * (q11EdgeS003G016082F00LogY ^ 2)) = N3.frac (1193732442842340350958082043819637005250365372056919937390601) (30859275097027072654220389811085450057004888781645513203739844439447561) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (30859275097027072654220389811085450057004888781645513203739844439447561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (30859275097027072654220389811085450057004888781645513203739844439447561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1193732442842340350958082043819637005250365372056919937390601 : Int) * 30859275097027072654220389811085450057004888781645513203739844439447561 = (1193732442842340350958082043819637005250365372056919937390601 : Int) * 30859275097027072654220389811085450057004888781645513203739844439447561 := rfl
  have hBridge19 : (q11EdgeS003G016082F00LogP2 * (q11EdgeS003G016082F00LogY ^ 2)) = q11EdgeS003G016082F00LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G016082F00LogY ^ 2) 2 q11EdgeS003G016082F00LogP2 q11EdgeS003G016082F00LogP3 q11EdgeS003G016082F00LogP2_exact hBridge19
theorem q11EdgeS003G016082F00LogP4_exact : (q11EdgeS003G016082F00LogY ^ 2) ^ (4 : Nat) = q11EdgeS003G016082F00LogP4 := by
  have hBridge1 : q11EdgeS003G016082F00LogP4 = N3.frac (126631765788678109857865536878796610990004661627729757221919658593717558876600801) (9679381931033667973789426777659661376484723716626976099194280270347318153339297484585034086881) := rfl
  have hBridge2 : q11EdgeS003G016082F00LogP3 = N3.frac (1193732442842340350958082043819637005250365372056919937390601) (30859275097027072654220389811085450057004888781645513203739844439447561) := rfl
  have hBridge3 : q11EdgeS003G016082F00LogY = N3.frac (10299540101) (560055353989) := rfl
  have hInt4 : (560055353989 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (560055353989 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (313661999531744098212121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (10299540101 : Int) * (10299540101 : Int) * (313661999531744098212121 : Int) = (106080526292107090201 : Int) * 560055353989 * 560055353989 := rfl
  have hBridge8 : (q11EdgeS003G016082F00LogY * q11EdgeS003G016082F00LogY) = N3.frac (106080526292107090201) (313661999531744098212121) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G016082F00LogY ^ 2) = (q11EdgeS003G016082F00LogY * q11EdgeS003G016082F00LogY) := pow_two q11EdgeS003G016082F00LogY
  have hBridge10 : (q11EdgeS003G016082F00LogY ^ 2) = N3.frac (106080526292107090201) (313661999531744098212121) := hBridge9.trans hBridge8
  have hInt11 : (30859275097027072654220389811085450057004888781645513203739844439447561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (313661999531744098212121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (9679381931033667973789426777659661376484723716626976099194280270347318153339297484585034086881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1193732442842340350958082043819637005250365372056919937390601 : Int) * (106080526292107090201 : Int) * (9679381931033667973789426777659661376484723716626976099194280270347318153339297484585034086881 : Int) = (126631765788678109857865536878796610990004661627729757221919658593717558876600801 : Int) * 30859275097027072654220389811085450057004888781645513203739844439447561 * 313661999531744098212121 := rfl
  have hBridge15 : (q11EdgeS003G016082F00LogP3 * (q11EdgeS003G016082F00LogY ^ 2)) = N3.frac (126631765788678109857865536878796610990004661627729757221919658593717558876600801) (9679381931033667973789426777659661376484723716626976099194280270347318153339297484585034086881) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (9679381931033667973789426777659661376484723716626976099194280270347318153339297484585034086881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (9679381931033667973789426777659661376484723716626976099194280270347318153339297484585034086881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (126631765788678109857865536878796610990004661627729757221919658593717558876600801 : Int) * 9679381931033667973789426777659661376484723716626976099194280270347318153339297484585034086881 = (126631765788678109857865536878796610990004661627729757221919658593717558876600801 : Int) * 9679381931033667973789426777659661376484723716626976099194280270347318153339297484585034086881 := rfl
  have hBridge19 : (q11EdgeS003G016082F00LogP3 * (q11EdgeS003G016082F00LogY ^ 2)) = q11EdgeS003G016082F00LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G016082F00LogY ^ 2) 3 q11EdgeS003G016082F00LogP3 q11EdgeS003G016082F00LogP4 q11EdgeS003G016082F00LogP3_exact hBridge19
theorem q11EdgeS003G016082F00LogP5_exact : (q11EdgeS003G016082F00LogY ^ 2) ^ (5 : Nat) = q11EdgeS003G016082F00LogP5 := by
  have hBridge1 : q11EdgeS003G016082F00LogP5 = N3.frac (13433164360161815369953463930180858411221008898711988435455275789037095828275961844786084405975851001) (3036054290719454649129267367091796997103160221048179714916835326791652122517613337663387380073057111674452993881284601) := rfl
  have hBridge2 : q11EdgeS003G016082F00LogP4 = N3.frac (126631765788678109857865536878796610990004661627729757221919658593717558876600801) (9679381931033667973789426777659661376484723716626976099194280270347318153339297484585034086881) := rfl
  have hBridge3 : q11EdgeS003G016082F00LogY = N3.frac (10299540101) (560055353989) := rfl
  have hInt4 : (560055353989 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (560055353989 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (313661999531744098212121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (10299540101 : Int) * (10299540101 : Int) * (313661999531744098212121 : Int) = (106080526292107090201 : Int) * 560055353989 * 560055353989 := rfl
  have hBridge8 : (q11EdgeS003G016082F00LogY * q11EdgeS003G016082F00LogY) = N3.frac (106080526292107090201) (313661999531744098212121) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G016082F00LogY ^ 2) = (q11EdgeS003G016082F00LogY * q11EdgeS003G016082F00LogY) := pow_two q11EdgeS003G016082F00LogY
  have hBridge10 : (q11EdgeS003G016082F00LogY ^ 2) = N3.frac (106080526292107090201) (313661999531744098212121) := hBridge9.trans hBridge8
  have hInt11 : (9679381931033667973789426777659661376484723716626976099194280270347318153339297484585034086881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (313661999531744098212121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (3036054290719454649129267367091796997103160221048179714916835326791652122517613337663387380073057111674452993881284601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (126631765788678109857865536878796610990004661627729757221919658593717558876600801 : Int) * (106080526292107090201 : Int) * (3036054290719454649129267367091796997103160221048179714916835326791652122517613337663387380073057111674452993881284601 : Int) = (13433164360161815369953463930180858411221008898711988435455275789037095828275961844786084405975851001 : Int) * 9679381931033667973789426777659661376484723716626976099194280270347318153339297484585034086881 * 313661999531744098212121 := rfl
  have hBridge15 : (q11EdgeS003G016082F00LogP4 * (q11EdgeS003G016082F00LogY ^ 2)) = N3.frac (13433164360161815369953463930180858411221008898711988435455275789037095828275961844786084405975851001) (3036054290719454649129267367091796997103160221048179714916835326791652122517613337663387380073057111674452993881284601) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (3036054290719454649129267367091796997103160221048179714916835326791652122517613337663387380073057111674452993881284601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (3036054290719454649129267367091796997103160221048179714916835326791652122517613337663387380073057111674452993881284601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (13433164360161815369953463930180858411221008898711988435455275789037095828275961844786084405975851001 : Int) * 3036054290719454649129267367091796997103160221048179714916835326791652122517613337663387380073057111674452993881284601 = (13433164360161815369953463930180858411221008898711988435455275789037095828275961844786084405975851001 : Int) * 3036054290719454649129267367091796997103160221048179714916835326791652122517613337663387380073057111674452993881284601 := rfl
  have hBridge19 : (q11EdgeS003G016082F00LogP4 * (q11EdgeS003G016082F00LogY ^ 2)) = q11EdgeS003G016082F00LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G016082F00LogY ^ 2) 4 q11EdgeS003G016082F00LogP4 q11EdgeS003G016082F00LogP5 q11EdgeS003G016082F00LogP4_exact hBridge19
theorem q11EdgeS003G016082F00LogP6_exact : (q11EdgeS003G016082F00LogY ^ 2) ^ (6 : Nat) = q11EdgeS003G016082F00LogP6 := by
  have hBridge1 : q11EdgeS003G016082F00LogP6 = N3.frac (1424997145094341372998193902462517408819588900396193252661299183811723270385510103696125384181278936609693937776843141201) (952294859513995244377386667422330063756586244749861540205329073654598536428703830372845907974233868529001485690632721097877241755126868848721) := rfl
  have hBridge2 : q11EdgeS003G016082F00LogP5 = N3.frac (13433164360161815369953463930180858411221008898711988435455275789037095828275961844786084405975851001) (3036054290719454649129267367091796997103160221048179714916835326791652122517613337663387380073057111674452993881284601) := rfl
  have hBridge3 : q11EdgeS003G016082F00LogY = N3.frac (10299540101) (560055353989) := rfl
  have hInt4 : (560055353989 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (560055353989 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (313661999531744098212121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (10299540101 : Int) * (10299540101 : Int) * (313661999531744098212121 : Int) = (106080526292107090201 : Int) * 560055353989 * 560055353989 := rfl
  have hBridge8 : (q11EdgeS003G016082F00LogY * q11EdgeS003G016082F00LogY) = N3.frac (106080526292107090201) (313661999531744098212121) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G016082F00LogY ^ 2) = (q11EdgeS003G016082F00LogY * q11EdgeS003G016082F00LogY) := pow_two q11EdgeS003G016082F00LogY
  have hBridge10 : (q11EdgeS003G016082F00LogY ^ 2) = N3.frac (106080526292107090201) (313661999531744098212121) := hBridge9.trans hBridge8
  have hInt11 : (3036054290719454649129267367091796997103160221048179714916835326791652122517613337663387380073057111674452993881284601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (313661999531744098212121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (952294859513995244377386667422330063756586244749861540205329073654598536428703830372845907974233868529001485690632721097877241755126868848721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (13433164360161815369953463930180858411221008898711988435455275789037095828275961844786084405975851001 : Int) * (106080526292107090201 : Int) * (952294859513995244377386667422330063756586244749861540205329073654598536428703830372845907974233868529001485690632721097877241755126868848721 : Int) = (1424997145094341372998193902462517408819588900396193252661299183811723270385510103696125384181278936609693937776843141201 : Int) * 3036054290719454649129267367091796997103160221048179714916835326791652122517613337663387380073057111674452993881284601 * 313661999531744098212121 := rfl
  have hBridge15 : (q11EdgeS003G016082F00LogP5 * (q11EdgeS003G016082F00LogY ^ 2)) = N3.frac (1424997145094341372998193902462517408819588900396193252661299183811723270385510103696125384181278936609693937776843141201) (952294859513995244377386667422330063756586244749861540205329073654598536428703830372845907974233868529001485690632721097877241755126868848721) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (952294859513995244377386667422330063756586244749861540205329073654598536428703830372845907974233868529001485690632721097877241755126868848721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (952294859513995244377386667422330063756586244749861540205329073654598536428703830372845907974233868529001485690632721097877241755126868848721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1424997145094341372998193902462517408819588900396193252661299183811723270385510103696125384181278936609693937776843141201 : Int) * 952294859513995244377386667422330063756586244749861540205329073654598536428703830372845907974233868529001485690632721097877241755126868848721 = (1424997145094341372998193902462517408819588900396193252661299183811723270385510103696125384181278936609693937776843141201 : Int) * 952294859513995244377386667422330063756586244749861540205329073654598536428703830372845907974233868529001485690632721097877241755126868848721 := rfl
  have hBridge19 : (q11EdgeS003G016082F00LogP5 * (q11EdgeS003G016082F00LogY ^ 2)) = q11EdgeS003G016082F00LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G016082F00LogY ^ 2) 5 q11EdgeS003G016082F00LogP5 q11EdgeS003G016082F00LogP6 q11EdgeS003G016082F00LogP5_exact hBridge19
def q11EdgeS003G016082F00LogPositive : QI := ⟨((290851903941 : Rat) / 137438953472), ((1163407615765 : Rat) / 549755813888)⟩
theorem q11EdgeS003G016082F00LogPositive_exact : logPos q11EdgeS003G016082F00LogArgument q11EdgeS003G016082F00LogK = q11EdgeS003G016082F00LogPositive := by
  refine q11LogPos082_exact q11EdgeS003G016082F00LogArgument q11EdgeS003G016082F00LogK q11EdgeS003G016082F00LogDown q11EdgeS003G016082F00LogUp q11EdgeS003G016082F00LogY q11EdgeS003G016082F00LogH0 q11EdgeS003G016082F00LogP6 q11EdgeS003G016082F00LogPositive
    q11EdgeS003G016082F00LogDown_exact q11EdgeS003G016082F00LogUp_exact q11EdgeS003G016082F00LogY_exact q11EdgeS003G016082F00LogH0_exact q11EdgeS003G016082F00LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G016082F00LogDown = N3.frac (285177447045) (274877906944) := rfl
  have hBridge5 : q11EdgeS003G016082F00LogUp = N3.frac (1140709788181) (1099511627776) := rfl
  have hBridge6 : q11EdgeS003G016082F00LogY = N3.frac (10299540101) (560055353989) := rfl
  have hBridge7 : q11EdgeS003G016082F00LogH0 = N3.frac (10521114305041997106442566658945823268636847215746881503363134057946911058461706979244979017197192648621412726040005234188) (10519928117342910359232911426973076594962450165931942712186834407333074604523530215003637271953142891951979623798651142465) := rfl
  have hBridge8 : q11EdgeS003G016082F00LogP6 = N3.frac (1424997145094341372998193902462517408819588900396193252661299183811723270385510103696125384181278936609693937776843141201) (952294859513995244377386667422330063756586244749861540205329073654598536428703830372845907974233868529001485690632721097877241755126868848721) := rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : 0 < (274877906944 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 274877906943 rfl
  have hInt11 : (0 : Int) * 274877906944 < (285177447045 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 285177447044 rfl
  have hBridge12 : (0 : Rat) < q11EdgeS003G016082F00LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt14 : 0 < (560055353989 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 560055353988 rfl
  have hInt15 : (0 : Int) * 560055353989 ≤ (10299540101 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 10299540101 rfl
  have hBridge16 : (0 : Rat) ≤ q11EdgeS003G016082F00LogY := by simpa only [hBridge1, hBridge6] using N3.le hInt13 hInt14 hInt15
  have hInt17 : (560055353989 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (10519928117342910359232911426973076594962450165931942712186834407333074604523530215003637271953142891951979623798651142465 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (5891742065697317991339683363732489535164105801843785963756266288304250115064171895243799351266271703773265127395868614453954845042885 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (10299540101 : Int) * (10521114305041997106442566658945823268636847215746881503363134057946911058461706979244979017197192648621412726040005234188 : Int) * (5891742065697317991339683363732489535164105801843785963756266288304250115064171895243799351266271703773265127395868614453954845042885 : Int) = (108362638691984795686931180757178097141784103504795204709583765594863068175706706405645236090526054309098642739120760839769202172988 : Int) * 560055353989 * 10519928117342910359232911426973076594962450165931942712186834407333074604523530215003637271953142891951979623798651142465 := rfl
  have hBridge21 : (q11EdgeS003G016082F00LogY * q11EdgeS003G016082F00LogH0) = N3.frac (108362638691984795686931180757178097141784103504795204709583765594863068175706706405645236090526054309098642739120760839769202172988) (5891742065697317991339683363732489535164105801843785963756266288304250115064171895243799351266271703773265127395868614453954845042885) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (5891742065697317991339683363732489535164105801843785963756266288304250115064171895243799351266271703773265127395868614453954845042885 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (5891742065697317991339683363732489535164105801843785963756266288304250115064171895243799351266271703773265127395868614453954845042885 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (2 : Int) * (108362638691984795686931180757178097141784103504795204709583765594863068175706706405645236090526054309098642739120760839769202172988 : Int) * (5891742065697317991339683363732489535164105801843785963756266288304250115064171895243799351266271703773265127395868614453954845042885 : Int) = (216725277383969591373862361514356194283568207009590409419167531189726136351413412811290472181052108618197285478241521679538404345976 : Int) * 1 * 5891742065697317991339683363732489535164105801843785963756266288304250115064171895243799351266271703773265127395868614453954845042885 := rfl
  have hBridge26 : ((2 : Rat) * (q11EdgeS003G016082F00LogY * q11EdgeS003G016082F00LogH0)) = N3.frac (216725277383969591373862361514356194283568207009590409419167531189726136351413412811290472181052108618197285478241521679538404345976) (5891742065697317991339683363732489535164105801843785963756266288304250115064171895243799351266271703773265127395868614453954845042885) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge21).trans (N3.mul hInt22 hInt23 hInt24 hInt25)
  have hInt27 : (560055353989 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (952294859513995244377386667422330063756586244749861540205329073654598536428703830372845907974233868529001485690632721097877241755126868848721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (533337834647015631089439851929942078020391848433591897658432330089859637237259035579904424843859667130082813781174226755857947347634510188675616544898069 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (10299540101 : Int) * (1424997145094341372998193902462517408819588900396193252661299183811723270385510103696125384181278936609693937776843141201 : Int) * (533337834647015631089439851929942078020391848433591897658432330089859637237259035579904424843859667130082813781174226755857947347634510188675616544898069 : Int) = (14676815239709684399378296698986380701547966953965087193530675914427413857250427042358911712699113461078179697469194721986504801301 : Int) * 560055353989 * 952294859513995244377386667422330063756586244749861540205329073654598536428703830372845907974233868529001485690632721097877241755126868848721 := rfl
  have hBridge31 : (q11EdgeS003G016082F00LogY * q11EdgeS003G016082F00LogP6) = N3.frac (14676815239709684399378296698986380701547966953965087193530675914427413857250427042358911712699113461078179697469194721986504801301) (533337834647015631089439851929942078020391848433591897658432330089859637237259035579904424843859667130082813781174226755857947347634510188675616544898069) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge8).trans (N3.mul hInt27 hInt28 hInt29 hInt30)
  have hInt32 : (560055353989 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (560055353989 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (313661999531744098212121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (10299540101 : Int) * (10299540101 : Int) * (313661999531744098212121 : Int) = (106080526292107090201 : Int) * 560055353989 * 560055353989 := rfl
  have hBridge36 : (q11EdgeS003G016082F00LogY * q11EdgeS003G016082F00LogY) = N3.frac (106080526292107090201) (313661999531744098212121) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt32 hInt33 hInt34 hInt35)
  have hBridge37 : (q11EdgeS003G016082F00LogY ^ 2) = (q11EdgeS003G016082F00LogY * q11EdgeS003G016082F00LogY) := pow_two q11EdgeS003G016082F00LogY
  have hBridge38 : (q11EdgeS003G016082F00LogY ^ 2) = N3.frac (106080526292107090201) (313661999531744098212121) := hBridge37.trans hBridge36
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (313661999531744098212121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (313661999531744098212121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((1 : Int) * 313661999531744098212121 - (106080526292107090201 : Int) * 1) * (313661999531744098212121 : Int) = (313555919005451991121920 : Int) * 1 * 313661999531744098212121 := rfl
  have hBridge43 : ((1 : Rat) - (q11EdgeS003G016082F00LogY ^ 2)) = N3.frac (313555919005451991121920) (313661999531744098212121) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge38).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (533337834647015631089439851929942078020391848433591897658432330089859637237259035579904424843859667130082813781174226755857947347634510188675616544898069 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (313661999531744098212121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (533157459726638569709833430691743453824622645186128200515672338204640107109207597502532247694616338273407065942330162726574057165141164152993182782586880 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (313555919005451991121920 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt48 : (14676815239709684399378296698986380701547966953965087193530675914427413857250427042358911712699113461078179697469194721986504801301 : Int) * 313661999531744098212121 * (533157459726638569709833430691743453824622645186128200515672338204640107109207597502532247694616338273407065942330162726574057165141164152993182782586880 : Int) = (14676815239709684399378296698986380701547966953965087193530675914427413857250427042358911712699113461078179697469194721986504801301 : Int) * 533337834647015631089439851929942078020391848433591897658432330089859637237259035579904424843859667130082813781174226755857947347634510188675616544898069 * (313555919005451991121920 : Int) := rfl
  have hBridge49 : ((q11EdgeS003G016082F00LogY * q11EdgeS003G016082F00LogP6) / ((1 : Rat) - (q11EdgeS003G016082F00LogY ^ 2))) = N3.frac (14676815239709684399378296698986380701547966953965087193530675914427413857250427042358911712699113461078179697469194721986504801301) (533157459726638569709833430691743453824622645186128200515672338204640107109207597502532247694616338273407065942330162726574057165141164152993182782586880) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge31 hBridge43).trans (N3.div hInt44 hInt47 hInt45 hInt46 hInt48)
  have hInt50 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (533157459726638569709833430691743453824622645186128200515672338204640107109207597502532247694616338273407065942330162726574057165141164152993182782586880 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt52 : (266578729863319284854916715345871726912311322593064100257836169102320053554603798751266123847308169136703532971165081363287028582570582076496591391293440 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt53 : (2 : Int) * (14676815239709684399378296698986380701547966953965087193530675914427413857250427042358911712699113461078179697469194721986504801301 : Int) * (266578729863319284854916715345871726912311322593064100257836169102320053554603798751266123847308169136703532971165081363287028582570582076496591391293440 : Int) = (14676815239709684399378296698986380701547966953965087193530675914427413857250427042358911712699113461078179697469194721986504801301 : Int) * 1 * 533157459726638569709833430691743453824622645186128200515672338204640107109207597502532247694616338273407065942330162726574057165141164152993182782586880 := rfl
  have hBridge54 : ((2 : Rat) * ((q11EdgeS003G016082F00LogY * q11EdgeS003G016082F00LogP6) / ((1 : Rat) - (q11EdgeS003G016082F00LogY ^ 2)))) = N3.frac (14676815239709684399378296698986380701547966953965087193530675914427413857250427042358911712699113461078179697469194721986504801301) (266578729863319284854916715345871726912311322593064100257836169102320053554603798751266123847308169136703532971165081363287028582570582076496591391293440) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge49).trans (N3.mul hInt50 hInt51 hInt52 hInt53)
  have hInt55 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge56 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt55
  have hBridge57 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge56, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge58 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge56, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hBridge60 : (q11EdgeS003G016082F00LogK : Rat) = (3 : Rat) := by simp only [q11EdgeS003G016082F00LogK, Int.cast_ofNat]
  have hBridge61 : (q11EdgeS003G016082F00LogK : Rat) = N3.frac (3) (1) := hBridge60.trans hBridge59
  have hInt62 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt63 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt64 : (0 : Int) * 1 ≤ (3 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3 rfl
  have hBridge65 : (0 : Rat) ≤ (q11EdgeS003G016082F00LogK : Rat) := by simpa only [hBridge1, hBridge61] using N3.le hInt62 hInt63 hInt64
  have hInt66 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt67 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt68 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : ((1140709788181 : Int) * 274877906944 - (285177447045 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 274877906944 := rfl
  have hBridge70 : (q11EdgeS003G016082F00LogUp - q11EdgeS003G016082F00LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt66 hInt67 hInt68 hInt69)
  have hInt71 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt72 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt73 : (1140709788180 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (285177447045 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (1 : Int) * 274877906944 * (1140709788180 : Int) = (1 : Int) * 1099511627776 * (285177447045 : Int) := rfl
  have hBridge76 : ((q11EdgeS003G016082F00LogUp - q11EdgeS003G016082F00LogDown) / q11EdgeS003G016082F00LogDown) = N3.frac (1) (1140709788180) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge70 hBridge4).trans (N3.div hInt71 hInt74 hInt72 hInt73 hInt75)
  have hInt77 : (5891742065697317991339683363732489535164105801843785963756266288304250115064171895243799351266271703773265127395868614453954845042885 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt78 : (266578729863319284854916715345871726912311322593064100257836169102320053554603798751266123847308169136703532971165081363287028582570582076496591391293440 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt79 : (2280729133275064992647620786848013663583107982185103968872598335653182680411610278205276837360303224836241337642190140552566800095326091098915281903288320 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt80 : ((216725277383969591373862361514356194283568207009590409419167531189726136351413412811290472181052108618197285478241521679538404345976 : Int) * 266578729863319284854916715345871726912311322593064100257836169102320053554603798751266123847308169136703532971165081363287028582570582076496591391293440 - (14676815239709684399378296698986380701547966953965087193530675914427413857250427042358911712699113461078179697469194721986504801301 : Int) * 5891742065697317991339683363732489535164105801843785963756266288304250115064171895243799351266271703773265127395868614453954845042885) * (2280729133275064992647620786848013663583107982185103968872598335653182680411610278205276837360303224836241337642190140552566800095326091098915281903288320 : Int) = (83895671014619858493058304431642651715500493345443159926304523050140300384764300752330450506831785787570992034935403823806460003361718148566145454079479 : Int) * 5891742065697317991339683363732489535164105801843785963756266288304250115064171895243799351266271703773265127395868614453954845042885 * 266578729863319284854916715345871726912311322593064100257836169102320053554603798751266123847308169136703532971165081363287028582570582076496591391293440 := rfl
  have hBridge81 : (((2 : Rat) * (q11EdgeS003G016082F00LogY * q11EdgeS003G016082F00LogH0)) - ((2 : Rat) * ((q11EdgeS003G016082F00LogY * q11EdgeS003G016082F00LogP6) / ((1 : Rat) - (q11EdgeS003G016082F00LogY ^ 2))))) = N3.frac (83895671014619858493058304431642651715500493345443159926304523050140300384764300752330450506831785787570992034935403823806460003361718148566145454079479) (2280729133275064992647620786848013663583107982185103968872598335653182680411610278205276837360303224836241337642190140552566800095326091098915281903288320) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge26 hBridge54).trans (N3.sub hInt77 hInt78 hInt79 hInt80)
  have hInt82 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt83 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt84 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt85 : (3 : Int) * (693147180559945309417 : Int) * (1000000000000000000000 : Int) = (2079441541679835928251 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge86 : ((q11EdgeS003G016082F00LogK : Rat) * L2.lo) = N3.frac (2079441541679835928251) (1000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge61 hBridge57).trans (N3.mul hInt82 hInt83 hInt84 hInt85)
  have hInt87 : (2280729133275064992647620786848013663583107982185103968872598335653182680411610278205276837360303224836241337642190140552566800095326091098915281903288320 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (217507279708391665711175993618775717123328016489515683066615899625128047982369449444320377098112413867591985477656377845055274972469910726443794432000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt90 : ((83895671014619858493058304431642651715500493345443159926304523050140300384764300752330450506831785787570992034935403823806460003361718148566145454079479 : Int) * 1000000000000000000000 + (2079441541679835928251 : Int) * 2280729133275064992647620786848013663583107982185103968872598335653182680411610278205276837360303224836241337642190140552566800095326091098915281903288320) * (217507279708391665711175993618775717123328016489515683066615899625128047982369449444320377098112413867591985477656377845055274972469910726443794432000000000000000000000 : Int) = (460294587713836382969716362419839714515617038614977813144334236793353732525964051045899713493374236004026932833184000353935127277585979511670273886897393745425460532807 : Int) * 2280729133275064992647620786848013663583107982185103968872598335653182680411610278205276837360303224836241337642190140552566800095326091098915281903288320 * 1000000000000000000000 := rfl
  have hBridge91 : ((((2 : Rat) * (q11EdgeS003G016082F00LogY * q11EdgeS003G016082F00LogH0)) - ((2 : Rat) * ((q11EdgeS003G016082F00LogY * q11EdgeS003G016082F00LogP6) / ((1 : Rat) - (q11EdgeS003G016082F00LogY ^ 2))))) + ((q11EdgeS003G016082F00LogK : Rat) * L2.lo)) = N3.frac (460294587713836382969716362419839714515617038614977813144334236793353732525964051045899713493374236004026932833184000353935127277585979511670273886897393745425460532807) (217507279708391665711175993618775717123328016489515683066615899625128047982369449444320377098112413867591985477656377845055274972469910726443794432000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge81 hBridge86).trans (N3.add hInt87 hInt88 hInt89 hInt90)
  have hInt92 : (5891742065697317991339683363732489535164105801843785963756266288304250115064171895243799351266271703773265127395868614453954845042885 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (266578729863319284854916715345871726912311322593064100257836169102320053554603798751266123847308169136703532971165081363287028582570582076496591391293440 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (4105312439895116986765717416326424594449594367933187143970677004175728824740898500769498307248545804705234407755942252994620240171586963978047507425918976 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt95 : ((216725277383969591373862361514356194283568207009590409419167531189726136351413412811290472181052108618197285478241521679538404345976 : Int) * 266578729863319284854916715345871726912311322593064100257836169102320053554603798751266123847308169136703532971165081363287028582570582076496591391293440 + (14676815239709684399378296698986380701547966953965087193530675914427413857250427042358911712699113461078179697469194721986504801301 : Int) * 5891742065697317991339683363732489535164105801843785963756266288304250115064171895243799351266271703773265127395868614453954845042885) * (4105312439895116986765717416326424594449594367933187143970677004175728824740898500769498307248545804705234407755942252994620240171586963978047507425918976 : Int) = (151012207826315745287956993886339831367401739560126468392955818872434665378136486172359175259100527570532440143634859577452835940733143864856246165223133 : Int) * 5891742065697317991339683363732489535164105801843785963756266288304250115064171895243799351266271703773265127395868614453954845042885 * 266578729863319284854916715345871726912311322593064100257836169102320053554603798751266123847308169136703532971165081363287028582570582076496591391293440 := rfl
  have hBridge96 : (((2 : Rat) * (q11EdgeS003G016082F00LogY * q11EdgeS003G016082F00LogH0)) + ((2 : Rat) * ((q11EdgeS003G016082F00LogY * q11EdgeS003G016082F00LogP6) / ((1 : Rat) - (q11EdgeS003G016082F00LogY ^ 2))))) = N3.frac (151012207826315745287956993886339831367401739560126468392955818872434665378136486172359175259100527570532440143634859577452835940733143864856246165223133) (4105312439895116986765717416326424594449594367933187143970677004175728824740898500769498307248545804705234407755942252994620240171586963978047507425918976) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge26 hBridge54).trans (N3.add hInt92 hInt93 hInt94 hInt95)
  have hInt97 : (4105312439895116986765717416326424594449594367933187143970677004175728824740898500769498307248545804705234407755942252994620240171586963978047507425918976 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (1140709788180 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (6842187399825194977942862360544040990749323946555311906617795006959548041234830834615830512080909674508724012926570421657700400285978273296745845709864960 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt100 : ((151012207826315745287956993886339831367401739560126468392955818872434665378136486172359175259100527570532440143634859577452835940733143864856246165223133 : Int) * 1140709788180 + (1 : Int) * 4105312439895116986765717416326424594449594367933187143970677004175728824740898500769498307248545804705234407755942252994620240171586963978047507425918976) * (6842187399825194977942862360544040990749323946555311906617795006959548041234830834615830512080909674508724012926570421657700400285978273296745845709864960 : Int) = (251687013049857759655012759104247298506967655425974828397030759979132028672795550800925702227424009633370280987375165611915326116236441305384395766924827 : Int) * 4105312439895116986765717416326424594449594367933187143970677004175728824740898500769498307248545804705234407755942252994620240171586963978047507425918976 * 1140709788180 := rfl
  have hBridge101 : ((((2 : Rat) * (q11EdgeS003G016082F00LogY * q11EdgeS003G016082F00LogH0)) + ((2 : Rat) * ((q11EdgeS003G016082F00LogY * q11EdgeS003G016082F00LogP6) / ((1 : Rat) - (q11EdgeS003G016082F00LogY ^ 2))))) + ((q11EdgeS003G016082F00LogUp - q11EdgeS003G016082F00LogDown) / q11EdgeS003G016082F00LogDown)) = N3.frac (251687013049857759655012759104247298506967655425974828397030759979132028672795550800925702227424009633370280987375165611915326116236441305384395766924827) (6842187399825194977942862360544040990749323946555311906617795006959548041234830834615830512080909674508724012926570421657700400285978273296745845709864960) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge96 hBridge76).trans (N3.add hInt97 hInt98 hInt99 hInt100)
  have hInt102 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt105 : (3 : Int) * (693147180559945309418 : Int) * (500000000000000000000 : Int) = (1039720770839917964127 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge106 : ((q11EdgeS003G016082F00LogK : Rat) * L2.hi) = N3.frac (1039720770839917964127) (500000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge61 hBridge58).trans (N3.mul hInt102 hInt103 hInt104 hInt105)
  have hInt107 : (6842187399825194977942862360544040990749323946555311906617795006959548041234830834615830512080909674508724012926570421657700400285978273296745845709864960 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (652521839125174997133527980856327151369984049468547049199847698875384143947108348332961131294337241602775956432969133535165824917409732179331383296000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt110 : ((251687013049857759655012759104247298506967655425974828397030759979132028672795550800925702227424009633370280987375165611915326116236441305384395766924827 : Int) * 500000000000000000000 + (1039720770839917964127 : Int) * 6842187399825194977942862360544040990749323946555311906617795006959548041234830834615830512080909674508724012926570421657700400285978273296745845709864960) * (652521839125174997133527980856327151369984049468547049199847698875384143947108348332961131294337241602775956432969133535165824917409732179331383296000000000000000000000 : Int) = (1380883763142081180330463747141949690144741470237106965394913450533219105372687764859196961794994795946050753602359206563745357394370162935021794695125958551405684342059 : Int) * 6842187399825194977942862360544040990749323946555311906617795006959548041234830834615830512080909674508724012926570421657700400285978273296745845709864960 * 500000000000000000000 := rfl
  have hBridge111 : (((((2 : Rat) * (q11EdgeS003G016082F00LogY * q11EdgeS003G016082F00LogH0)) + ((2 : Rat) * ((q11EdgeS003G016082F00LogY * q11EdgeS003G016082F00LogP6) / ((1 : Rat) - (q11EdgeS003G016082F00LogY ^ 2))))) + ((q11EdgeS003G016082F00LogUp - q11EdgeS003G016082F00LogDown) / q11EdgeS003G016082F00LogDown)) + ((q11EdgeS003G016082F00LogK : Rat) * L2.hi)) = N3.frac (1380883763142081180330463747141949690144741470237106965394913450533219105372687764859196961794994795946050753602359206563745357394370162935021794695125958551405684342059) (652521839125174997133527980856327151369984049468547049199847698875384143947108348332961131294337241602775956432969133535165824917409732179331383296000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge101 hBridge106).trans (N3.add hInt107 hInt108 hInt109 hInt110)
  have hInt112 : 0 < (217507279708391665711175993618775717123328016489515683066615899625128047982369449444320377098112413867591985477656377845055274972469910726443794432000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt113 : (2326815231528 : Int) * 217507279708391665711175993618775717123328016489515683066615899625128047982369449444320377098112413867591985477656377845055274972469910726443794432000000000000000000000 ≤ (460294587713836382969716362419839714515617038614977813144334236793353732525964051045899713493374236004026932833184000353935127277585979511670273886897393745425460532807 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 16241940509414188032448017856512682653467985216761994778665615044386178316140091399232574436034985328521211706432575059020579708160216601382663228749464101068820447232 rfl
  have hInt114 : (460294587713836382969716362419839714515617038614977813144334236793353732525964051045899713493374236004026932833184000353935127277585979511670273886897393745425460532807 : Int) * 1099511627776 < ((2326815231528 : Int)+1) * 217507279708391665711175993618775717123328016489515683066615899625128047982369449444320377098112413867591985477656377845055274972469910726443794432000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 201265339198977477678727975762263034469860031272753688287950284580741869666229358045087802662077428539070773771223802786034695264309694125061131203250535898931179552767 rfl
  have hBridge115 : (rdn ((((2 : Rat) * (q11EdgeS003G016082F00LogY * q11EdgeS003G016082F00LogH0)) - ((2 : Rat) * ((q11EdgeS003G016082F00LogY * q11EdgeS003G016082F00LogP6) / ((1 : Rat) - (q11EdgeS003G016082F00LogY ^ 2))))) + ((q11EdgeS003G016082F00LogK : Rat) * L2.lo))) = N3.frac (2326815231528) 1099511627776 := root129_rdn_cert (2326815231528 : Int) hInt112 hBridge91 hInt113 hInt114
  have hInt116 : 0 < (652521839125174997133527980856327151369984049468547049199847698875384143947108348332961131294337241602775956432969133535165824917409732179331383296000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt117 : ((2326815231530 : Int)-1) * 652521839125174997133527980856327151369984049468547049199847698875384143947108348332961131294337241602775956432969133535165824917409732179331383296000000000000000000000 < (1380883763142081180330463747141949690144741470237106965394913450533219105372687764859196961794994795946050753602359206563745357394370162935021794695125958551405684342059 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 25159181591768116186831145825053381898644511215613016151763892480016016127047012617334633520881855347975627226094247235812543163320830976741200624370963876526669430783 rfl
  have hInt118 : (1380883763142081180330463747141949690144741470237106965394913450533219105372687764859196961794994795946050753602359206563745357394370162935021794695125958551405684342059 : Int) * 1099511627776 ≤ (2326815231530 : Int) * 652521839125174997133527980856327151369984049468547049199847698875384143947108348332961131294337241602775956432969133535165824917409732179331383296000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 627362657533406880946696835031273769471339538252934033048083806395368127820061335715626497773455386254800329206874886299353281754088901202590182671629036123473330569216 rfl
  have hBridge119 : (rup (((((2 : Rat) * (q11EdgeS003G016082F00LogY * q11EdgeS003G016082F00LogH0)) + ((2 : Rat) * ((q11EdgeS003G016082F00LogY * q11EdgeS003G016082F00LogP6) / ((1 : Rat) - (q11EdgeS003G016082F00LogY ^ 2))))) + ((q11EdgeS003G016082F00LogUp - q11EdgeS003G016082F00LogDown) / q11EdgeS003G016082F00LogDown)) + ((q11EdgeS003G016082F00LogK : Rat) * L2.hi))) = N3.frac (2326815231530) 1099511627776 := root129_rup_cert (2326815231530 : Int) hInt116 hBridge111 hInt117 hInt118
  have hBridge120 : q11EdgeS003G016082F00LogPositive.lo = N3.frac (290851903941) (137438953472) := rfl
  have hBridge121 : q11EdgeS003G016082F00LogPositive.hi = N3.frac (1163407615765) (549755813888) := rfl
  have hInt122 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt123 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt124 : (2326815231528 : Int) * 137438953472 = (290851903941 : Int) * 1099511627776 := rfl
  have hBridge125 : (rdn ((((2 : Rat) * (q11EdgeS003G016082F00LogY * q11EdgeS003G016082F00LogH0)) - ((2 : Rat) * ((q11EdgeS003G016082F00LogY * q11EdgeS003G016082F00LogP6) / ((1 : Rat) - (q11EdgeS003G016082F00LogY ^ 2))))) + ((q11EdgeS003G016082F00LogK : Rat) * L2.lo))) = q11EdgeS003G016082F00LogPositive.lo := by simpa only [hBridge115, hBridge120] using N3.eq hInt122 hInt123 hInt124
  have hInt126 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt127 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt128 : (2326815231530 : Int) * 549755813888 = (1163407615765 : Int) * 1099511627776 := rfl
  have hBridge129 : (rup (((((2 : Rat) * (q11EdgeS003G016082F00LogY * q11EdgeS003G016082F00LogH0)) + ((2 : Rat) * ((q11EdgeS003G016082F00LogY * q11EdgeS003G016082F00LogP6) / ((1 : Rat) - (q11EdgeS003G016082F00LogY ^ 2))))) + ((q11EdgeS003G016082F00LogUp - q11EdgeS003G016082F00LogDown) / q11EdgeS003G016082F00LogDown)) + ((q11EdgeS003G016082F00LogK : Rat) * L2.hi))) = q11EdgeS003G016082F00LogPositive.hi := by simpa only [hBridge119, hBridge121] using N3.eq hInt126 hInt127 hInt128
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge65, abs_of_nonneg hBridge16]
  exact ⟨hBridge125, hBridge129⟩
def q11EdgeS003G016082F00LogValue : QI := ⟨((290851903941 : Rat) / 137438953472), ((1163407615765 : Rat) / 549755813888)⟩
theorem q11EdgeS003G016082F00LogValue_exact : logI q11EdgeS003G016082F00LogArgument = q11EdgeS003G016082F00LogValue := by
  refine q11LogI082_exact q11EdgeS003G016082F00LogArgument q11EdgeS003G016082F00LogK q11EdgeS003G016082F00LogPositive q11EdgeS003G016082F00LogValue q11EdgeS003G016082F00LogK_exact q11EdgeS003G016082F00LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G016082F00LogArgument = N3.frac (52250433170566819882417389906385537237321) (6295417929987668396101649332458025000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (6295417929987668396101649332458025000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 6295417929987668396101649332458024999999 rfl
  have hInt7 : (0 : Int) * 6295417929987668396101649332458025000000 < (52250433170566819882417389906385537237321 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 52250433170566819882417389906385537237320 rfl
  have hBridge8 : (0 : Rat) < q11EdgeS003G016082F00LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS003G016082F00LogPositive.lo = N3.frac (290851903941) (137438953472) := rfl
  have hBridge10 : q11EdgeS003G016082F00LogPositive.hi = N3.frac (1163407615765) (549755813888) := rfl
  have hBridge11 : q11EdgeS003G016082F00LogValue.lo = N3.frac (290851903941) (137438953472) := rfl
  have hBridge12 : q11EdgeS003G016082F00LogValue.hi = N3.frac (1163407615765) (549755813888) := rfl
  have hInt13 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (290851903941 : Int) * 137438953472 = (290851903941 : Int) * 137438953472 := rfl
  have hBridge16 : q11EdgeS003G016082F00LogPositive.lo = q11EdgeS003G016082F00LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1163407615765 : Int) * 549755813888 = (1163407615765 : Int) * 549755813888 := rfl
  have hBridge20 : q11EdgeS003G016082F00LogPositive.hi = q11EdgeS003G016082F00LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS003G016082F00AtanMagnitude : Rat := ((32498398668550269627 : Rat) / 3192092543750000000)
def q11EdgeS003G016082F00AtanReduced : Rat := ((3192092543750000000 : Rat) / 32498398668550269627)
def q11EdgeS003G016082F00AtanRatio : Rat := ((3192092543750000000 : Rat) / 32498398668550269627)
def q11EdgeS003G016082F00AtanDown : Rat := ((53998704745 : Rat) / 549755813888)
def q11EdgeS003G016082F00AtanUp : Rat := ((107997409491 : Rat) / 1099511627776)
def q11EdgeS003G016082F00AtanIndex : Nat := 0
theorem q11EdgeS003G016082F00AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS003G016082F00AtanArgument = q11EdgeS003G016082F00AtanMagnitude := by
  have hBridge1 : q11EdgeS003G016082F00AtanArgument = N3.frac (32498398668550269627) (3192092543750000000) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (3192092543750000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 3192092543749999999 rfl
  have hInt5 : (0 : Int) * 3192092543750000000 ≤ (32498398668550269627 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 32498398668550269627 rfl
  have hBridge6 : (0 : Rat) ≤ q11EdgeS003G016082F00AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS003G016082F00AtanMagnitude = N3.frac (32498398668550269627) (3192092543750000000) := rfl
  have hInt8 : (3192092543750000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (3192092543750000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (32498398668550269627 : Int) * 3192092543750000000 = (32498398668550269627 : Int) * 3192092543750000000 := rfl
  have hBridge11 : q11EdgeS003G016082F00AtanArgument = q11EdgeS003G016082F00AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS003G016082F00AtanReduced_exact : q11AtanPArg082 q11EdgeS003G016082F00AtanMagnitude = q11EdgeS003G016082F00AtanReduced := by
  have hBridge1 : q11EdgeS003G016082F00AtanMagnitude = N3.frac (32498398668550269627) (3192092543750000000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (3192092543750000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 3192092543749999999 rfl
  have hInt5 : (1 : Int) * 3192092543750000000 < (32498398668550269627 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 29306306124800269626 rfl
  have hBridge6 : (1 : Rat) < q11EdgeS003G016082F00AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (3192092543750000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (32498398668550269627 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (32498398668550269627 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) * 3192092543750000000 * (32498398668550269627 : Int) = (3192092543750000000 : Int) * 1 * (32498398668550269627 : Int) := rfl
  have hBridge12 : ((1 : Rat) / q11EdgeS003G016082F00AtanMagnitude) = N3.frac (3192092543750000000) (32498398668550269627) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS003G016082F00AtanReduced = N3.frac (3192092543750000000) (32498398668550269627) := rfl
  have hInt14 : (32498398668550269627 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (32498398668550269627 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3192092543750000000 : Int) * 32498398668550269627 = (3192092543750000000 : Int) * 32498398668550269627 := rfl
  have hBridge17 : ((1 : Rat) / q11EdgeS003G016082F00AtanMagnitude) = q11EdgeS003G016082F00AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS003G016082F00AtanIndex_exact : atIdx q11EdgeS003G016082F00AtanReduced = q11EdgeS003G016082F00AtanIndex := by
  have hBridge1 : q11EdgeS003G016082F00AtanReduced = N3.frac (3192092543750000000) (32498398668550269627) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (32498398668550269627 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 32498398668550269626 rfl
  have hInt11 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt12 : (3192092543750000000 : Int) * 8 < (1 : Int) * 32498398668550269627 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 6961658318550269626 rfl
  have hBridge13 : q11EdgeS003G016082F00AtanReduced < ((1 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge9] using N3.lt hInt10 hInt11 hInt12
  simp only [atIdx, if_pos hBridge13, q11EdgeS003G016082F00AtanIndex]
theorem q11EdgeS003G016082F00AtanRatio_exact : (q11EdgeS003G016082F00AtanReduced - (q11EdgeS003G016082F00AtanIndex : Rat) / 4) / (1 + q11EdgeS003G016082F00AtanReduced * ((q11EdgeS003G016082F00AtanIndex : Rat) / 4)) = q11EdgeS003G016082F00AtanRatio := by
  have hBridge1 : q11EdgeS003G016082F00AtanReduced = N3.frac (3192092543750000000) (32498398668550269627) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge3 : (q11EdgeS003G016082F00AtanIndex : Rat) = (0 : Rat) := by simp only [q11EdgeS003G016082F00AtanIndex, Nat.cast_zero]
  have hBridge4 : (q11EdgeS003G016082F00AtanIndex : Rat) = N3.frac (0) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (0 : Int) * 1 * (1 : Int) = (0 : Int) * 1 * (4 : Int) := rfl
  have hBridge11 : ((q11EdgeS003G016082F00AtanIndex : Rat) / (4 : Rat)) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (32498398668550269627 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (32498398668550269627 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : ((3192092543750000000 : Int) * 1 - (0 : Int) * 32498398668550269627) * (32498398668550269627 : Int) = (3192092543750000000 : Int) * 32498398668550269627 * 1 := rfl
  have hBridge16 : (q11EdgeS003G016082F00AtanReduced - ((q11EdgeS003G016082F00AtanIndex : Rat) / (4 : Rat))) = N3.frac (3192092543750000000) (32498398668550269627) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (32498398668550269627 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (3192092543750000000 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 32498398668550269627 * 1 := rfl
  have hBridge22 : (q11EdgeS003G016082F00AtanReduced * ((q11EdgeS003G016082F00AtanIndex : Rat) / (4 : Rat))) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : ((1 : Int) * 1 + (0 : Int) * 1) * (1 : Int) = (1 : Int) * 1 * 1 := rfl
  have hBridge27 : ((1 : Rat) + (q11EdgeS003G016082F00AtanReduced * ((q11EdgeS003G016082F00AtanIndex : Rat) / (4 : Rat)))) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (32498398668550269627 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (32498398668550269627 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (3192092543750000000 : Int) * 1 * (32498398668550269627 : Int) = (3192092543750000000 : Int) * 32498398668550269627 * (1 : Int) := rfl
  have hBridge33 : ((q11EdgeS003G016082F00AtanReduced - ((q11EdgeS003G016082F00AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS003G016082F00AtanReduced * ((q11EdgeS003G016082F00AtanIndex : Rat) / (4 : Rat))))) = N3.frac (3192092543750000000) (32498398668550269627) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS003G016082F00AtanRatio = N3.frac (3192092543750000000) (32498398668550269627) := rfl
  have hInt35 : (32498398668550269627 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (32498398668550269627 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (3192092543750000000 : Int) * 32498398668550269627 = (3192092543750000000 : Int) * 32498398668550269627 := rfl
  have hBridge38 : ((q11EdgeS003G016082F00AtanReduced - ((q11EdgeS003G016082F00AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS003G016082F00AtanReduced * ((q11EdgeS003G016082F00AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS003G016082F00AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS003G016082F00AtanDown_exact : rdn q11EdgeS003G016082F00AtanRatio = q11EdgeS003G016082F00AtanDown := by
  have hBridge1 : q11EdgeS003G016082F00AtanRatio = N3.frac (3192092543750000000) (32498398668550269627) := rfl
  have hInt2 : 0 < (32498398668550269627 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : (107997409490 : Int) * 32498398668550269627 ≤ (3192092543750000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 13500741642971439770 rfl
  have hInt4 : (3192092543750000000 : Int) * 1099511627776 < ((107997409490 : Int)+1) * 32498398668550269627 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 18997657025578829856 rfl
  have hBridge5 : (rdn q11EdgeS003G016082F00AtanRatio) = N3.frac (107997409490) 1099511627776 := root129_rdn_cert (107997409490 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS003G016082F00AtanDown = N3.frac (53998704745) (549755813888) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (107997409490 : Int) * 549755813888 = (53998704745 : Int) * 1099511627776 := rfl
  have hBridge10 : (rdn q11EdgeS003G016082F00AtanRatio) = q11EdgeS003G016082F00AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS003G016082F00AtanUp_exact : rup q11EdgeS003G016082F00AtanRatio = q11EdgeS003G016082F00AtanUp := by
  have hBridge1 : q11EdgeS003G016082F00AtanRatio = N3.frac (3192092543750000000) (32498398668550269627) := rfl
  have hInt2 : 0 < (32498398668550269627 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : ((107997409491 : Int)-1) * 32498398668550269627 < (3192092543750000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 13500741642971439769 rfl
  have hInt4 : (3192092543750000000 : Int) * 1099511627776 ≤ (107997409491 : Int) * 32498398668550269627 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 18997657025578829857 rfl
  have hBridge5 : (rup q11EdgeS003G016082F00AtanRatio) = N3.frac (107997409491) 1099511627776 := root129_rup_cert (107997409491 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS003G016082F00AtanUp = N3.frac (107997409491) (1099511627776) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (107997409491 : Int) * 1099511627776 = (107997409491 : Int) * 1099511627776 := rfl
  have hBridge10 : (rup q11EdgeS003G016082F00AtanRatio) = q11EdgeS003G016082F00AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS003G016082F00AtanH0 : Rat := ((1741970075765367132187837613847009572879822409166673178202627366628181383366751299048997235185630113063460566753912413457 : Rat) / (693 * 2 ^ 390))
def q11EdgeS003G016082F00AtanH1 : Rat := ((1916313827960596459124269466130936005921533463161768682021946424227798703967670647306808870804991 : Rat) / (693 * 2 ^ 312))
def q11EdgeS003G016082F00AtanH2 : Rat := ((19000781158768272737721149060910033009291777509250908564989234204032243637 : Rat) / (3465 * 2 ^ 234))
def q11EdgeS003G016082F00AtanH3 : Rat := ((8975719644484354583694545369732234704186670231839 : Rat) / (693 * 2 ^ 156))
def q11EdgeS003G016082F00AtanH4 : Rat := ((3298303262912991060806759 : Rat) / (99 * 2 ^ 78))
def q11EdgeS003G016082F00AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS003G016082F00AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS003G016082F00AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS003G016082F00AtanP1 : Rat := ((2915860114137685515025 : Rat) / (1 * 2 ^ 78))
def q11EdgeS003G016082F00AtanP2 : Rat := ((8502240205219036399092847726747699500750625 : Rat) / (1 * 2 ^ 156))
def q11EdgeS003G016082F00AtanP3 : Rat := ((24791343095215998191150865188642508097547617972066035177215640625 : Rat) / (1 * 2 ^ 234))
def q11EdgeS003G016082F00AtanP4 : Rat := ((72288088507243042182499247884721850437533707968475494867309866192080233874938437890625 : Rat) / (1 * 2 ^ 312))
def q11EdgeS003G016082F00AtanP5 : Rat := ((210781954005524809500261607447804522661761057402164515042438056283061119606645057827933082292389677744140625 : Rat) / (1 * 2 ^ 390))
def q11EdgeS003G016082F00AtanP6 : Rat := ((614610692464713949554487638814037076791923521785644821740303755434862455996192900912287599916868621346116526062727032129150390625 : Rat) / (1 * 2 ^ 468))
theorem q11EdgeS003G016082F00AtanH6_exact : hsum (-q11EdgeS003G016082F00AtanDown ^ 2) 6 0 = q11EdgeS003G016082F00AtanH6 := by
  have hBridge1 : q11EdgeS003G016082F00AtanDown = N3.frac (53998704745) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (53998704745 : Int) * (53998704745 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (2915860114137685515025 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS003G016082F00AtanDown * q11EdgeS003G016082F00AtanDown) = N3.frac (2915860114137685515025) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G016082F00AtanDown ^ 2) = (q11EdgeS003G016082F00AtanDown * q11EdgeS003G016082F00AtanDown) := pow_two q11EdgeS003G016082F00AtanDown
  have hBridge8 : (q11EdgeS003G016082F00AtanDown ^ 2) = N3.frac (2915860114137685515025) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G016082F00AtanDown ^ 2)) = N3.frac (-2915860114137685515025) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (2915860114137685515025) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G016082F00AtanH6 = N3.frac (0) (1) := rfl
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge15 : (0 : Rat) = q11EdgeS003G016082F00AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS003G016082F00AtanH5_exact : hsum (-q11EdgeS003G016082F00AtanDown ^ 2) 5 1 = q11EdgeS003G016082F00AtanH5 := by
  have hBridge1 : q11EdgeS003G016082F00AtanDown = N3.frac (53998704745) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (53998704745 : Int) * (53998704745 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (2915860114137685515025 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS003G016082F00AtanDown * q11EdgeS003G016082F00AtanDown) = N3.frac (2915860114137685515025) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G016082F00AtanDown ^ 2) = (q11EdgeS003G016082F00AtanDown * q11EdgeS003G016082F00AtanDown) := pow_two q11EdgeS003G016082F00AtanDown
  have hBridge8 : (q11EdgeS003G016082F00AtanDown ^ 2) = N3.frac (2915860114137685515025) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G016082F00AtanDown ^ 2)) = N3.frac (-2915860114137685515025) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (2915860114137685515025) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G016082F00AtanH5 = N3.frac (1) (11) := rfl
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G016082F00AtanH6 = N3.frac (0) (1) := rfl
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (-2915860114137685515025 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS003G016082F00AtanDown ^ 2)) * q11EdgeS003G016082F00AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS003G016082F00AtanDown ^ 2)) * q11EdgeS003G016082F00AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS003G016082F00AtanDown ^ 2)) * q11EdgeS003G016082F00AtanH6)) = q11EdgeS003G016082F00AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G016082F00AtanDown ^ 2) 5 0 q11EdgeS003G016082F00AtanH6 q11EdgeS003G016082F00AtanH5 q11EdgeS003G016082F00AtanH6_exact hBridge33
private theorem root158SharedFracBridge_292bbee90cadd6f4 : q11EdgeS003G016082F00AtanH4 = N3.frac (3298303262912991060806759) (((99 * 2 ^ 78 : Nat) : Int)) := by simp only [q11EdgeS003G016082F00AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G016082F00AtanH4_exact : hsum (-q11EdgeS003G016082F00AtanDown ^ 2) 4 2 = q11EdgeS003G016082F00AtanH4 := by
  have hBridge1 : q11EdgeS003G016082F00AtanDown = N3.frac (53998704745) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (53998704745 : Int) * (53998704745 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (2915860114137685515025 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS003G016082F00AtanDown * q11EdgeS003G016082F00AtanDown) = N3.frac (2915860114137685515025) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G016082F00AtanDown ^ 2) = (q11EdgeS003G016082F00AtanDown * q11EdgeS003G016082F00AtanDown) := pow_two q11EdgeS003G016082F00AtanDown
  have hBridge8 : (q11EdgeS003G016082F00AtanDown ^ 2) = N3.frac (2915860114137685515025) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G016082F00AtanDown ^ 2)) = N3.frac (-2915860114137685515025) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (2915860114137685515025) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G016082F00AtanH4 = N3.frac (3298303262912991060806759) (((99 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_292bbee90cadd6f4
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G016082F00AtanH5 = N3.frac (1) (11) := rfl
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (((11 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-2915860114137685515025 : Int) * (1 : Int) * (((11 * 2 ^ 78 : Nat) : Int) : Int) = (-2915860114137685515025 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS003G016082F00AtanDown ^ 2)) * q11EdgeS003G016082F00AtanH5) = N3.frac (-2915860114137685515025) (((11 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 78 : Nat) : Int) + (-2915860114137685515025 : Int) * 9) * (((99 * 2 ^ 78 : Nat) : Int) : Int) = (3298303262912991060806759 : Int) * 9 * ((11 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS003G016082F00AtanDown ^ 2)) * q11EdgeS003G016082F00AtanH5)) = N3.frac (3298303262912991060806759) (((99 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (3298303262912991060806759 : Int) * ((99 * 2 ^ 78 : Nat) : Int) = (3298303262912991060806759 : Int) * ((99 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS003G016082F00AtanDown ^ 2)) * q11EdgeS003G016082F00AtanH5)) = q11EdgeS003G016082F00AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G016082F00AtanDown ^ 2) 4 1 q11EdgeS003G016082F00AtanH5 q11EdgeS003G016082F00AtanH4 q11EdgeS003G016082F00AtanH5_exact hBridge33
private theorem root158SharedFracBridge_fa56cc5a1e84af82 : q11EdgeS003G016082F00AtanH3 = N3.frac (8975719644484354583694545369732234704186670231839) (((693 * 2 ^ 156 : Nat) : Int)) := by simp only [q11EdgeS003G016082F00AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G016082F00AtanH3_exact : hsum (-q11EdgeS003G016082F00AtanDown ^ 2) 3 3 = q11EdgeS003G016082F00AtanH3 := by
  have hBridge1 : q11EdgeS003G016082F00AtanDown = N3.frac (53998704745) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (53998704745 : Int) * (53998704745 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (2915860114137685515025 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS003G016082F00AtanDown * q11EdgeS003G016082F00AtanDown) = N3.frac (2915860114137685515025) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G016082F00AtanDown ^ 2) = (q11EdgeS003G016082F00AtanDown * q11EdgeS003G016082F00AtanDown) := pow_two q11EdgeS003G016082F00AtanDown
  have hBridge8 : (q11EdgeS003G016082F00AtanDown ^ 2) = N3.frac (2915860114137685515025) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G016082F00AtanDown ^ 2)) = N3.frac (-2915860114137685515025) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (2915860114137685515025) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G016082F00AtanH3 = N3.frac (8975719644484354583694545369732234704186670231839) (((693 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_fa56cc5a1e84af82
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G016082F00AtanH4 = N3.frac (3298303262912991060806759) (((99 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_292bbee90cadd6f4
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((99 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt23 : (-2915860114137685515025 : Int) * (3298303262912991060806759 : Int) * (((99 * 2 ^ 156 : Nat) : Int) : Int) = (-9617390928658174670107790385680925704916053975 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((99 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS003G016082F00AtanDown ^ 2)) * q11EdgeS003G016082F00AtanH4) = N3.frac (-9617390928658174670107790385680925704916053975) (((99 * 2 ^ 156 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((99 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt27 : (((693 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt28 : ((1 : Int) * ((99 * 2 ^ 156 : Nat) : Int) + (-9617390928658174670107790385680925704916053975 : Int) * 7) * (((693 * 2 ^ 156 : Nat) : Int) : Int) = (8975719644484354583694545369732234704186670231839 : Int) * 7 * ((99 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS003G016082F00AtanDown ^ 2)) * q11EdgeS003G016082F00AtanH4)) = N3.frac (8975719644484354583694545369732234704186670231839) (((693 * 2 ^ 156 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((693 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt31 : (((693 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt32 : (8975719644484354583694545369732234704186670231839 : Int) * ((693 * 2 ^ 156 : Nat) : Int) = (8975719644484354583694545369732234704186670231839 : Int) * ((693 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS003G016082F00AtanDown ^ 2)) * q11EdgeS003G016082F00AtanH4)) = q11EdgeS003G016082F00AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G016082F00AtanDown ^ 2) 3 2 q11EdgeS003G016082F00AtanH4 q11EdgeS003G016082F00AtanH3 q11EdgeS003G016082F00AtanH4_exact hBridge33
private theorem root158SharedFracBridge_e273514eef483ab4 : q11EdgeS003G016082F00AtanH2 = N3.frac (19000781158768272737721149060910033009291777509250908564989234204032243637) (((3465 * 2 ^ 234 : Nat) : Int)) := by simp only [q11EdgeS003G016082F00AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G016082F00AtanH2_exact : hsum (-q11EdgeS003G016082F00AtanDown ^ 2) 2 4 = q11EdgeS003G016082F00AtanH2 := by
  have hBridge1 : q11EdgeS003G016082F00AtanDown = N3.frac (53998704745) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (53998704745 : Int) * (53998704745 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (2915860114137685515025 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS003G016082F00AtanDown * q11EdgeS003G016082F00AtanDown) = N3.frac (2915860114137685515025) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G016082F00AtanDown ^ 2) = (q11EdgeS003G016082F00AtanDown * q11EdgeS003G016082F00AtanDown) := pow_two q11EdgeS003G016082F00AtanDown
  have hBridge8 : (q11EdgeS003G016082F00AtanDown ^ 2) = N3.frac (2915860114137685515025) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G016082F00AtanDown ^ 2)) = N3.frac (-2915860114137685515025) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (2915860114137685515025) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G016082F00AtanH2 = N3.frac (19000781158768272737721149060910033009291777509250908564989234204032243637) (((3465 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_e273514eef483ab4
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G016082F00AtanH3 = N3.frac (8975719644484354583694545369732234704186670231839) (((693 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_fa56cc5a1e84af82
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((693 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt22 : (((693 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt23 : (-2915860114137685515025 : Int) * (8975719644484354583694545369732234704186670231839 : Int) * (((693 * 2 ^ 234 : Nat) : Int) : Int) = (-26171942907034016209598837864376308980539312321080593184256588867880975 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((693 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS003G016082F00AtanDown ^ 2)) * q11EdgeS003G016082F00AtanH3) = N3.frac (-26171942907034016209598837864376308980539312321080593184256588867880975) (((693 * 2 ^ 234 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((693 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt27 : (((3465 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((693 * 2 ^ 234 : Nat) : Int) + (-26171942907034016209598837864376308980539312321080593184256588867880975 : Int) * 5) * (((3465 * 2 ^ 234 : Nat) : Int) : Int) = (19000781158768272737721149060910033009291777509250908564989234204032243637 : Int) * 5 * ((693 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS003G016082F00AtanDown ^ 2)) * q11EdgeS003G016082F00AtanH3)) = N3.frac (19000781158768272737721149060910033009291777509250908564989234204032243637) (((3465 * 2 ^ 234 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (19000781158768272737721149060910033009291777509250908564989234204032243637 : Int) * ((3465 * 2 ^ 234 : Nat) : Int) = (19000781158768272737721149060910033009291777509250908564989234204032243637 : Int) * ((3465 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS003G016082F00AtanDown ^ 2)) * q11EdgeS003G016082F00AtanH3)) = q11EdgeS003G016082F00AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G016082F00AtanDown ^ 2) 2 3 q11EdgeS003G016082F00AtanH3 q11EdgeS003G016082F00AtanH2 q11EdgeS003G016082F00AtanH3_exact hBridge33
private theorem root158SharedFracBridge_1d730481319c1b28 : q11EdgeS003G016082F00AtanH1 = N3.frac (1916313827960596459124269466130936005921533463161768682021946424227798703967670647306808870804991) (((693 * 2 ^ 312 : Nat) : Int)) := by simp only [q11EdgeS003G016082F00AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G016082F00AtanH1_exact : hsum (-q11EdgeS003G016082F00AtanDown ^ 2) 1 5 = q11EdgeS003G016082F00AtanH1 := by
  have hBridge1 : q11EdgeS003G016082F00AtanDown = N3.frac (53998704745) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (53998704745 : Int) * (53998704745 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (2915860114137685515025 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS003G016082F00AtanDown * q11EdgeS003G016082F00AtanDown) = N3.frac (2915860114137685515025) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G016082F00AtanDown ^ 2) = (q11EdgeS003G016082F00AtanDown * q11EdgeS003G016082F00AtanDown) := pow_two q11EdgeS003G016082F00AtanDown
  have hBridge8 : (q11EdgeS003G016082F00AtanDown ^ 2) = N3.frac (2915860114137685515025) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G016082F00AtanDown ^ 2)) = N3.frac (-2915860114137685515025) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (2915860114137685515025) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G016082F00AtanH1 = N3.frac (1916313827960596459124269466130936005921533463161768682021946424227798703967670647306808870804991) (((693 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_1d730481319c1b28
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G016082F00AtanH2 = N3.frac (19000781158768272737721149060910033009291777509250908564989234204032243637) (((3465 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_e273514eef483ab4
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((693 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt23 : (-2915860114137685515025 : Int) * (19000781158768272737721149060910033009291777509250908564989234204032243637 : Int) * (((693 * 2 ^ 312 : Nat) : Int) : Int) = (-11080723983662248036863401545495784989500695683492215859954401580532376717204224002973324829185 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((3465 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS003G016082F00AtanDown ^ 2)) * q11EdgeS003G016082F00AtanH2) = N3.frac (-11080723983662248036863401545495784989500695683492215859954401580532376717204224002973324829185) (((693 * 2 ^ 312 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((693 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt27 : (((693 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt28 : ((1 : Int) * ((693 * 2 ^ 312 : Nat) : Int) + (-11080723983662248036863401545495784989500695683492215859954401580532376717204224002973324829185 : Int) * 3) * (((693 * 2 ^ 312 : Nat) : Int) : Int) = (1916313827960596459124269466130936005921533463161768682021946424227798703967670647306808870804991 : Int) * 3 * ((693 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS003G016082F00AtanDown ^ 2)) * q11EdgeS003G016082F00AtanH2)) = N3.frac (1916313827960596459124269466130936005921533463161768682021946424227798703967670647306808870804991) (((693 * 2 ^ 312 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((693 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt31 : (((693 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt32 : (1916313827960596459124269466130936005921533463161768682021946424227798703967670647306808870804991 : Int) * ((693 * 2 ^ 312 : Nat) : Int) = (1916313827960596459124269466130936005921533463161768682021946424227798703967670647306808870804991 : Int) * ((693 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS003G016082F00AtanDown ^ 2)) * q11EdgeS003G016082F00AtanH2)) = q11EdgeS003G016082F00AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G016082F00AtanDown ^ 2) 1 4 q11EdgeS003G016082F00AtanH2 q11EdgeS003G016082F00AtanH1 q11EdgeS003G016082F00AtanH2_exact hBridge33
private theorem root158SharedFracBridge_bc0fb0a163d50ff3 : q11EdgeS003G016082F00AtanH0 = N3.frac (1741970075765367132187837613847009572879822409166673178202627366628181383366751299048997235185630113063460566753912413457) (((693 * 2 ^ 390 : Nat) : Int)) := by simp only [q11EdgeS003G016082F00AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G016082F00AtanH0_exact : hsum (-q11EdgeS003G016082F00AtanDown ^ 2) 0 6 = q11EdgeS003G016082F00AtanH0 := by
  have hBridge1 : q11EdgeS003G016082F00AtanDown = N3.frac (53998704745) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (53998704745 : Int) * (53998704745 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (2915860114137685515025 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS003G016082F00AtanDown * q11EdgeS003G016082F00AtanDown) = N3.frac (2915860114137685515025) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G016082F00AtanDown ^ 2) = (q11EdgeS003G016082F00AtanDown * q11EdgeS003G016082F00AtanDown) := pow_two q11EdgeS003G016082F00AtanDown
  have hBridge8 : (q11EdgeS003G016082F00AtanDown ^ 2) = N3.frac (2915860114137685515025) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G016082F00AtanDown ^ 2)) = N3.frac (-2915860114137685515025) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (2915860114137685515025) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G016082F00AtanH0 = N3.frac (1741970075765367132187837613847009572879822409166673178202627366628181383366751299048997235185630113063460566753912413457) (((693 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_bc0fb0a163d50ff3
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G016082F00AtanH1 = N3.frac (1916313827960596459124269466130936005921533463161768682021946424227798703967670647306808870804991) (((693 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_1d730481319c1b28
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((693 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt22 : (((693 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt23 : (-2915860114137685515025 : Int) * (1916313827960596459124269466130936005921533463161768682021946424227798703967670647306808870804991 : Int) * (((693 * 2 ^ 390 : Nat) : Int) : Int) = (-5587703057120809835162372674559986603074186957010312414215342436924868642692985988448301751025665437594997872175489775 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((693 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS003G016082F00AtanDown ^ 2)) * q11EdgeS003G016082F00AtanH1) = N3.frac (-5587703057120809835162372674559986603074186957010312414215342436924868642692985988448301751025665437594997872175489775) (((693 * 2 ^ 390 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((693 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt27 : (((693 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt28 : ((1 : Int) * ((693 * 2 ^ 390 : Nat) : Int) + (-5587703057120809835162372674559986603074186957010312414215342436924868642692985988448301751025665437594997872175489775 : Int) * 1) * (((693 * 2 ^ 390 : Nat) : Int) : Int) = (1741970075765367132187837613847009572879822409166673178202627366628181383366751299048997235185630113063460566753912413457 : Int) * 1 * ((693 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS003G016082F00AtanDown ^ 2)) * q11EdgeS003G016082F00AtanH1)) = N3.frac (1741970075765367132187837613847009572879822409166673178202627366628181383366751299048997235185630113063460566753912413457) (((693 * 2 ^ 390 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((693 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt31 : (((693 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt32 : (1741970075765367132187837613847009572879822409166673178202627366628181383366751299048997235185630113063460566753912413457 : Int) * ((693 * 2 ^ 390 : Nat) : Int) = (1741970075765367132187837613847009572879822409166673178202627366628181383366751299048997235185630113063460566753912413457 : Int) * ((693 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS003G016082F00AtanDown ^ 2)) * q11EdgeS003G016082F00AtanH1)) = q11EdgeS003G016082F00AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G016082F00AtanDown ^ 2) 0 5 q11EdgeS003G016082F00AtanH1 q11EdgeS003G016082F00AtanH0 q11EdgeS003G016082F00AtanH1_exact hBridge33
theorem q11EdgeS003G016082F00AtanP0_exact : (q11EdgeS003G016082F00AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS003G016082F00AtanP0 := by
  have hBridge1 : q11EdgeS003G016082F00AtanP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS003G016082F00AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_67e6e10378365785 : q11EdgeS003G016082F00AtanP1 = N3.frac (2915860114137685515025) (((1 * 2 ^ 78 : Nat) : Int)) := by simp only [q11EdgeS003G016082F00AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G016082F00AtanP1_exact : (q11EdgeS003G016082F00AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS003G016082F00AtanP1 := by
  have hBridge1 : q11EdgeS003G016082F00AtanP1 = N3.frac (2915860114137685515025) (((1 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_67e6e10378365785
  have hBridge2 : q11EdgeS003G016082F00AtanP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS003G016082F00AtanDown = N3.frac (53998704745) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (53998704745 : Int) * (53998704745 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (2915860114137685515025 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS003G016082F00AtanDown * q11EdgeS003G016082F00AtanDown) = N3.frac (2915860114137685515025) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G016082F00AtanDown ^ 2) = (q11EdgeS003G016082F00AtanDown * q11EdgeS003G016082F00AtanDown) := pow_two q11EdgeS003G016082F00AtanDown
  have hBridge10 : (q11EdgeS003G016082F00AtanDown ^ 2) = N3.frac (2915860114137685515025) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (2915860114137685515025 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (2915860114137685515025 : Int) * 1 * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G016082F00AtanP0 * (q11EdgeS003G016082F00AtanDown ^ 2)) = N3.frac (2915860114137685515025) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (2915860114137685515025 : Int) * ((1 * 2 ^ 78 : Nat) : Int) = (2915860114137685515025 : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G016082F00AtanP0 * (q11EdgeS003G016082F00AtanDown ^ 2)) = q11EdgeS003G016082F00AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G016082F00AtanDown ^ 2) 0 q11EdgeS003G016082F00AtanP0 q11EdgeS003G016082F00AtanP1 q11EdgeS003G016082F00AtanP0_exact hBridge19
private theorem root158SharedFracBridge_356698fb6f2bae57 : q11EdgeS003G016082F00AtanP2 = N3.frac (8502240205219036399092847726747699500750625) (((1 * 2 ^ 156 : Nat) : Int)) := by simp only [q11EdgeS003G016082F00AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G016082F00AtanP2_exact : (q11EdgeS003G016082F00AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS003G016082F00AtanP2 := by
  have hBridge1 : q11EdgeS003G016082F00AtanP2 = N3.frac (8502240205219036399092847726747699500750625) (((1 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_356698fb6f2bae57
  have hBridge2 : q11EdgeS003G016082F00AtanP1 = N3.frac (2915860114137685515025) (((1 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_67e6e10378365785
  have hBridge3 : q11EdgeS003G016082F00AtanDown = N3.frac (53998704745) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (53998704745 : Int) * (53998704745 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (2915860114137685515025 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS003G016082F00AtanDown * q11EdgeS003G016082F00AtanDown) = N3.frac (2915860114137685515025) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G016082F00AtanDown ^ 2) = (q11EdgeS003G016082F00AtanDown * q11EdgeS003G016082F00AtanDown) := pow_two q11EdgeS003G016082F00AtanDown
  have hBridge10 : (q11EdgeS003G016082F00AtanDown ^ 2) = N3.frac (2915860114137685515025) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (2915860114137685515025 : Int) * (2915860114137685515025 : Int) * (((1 * 2 ^ 156 : Nat) : Int) : Int) = (8502240205219036399092847726747699500750625 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G016082F00AtanP1 * (q11EdgeS003G016082F00AtanDown ^ 2)) = N3.frac (8502240205219036399092847726747699500750625) (((1 * 2 ^ 156 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (8502240205219036399092847726747699500750625 : Int) * ((1 * 2 ^ 156 : Nat) : Int) = (8502240205219036399092847726747699500750625 : Int) * ((1 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G016082F00AtanP1 * (q11EdgeS003G016082F00AtanDown ^ 2)) = q11EdgeS003G016082F00AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G016082F00AtanDown ^ 2) 1 q11EdgeS003G016082F00AtanP1 q11EdgeS003G016082F00AtanP2 q11EdgeS003G016082F00AtanP1_exact hBridge19
private theorem root158SharedFracBridge_4034236d7f264a03 : q11EdgeS003G016082F00AtanP3 = N3.frac (24791343095215998191150865188642508097547617972066035177215640625) (((1 * 2 ^ 234 : Nat) : Int)) := by simp only [q11EdgeS003G016082F00AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G016082F00AtanP3_exact : (q11EdgeS003G016082F00AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS003G016082F00AtanP3 := by
  have hBridge1 : q11EdgeS003G016082F00AtanP3 = N3.frac (24791343095215998191150865188642508097547617972066035177215640625) (((1 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_4034236d7f264a03
  have hBridge2 : q11EdgeS003G016082F00AtanP2 = N3.frac (8502240205219036399092847726747699500750625) (((1 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_356698fb6f2bae57
  have hBridge3 : q11EdgeS003G016082F00AtanDown = N3.frac (53998704745) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (53998704745 : Int) * (53998704745 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (2915860114137685515025 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS003G016082F00AtanDown * q11EdgeS003G016082F00AtanDown) = N3.frac (2915860114137685515025) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G016082F00AtanDown ^ 2) = (q11EdgeS003G016082F00AtanDown * q11EdgeS003G016082F00AtanDown) := pow_two q11EdgeS003G016082F00AtanDown
  have hBridge10 : (q11EdgeS003G016082F00AtanDown ^ 2) = N3.frac (2915860114137685515025) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (8502240205219036399092847726747699500750625 : Int) * (2915860114137685515025 : Int) * (((1 * 2 ^ 234 : Nat) : Int) : Int) = (24791343095215998191150865188642508097547617972066035177215640625 : Int) * ((1 * 2 ^ 156 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G016082F00AtanP2 * (q11EdgeS003G016082F00AtanDown ^ 2)) = N3.frac (24791343095215998191150865188642508097547617972066035177215640625) (((1 * 2 ^ 234 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (24791343095215998191150865188642508097547617972066035177215640625 : Int) * ((1 * 2 ^ 234 : Nat) : Int) = (24791343095215998191150865188642508097547617972066035177215640625 : Int) * ((1 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G016082F00AtanP2 * (q11EdgeS003G016082F00AtanDown ^ 2)) = q11EdgeS003G016082F00AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G016082F00AtanDown ^ 2) 2 q11EdgeS003G016082F00AtanP2 q11EdgeS003G016082F00AtanP3 q11EdgeS003G016082F00AtanP2_exact hBridge19
private theorem root158SharedFracBridge_c6907f618b68b72e : q11EdgeS003G016082F00AtanP4 = N3.frac (72288088507243042182499247884721850437533707968475494867309866192080233874938437890625) (((1 * 2 ^ 312 : Nat) : Int)) := by simp only [q11EdgeS003G016082F00AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G016082F00AtanP4_exact : (q11EdgeS003G016082F00AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS003G016082F00AtanP4 := by
  have hBridge1 : q11EdgeS003G016082F00AtanP4 = N3.frac (72288088507243042182499247884721850437533707968475494867309866192080233874938437890625) (((1 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_c6907f618b68b72e
  have hBridge2 : q11EdgeS003G016082F00AtanP3 = N3.frac (24791343095215998191150865188642508097547617972066035177215640625) (((1 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_4034236d7f264a03
  have hBridge3 : q11EdgeS003G016082F00AtanDown = N3.frac (53998704745) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (53998704745 : Int) * (53998704745 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (2915860114137685515025 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS003G016082F00AtanDown * q11EdgeS003G016082F00AtanDown) = N3.frac (2915860114137685515025) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G016082F00AtanDown ^ 2) = (q11EdgeS003G016082F00AtanDown * q11EdgeS003G016082F00AtanDown) := pow_two q11EdgeS003G016082F00AtanDown
  have hBridge10 : (q11EdgeS003G016082F00AtanDown ^ 2) = N3.frac (2915860114137685515025) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (24791343095215998191150865188642508097547617972066035177215640625 : Int) * (2915860114137685515025 : Int) * (((1 * 2 ^ 312 : Nat) : Int) : Int) = (72288088507243042182499247884721850437533707968475494867309866192080233874938437890625 : Int) * ((1 * 2 ^ 234 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G016082F00AtanP3 * (q11EdgeS003G016082F00AtanDown ^ 2)) = N3.frac (72288088507243042182499247884721850437533707968475494867309866192080233874938437890625) (((1 * 2 ^ 312 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (72288088507243042182499247884721850437533707968475494867309866192080233874938437890625 : Int) * ((1 * 2 ^ 312 : Nat) : Int) = (72288088507243042182499247884721850437533707968475494867309866192080233874938437890625 : Int) * ((1 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G016082F00AtanP3 * (q11EdgeS003G016082F00AtanDown ^ 2)) = q11EdgeS003G016082F00AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G016082F00AtanDown ^ 2) 3 q11EdgeS003G016082F00AtanP3 q11EdgeS003G016082F00AtanP4 q11EdgeS003G016082F00AtanP3_exact hBridge19
private theorem root158SharedFracBridge_ad86aeedaadba193 : q11EdgeS003G016082F00AtanP5 = N3.frac (210781954005524809500261607447804522661761057402164515042438056283061119606645057827933082292389677744140625) (((1 * 2 ^ 390 : Nat) : Int)) := by simp only [q11EdgeS003G016082F00AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G016082F00AtanP5_exact : (q11EdgeS003G016082F00AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS003G016082F00AtanP5 := by
  have hBridge1 : q11EdgeS003G016082F00AtanP5 = N3.frac (210781954005524809500261607447804522661761057402164515042438056283061119606645057827933082292389677744140625) (((1 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_ad86aeedaadba193
  have hBridge2 : q11EdgeS003G016082F00AtanP4 = N3.frac (72288088507243042182499247884721850437533707968475494867309866192080233874938437890625) (((1 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_c6907f618b68b72e
  have hBridge3 : q11EdgeS003G016082F00AtanDown = N3.frac (53998704745) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (53998704745 : Int) * (53998704745 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (2915860114137685515025 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS003G016082F00AtanDown * q11EdgeS003G016082F00AtanDown) = N3.frac (2915860114137685515025) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G016082F00AtanDown ^ 2) = (q11EdgeS003G016082F00AtanDown * q11EdgeS003G016082F00AtanDown) := pow_two q11EdgeS003G016082F00AtanDown
  have hBridge10 : (q11EdgeS003G016082F00AtanDown ^ 2) = N3.frac (2915860114137685515025) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (72288088507243042182499247884721850437533707968475494867309866192080233874938437890625 : Int) * (2915860114137685515025 : Int) * (((1 * 2 ^ 390 : Nat) : Int) : Int) = (210781954005524809500261607447804522661761057402164515042438056283061119606645057827933082292389677744140625 : Int) * ((1 * 2 ^ 312 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G016082F00AtanP4 * (q11EdgeS003G016082F00AtanDown ^ 2)) = N3.frac (210781954005524809500261607447804522661761057402164515042438056283061119606645057827933082292389677744140625) (((1 * 2 ^ 390 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (210781954005524809500261607447804522661761057402164515042438056283061119606645057827933082292389677744140625 : Int) * ((1 * 2 ^ 390 : Nat) : Int) = (210781954005524809500261607447804522661761057402164515042438056283061119606645057827933082292389677744140625 : Int) * ((1 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G016082F00AtanP4 * (q11EdgeS003G016082F00AtanDown ^ 2)) = q11EdgeS003G016082F00AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G016082F00AtanDown ^ 2) 4 q11EdgeS003G016082F00AtanP4 q11EdgeS003G016082F00AtanP5 q11EdgeS003G016082F00AtanP4_exact hBridge19
private theorem root158SharedFracBridge_9870439c54c50df3 : q11EdgeS003G016082F00AtanP6 = N3.frac (614610692464713949554487638814037076791923521785644821740303755434862455996192900912287599916868621346116526062727032129150390625) (((1 * 2 ^ 468 : Nat) : Int)) := by simp only [q11EdgeS003G016082F00AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G016082F00AtanP6_exact : (q11EdgeS003G016082F00AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS003G016082F00AtanP6 := by
  have hBridge1 : q11EdgeS003G016082F00AtanP6 = N3.frac (614610692464713949554487638814037076791923521785644821740303755434862455996192900912287599916868621346116526062727032129150390625) (((1 * 2 ^ 468 : Nat) : Int)) := root158SharedFracBridge_9870439c54c50df3
  have hBridge2 : q11EdgeS003G016082F00AtanP5 = N3.frac (210781954005524809500261607447804522661761057402164515042438056283061119606645057827933082292389677744140625) (((1 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_ad86aeedaadba193
  have hBridge3 : q11EdgeS003G016082F00AtanDown = N3.frac (53998704745) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (53998704745 : Int) * (53998704745 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (2915860114137685515025 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS003G016082F00AtanDown * q11EdgeS003G016082F00AtanDown) = N3.frac (2915860114137685515025) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G016082F00AtanDown ^ 2) = (q11EdgeS003G016082F00AtanDown * q11EdgeS003G016082F00AtanDown) := pow_two q11EdgeS003G016082F00AtanDown
  have hBridge10 : (q11EdgeS003G016082F00AtanDown ^ 2) = N3.frac (2915860114137685515025) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (210781954005524809500261607447804522661761057402164515042438056283061119606645057827933082292389677744140625 : Int) * (2915860114137685515025 : Int) * (((1 * 2 ^ 468 : Nat) : Int) : Int) = (614610692464713949554487638814037076791923521785644821740303755434862455996192900912287599916868621346116526062727032129150390625 : Int) * ((1 * 2 ^ 390 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G016082F00AtanP5 * (q11EdgeS003G016082F00AtanDown ^ 2)) = N3.frac (614610692464713949554487638814037076791923521785644821740303755434862455996192900912287599916868621346116526062727032129150390625) (((1 * 2 ^ 468 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (614610692464713949554487638814037076791923521785644821740303755434862455996192900912287599916868621346116526062727032129150390625 : Int) * ((1 * 2 ^ 468 : Nat) : Int) = (614610692464713949554487638814037076791923521785644821740303755434862455996192900912287599916868621346116526062727032129150390625 : Int) * ((1 * 2 ^ 468 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G016082F00AtanP5 * (q11EdgeS003G016082F00AtanDown ^ 2)) = q11EdgeS003G016082F00AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G016082F00AtanDown ^ 2) 5 q11EdgeS003G016082F00AtanP5 q11EdgeS003G016082F00AtanP6 q11EdgeS003G016082F00AtanP5_exact hBridge19
def q11EdgeS003G016082F00AtanSeries : QI := ⟨((369578796573875122090884276793985587641870448190037973895332493516561658185193999958437801066993166146754182828650856278980344950038674217217466630094096355 : Rat) / (9009 * 2 ^ 507)), ((369578796577354205955328798168846919066890760103533197586530379034095424992433193001316812405116960943327215283915119789809962485822951232310772941412988957 : Rat) / (9009 * 2 ^ 507))⟩
def q11EdgeS003G016082F00AtanShifted : QI := ⟨((369578796573875122090884276793985587641870448190037973895332493516561658185193999958437801066993166146754182828650856278980344950038674217217466630094096355 : Rat) / (9009 * 2 ^ 507)), ((369578796577354205955328798168846919066890760103533197586530379034095424992433193001316812405116960943327215283915119789809962485822951232310772941412988957 : Rat) / (9009 * 2 ^ 507))⟩
def q11EdgeS003G016082F00AtanPositive : QI := ⟨((530217426863530445873046032959432133284286884332946777461313428553971726081738512999199515362363262275434689728883292425080176989733549613180903690825694727299894280569971 : Rat) / (859165191650390625 * 2 ^ 507)), ((530217426863862237167460372597784011486102256851474373150999489608289870693845825686252525896276112765827069091256002525632155477097326561167068813851674414594964880243597 : Rat) / (859165191650390625 * 2 ^ 507))⟩
def q11EdgeS003G016082F00AtanValue : QI := ⟨((1619456731425 : Rat) / 1099511627776), ((1619456731427 : Rat) / 1099511627776)⟩
private theorem root158SharedFracBridge_4e1949330fb028fc : q11EdgeS003G016082F00AtanSeries.lo = N3.frac (369578796573875122090884276793985587641870448190037973895332493516561658185193999958437801066993166146754182828650856278980344950038674217217466630094096355) (((9009 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS003G016082F00AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_7653c1d9cfecb107 : q11EdgeS003G016082F00AtanSeries.hi = N3.frac (369578796577354205955328798168846919066890760103533197586530379034095424992433193001316812405116960943327215283915119789809962485822951232310772941412988957) (((9009 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS003G016082F00AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G016082F00AtanSeries_exact : atser q11EdgeS003G016082F00AtanRatio = q11EdgeS003G016082F00AtanSeries := by
  refine q11Atser082_exact q11EdgeS003G016082F00AtanRatio q11EdgeS003G016082F00AtanDown q11EdgeS003G016082F00AtanUp q11EdgeS003G016082F00AtanH0 q11EdgeS003G016082F00AtanP6 q11EdgeS003G016082F00AtanSeries
    q11EdgeS003G016082F00AtanDown_exact q11EdgeS003G016082F00AtanUp_exact q11EdgeS003G016082F00AtanH0_exact q11EdgeS003G016082F00AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G016082F00AtanDown = N3.frac (53998704745) (549755813888) := rfl
  have hBridge5 : q11EdgeS003G016082F00AtanUp = N3.frac (107997409491) (1099511627776) := rfl
  have hBridge6 : q11EdgeS003G016082F00AtanH0 = N3.frac (1741970075765367132187837613847009572879822409166673178202627366628181383366751299048997235185630113063460566753912413457) (((693 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_bc0fb0a163d50ff3
  have hBridge7 : q11EdgeS003G016082F00AtanP6 = N3.frac (614610692464713949554487638814037076791923521785644821740303755434862455996192900912287599916868621346116526062727032129150390625) (((1 * 2 ^ 468 : Nat) : Int)) := root158SharedFracBridge_9870439c54c50df3
  have hInt8 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt9 : 0 < (549755813888 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 549755813887 rfl
  have hInt10 : (0 : Int) * 549755813888 ≤ (53998704745 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 53998704745 rfl
  have hBridge11 : (0 : Rat) ≤ q11EdgeS003G016082F00AtanDown := by simpa only [hBridge1, hBridge4] using N3.le hInt8 hInt9 hInt10
  have hInt12 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((693 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt14 : (((693 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt15 : (53998704745 : Int) * (1741970075765367132187837613847009572879822409166673178202627366628181383366751299048997235185630113063460566753912413457 : Int) * (((693 * 2 ^ 429 : Nat) : Int) : Int) = (94064127795879339667538429190129993527126089640625766443674444953812032716726857447192000991110165742094774592094879487854907753465 : Int) * 549755813888 * ((693 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS003G016082F00AtanDown * q11EdgeS003G016082F00AtanH0) = N3.frac (94064127795879339667538429190129993527126089640625766443674444953812032716726857447192000991110165742094774592094879487854907753465) (((693 * 2 ^ 429 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hInt17 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt19 : (((1 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (53998704745 : Int) * (614610692464713949554487638814037076791923521785644821740303755434862455996192900912287599916868621346116526062727032129150390625 : Int) * (((1 * 2 ^ 507 : Nat) : Int) : Int) = (33188181315522084892875602298071390071169970053523609908592819556341826841023975300427659250435675229024150743226294357472120651060791015625 : Int) * 549755813888 * ((1 * 2 ^ 468 : Nat) : Int) := rfl
  have hBridge21 : (q11EdgeS003G016082F00AtanDown * q11EdgeS003G016082F00AtanP6) = N3.frac (33188181315522084892875602298071390071169970053523609908592819556341826841023975300427659250435675229024150743226294357472120651060791015625) (((1 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt23 : (((1 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (((13 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt26 : (13 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (33188181315522084892875602298071390071169970053523609908592819556341826841023975300427659250435675229024150743226294357472120651060791015625 : Int) * 1 * (((13 * 2 ^ 507 : Nat) : Int) : Int) = (33188181315522084892875602298071390071169970053523609908592819556341826841023975300427659250435675229024150743226294357472120651060791015625 : Int) * ((1 * 2 ^ 507 : Nat) : Int) * (13 : Int) := rfl
  have hBridge28 : ((q11EdgeS003G016082F00AtanDown * q11EdgeS003G016082F00AtanP6) / (13 : Rat)) = N3.frac (33188181315522084892875602298071390071169970053523609908592819556341826841023975300427659250435675229024150743226294357472120651060791015625) (((13 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge21 hBridge22).trans (N3.div hInt23 hInt26 hInt24 hInt25 hInt27)
  have hInt29 : (((693 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt30 : (((13 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt31 : (((9009 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt32 : ((94064127795879339667538429190129993527126089640625766443674444953812032716726857447192000991110165742094774592094879487854907753465 : Int) * ((13 * 2 ^ 507 : Nat) : Int) - (33188181315522084892875602298071390071169970053523609908592819556341826841023975300427659250435675229024150743226294357472120651060791015625 : Int) * ((693 * 2 ^ 429 : Nat) : Int)) * (((9009 * 2 ^ 507 : Nat) : Int) : Int) = (369578796573875122090884276793985587641870448190037973895332493516561658185193999958437801066993166146754182828650856278980344950038674217217466630094096355 : Int) * ((693 * 2 ^ 429 : Nat) : Int) * ((13 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge33 : ((q11EdgeS003G016082F00AtanDown * q11EdgeS003G016082F00AtanH0) - ((q11EdgeS003G016082F00AtanDown * q11EdgeS003G016082F00AtanP6) / (13 : Rat))) = N3.frac (369578796573875122090884276793985587641870448190037973895332493516561658185193999958437801066993166146754182828650856278980344950038674217217466630094096355) (((9009 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge28).trans (N3.sub hInt29 hInt30 hInt31 hInt32)
  have hInt34 : (((693 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt35 : (((13 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt36 : (((9009 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt37 : ((94064127795879339667538429190129993527126089640625766443674444953812032716726857447192000991110165742094774592094879487854907753465 : Int) * ((13 * 2 ^ 507 : Nat) : Int) + (33188181315522084892875602298071390071169970053523609908592819556341826841023975300427659250435675229024150743226294357472120651060791015625 : Int) * ((693 * 2 ^ 429 : Nat) : Int)) * (((9009 * 2 ^ 507 : Nat) : Int) : Int) = (369578796573921120910187590403647113226655575136676615473826677239894967833099089730439460296759558882475286674518283751910456594018130576439836886441752605 : Int) * ((693 * 2 ^ 429 : Nat) : Int) * ((13 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge38 : ((q11EdgeS003G016082F00AtanDown * q11EdgeS003G016082F00AtanH0) + ((q11EdgeS003G016082F00AtanDown * q11EdgeS003G016082F00AtanP6) / (13 : Rat))) = N3.frac (369578796573921120910187590403647113226655575136676615473826677239894967833099089730439460296759558882475286674518283751910456594018130576439836886441752605) (((9009 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge28).trans (N3.add hInt34 hInt35 hInt36 hInt37)
  have hInt39 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((107997409491 : Int) * 549755813888 - (53998704745 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 549755813888 := rfl
  have hBridge43 : (q11EdgeS003G016082F00AtanUp - q11EdgeS003G016082F00AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (((9009 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt45 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (((9009 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt47 : ((369578796573921120910187590403647113226655575136676615473826677239894967833099089730439460296759558882475286674518283751910456594018130576439836886441752605 : Int) * 1099511627776 + (1 : Int) * ((9009 * 2 ^ 507 : Nat) : Int)) * (((9009 * 2 ^ 507 : Nat) : Int) : Int) = (369578796577354205955328798168846919066890760103533197586530379034095424992433193001316812405116960943327215283915119789809962485822951232310772941412988957 : Int) * ((9009 * 2 ^ 507 : Nat) : Int) * 1099511627776 := rfl
  have hBridge48 : (((q11EdgeS003G016082F00AtanDown * q11EdgeS003G016082F00AtanH0) + ((q11EdgeS003G016082F00AtanDown * q11EdgeS003G016082F00AtanP6) / (13 : Rat))) + (q11EdgeS003G016082F00AtanUp - q11EdgeS003G016082F00AtanDown)) = N3.frac (369578796577354205955328798168846919066890760103533197586530379034095424992433193001316812405116960943327215283915119789809962485822951232310772941412988957) (((9009 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge38 hBridge43).trans (N3.add hInt44 hInt45 hInt46 hInt47)
  have hInt49 : (2 : Nat) * 6 + 1 = 13 := rfl
  have hBridge50 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt49
  have hBridge51 : q11EdgeS003G016082F00AtanSeries.lo = N3.frac (369578796573875122090884276793985587641870448190037973895332493516561658185193999958437801066993166146754182828650856278980344950038674217217466630094096355) (((9009 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_4e1949330fb028fc
  have hBridge52 : q11EdgeS003G016082F00AtanSeries.hi = N3.frac (369578796577354205955328798168846919066890760103533197586530379034095424992433193001316812405116960943327215283915119789809962485822951232310772941412988957) (((9009 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_7653c1d9cfecb107
  have hInt53 : (((9009 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt54 : (((9009 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt55 : (369578796573875122090884276793985587641870448190037973895332493516561658185193999958437801066993166146754182828650856278980344950038674217217466630094096355 : Int) * ((9009 * 2 ^ 507 : Nat) : Int) = (369578796573875122090884276793985587641870448190037973895332493516561658185193999958437801066993166146754182828650856278980344950038674217217466630094096355 : Int) * ((9009 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge56 : ((q11EdgeS003G016082F00AtanDown * q11EdgeS003G016082F00AtanH0) - ((q11EdgeS003G016082F00AtanDown * q11EdgeS003G016082F00AtanP6) / (13 : Rat))) = q11EdgeS003G016082F00AtanSeries.lo := by simpa only [hBridge33, hBridge51] using N3.eq hInt53 hInt54 hInt55
  have hInt57 : (((9009 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt58 : (((9009 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt59 : (369578796577354205955328798168846919066890760103533197586530379034095424992433193001316812405116960943327215283915119789809962485822951232310772941412988957 : Int) * ((9009 * 2 ^ 507 : Nat) : Int) = (369578796577354205955328798168846919066890760103533197586530379034095424992433193001316812405116960943327215283915119789809962485822951232310772941412988957 : Int) * ((9009 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge60 : (((q11EdgeS003G016082F00AtanDown * q11EdgeS003G016082F00AtanH0) + ((q11EdgeS003G016082F00AtanDown * q11EdgeS003G016082F00AtanP6) / (13 : Rat))) + (q11EdgeS003G016082F00AtanUp - q11EdgeS003G016082F00AtanDown)) = q11EdgeS003G016082F00AtanSeries.hi := by simpa only [hBridge48, hBridge52] using N3.eq hInt57 hInt58 hInt59
  simp only [q11QIFields082, q11AtserFinish082, abs_of_nonneg hBridge11, nAtan, hBridge50]
  exact ⟨hBridge56, hBridge60⟩
private theorem root158SharedFracBridge_ff3350a2a94b5c81 : q11EdgeS003G016082F00AtanShifted.lo = N3.frac (369578796573875122090884276793985587641870448190037973895332493516561658185193999958437801066993166146754182828650856278980344950038674217217466630094096355) (((9009 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS003G016082F00AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_115d109f539d06c5 : q11EdgeS003G016082F00AtanShifted.hi = N3.frac (369578796577354205955328798168846919066890760103533197586530379034095424992433193001316812405116960943327215283915119789809962485822951232310772941412988957) (((9009 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS003G016082F00AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G016082F00AtanShifted_exact : atanS q11EdgeS003G016082F00AtanReduced = q11EdgeS003G016082F00AtanShifted := by
  refine q11AtanS082_exact q11EdgeS003G016082F00AtanReduced q11EdgeS003G016082F00AtanRatio q11EdgeS003G016082F00AtanIndex q11EdgeS003G016082F00AtanSeries q11EdgeS003G016082F00AtanShifted
    q11EdgeS003G016082F00AtanIndex_exact q11EdgeS003G016082F00AtanRatio_exact q11EdgeS003G016082F00AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G016082F00AtanSeries.lo = N3.frac (369578796573875122090884276793985587641870448190037973895332493516561658185193999958437801066993166146754182828650856278980344950038674217217466630094096355) (((9009 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_4e1949330fb028fc
  have hBridge5 : q11EdgeS003G016082F00AtanSeries.hi = N3.frac (369578796577354205955328798168846919066890760103533197586530379034095424992433193001316812405116960943327215283915119789809962485822951232310772941412988957) (((9009 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_7653c1d9cfecb107
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (((9009 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt8 : (((9009 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt9 : ((0 : Int) * ((9009 * 2 ^ 507 : Nat) : Int) + (369578796573875122090884276793985587641870448190037973895332493516561658185193999958437801066993166146754182828650856278980344950038674217217466630094096355 : Int) * 1) * (((9009 * 2 ^ 507 : Nat) : Int) : Int) = (369578796573875122090884276793985587641870448190037973895332493516561658185193999958437801066993166146754182828650856278980344950038674217217466630094096355 : Int) * 1 * ((9009 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge10 : ((0 : Rat) + q11EdgeS003G016082F00AtanSeries.lo) = N3.frac (369578796573875122090884276793985587641870448190037973895332493516561658185193999958437801066993166146754182828650856278980344950038674217217466630094096355) (((9009 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge4).trans (N3.add hInt6 hInt7 hInt8 hInt9)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((9009 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt13 : (((9009 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt14 : ((0 : Int) * ((9009 * 2 ^ 507 : Nat) : Int) + (369578796577354205955328798168846919066890760103533197586530379034095424992433193001316812405116960943327215283915119789809962485822951232310772941412988957 : Int) * 1) * (((9009 * 2 ^ 507 : Nat) : Int) : Int) = (369578796577354205955328798168846919066890760103533197586530379034095424992433193001316812405116960943327215283915119789809962485822951232310772941412988957 : Int) * 1 * ((9009 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge15 : ((0 : Rat) + q11EdgeS003G016082F00AtanSeries.hi) = N3.frac (369578796577354205955328798168846919066890760103533197586530379034095424992433193001316812405116960943327215283915119789809962485822951232310772941412988957) (((9009 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge5).trans (N3.add hInt11 hInt12 hInt13 hInt14)
  have hBridge16 : q11EdgeS003G016082F00AtanShifted.lo = N3.frac (369578796573875122090884276793985587641870448190037973895332493516561658185193999958437801066993166146754182828650856278980344950038674217217466630094096355) (((9009 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_ff3350a2a94b5c81
  have hBridge17 : q11EdgeS003G016082F00AtanShifted.hi = N3.frac (369578796577354205955328798168846919066890760103533197586530379034095424992433193001316812405116960943327215283915119789809962485822951232310772941412988957) (((9009 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_115d109f539d06c5
  have hInt18 : (((9009 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt19 : (((9009 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt20 : (369578796573875122090884276793985587641870448190037973895332493516561658185193999958437801066993166146754182828650856278980344950038674217217466630094096355 : Int) * ((9009 * 2 ^ 507 : Nat) : Int) = (369578796573875122090884276793985587641870448190037973895332493516561658185193999958437801066993166146754182828650856278980344950038674217217466630094096355 : Int) * ((9009 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge21 : ((0 : Rat) + q11EdgeS003G016082F00AtanSeries.lo) = q11EdgeS003G016082F00AtanShifted.lo := by simpa only [hBridge10, hBridge16] using N3.eq hInt18 hInt19 hInt20
  have hInt22 : (((9009 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt23 : (((9009 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt24 : (369578796577354205955328798168846919066890760103533197586530379034095424992433193001316812405116960943327215283915119789809962485822951232310772941412988957 : Int) * ((9009 * 2 ^ 507 : Nat) : Int) = (369578796577354205955328798168846919066890760103533197586530379034095424992433193001316812405116960943327215283915119789809962485822951232310772941412988957 : Int) * ((9009 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge25 : ((0 : Rat) + q11EdgeS003G016082F00AtanSeries.hi) = q11EdgeS003G016082F00AtanShifted.hi := by simpa only [hBridge15, hBridge17] using N3.eq hInt22 hInt23 hInt24
  simp only [q11QIFields082, q11EdgeS003G016082F00AtanIndex, atTab, add, pt]
  exact ⟨hBridge21, hBridge25⟩
private theorem root158SharedFracBridge_518a5bb622e54cce : q11EdgeS003G016082F00AtanPositive.lo = N3.frac (530217426863530445873046032959432133284286884332946777461313428553971726081738512999199515362363262275434689728883292425080176989733549613180903690825694727299894280569971) (((859165191650390625 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS003G016082F00AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_4c9f95939223d542 : q11EdgeS003G016082F00AtanPositive.hi = N3.frac (530217426863862237167460372597784011486102256851474373150999489608289870693845825686252525896276112765827069091256002525632155477097326561167068813851674414594964880243597) (((859165191650390625 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS003G016082F00AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G016082F00AtanPositive_exact : atanP q11EdgeS003G016082F00AtanMagnitude = q11EdgeS003G016082F00AtanPositive := by
  refine q11AtanP082_exact q11EdgeS003G016082F00AtanMagnitude q11EdgeS003G016082F00AtanReduced q11EdgeS003G016082F00AtanShifted q11EdgeS003G016082F00AtanPositive
    q11EdgeS003G016082F00AtanReduced_exact q11EdgeS003G016082F00AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G016082F00AtanMagnitude = N3.frac (32498398668550269627) (3192092543750000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (3192092543750000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 3192092543749999999 rfl
  have hInt7 : (1 : Int) * 3192092543750000000 < (32498398668550269627 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 29306306124800269626 rfl
  have hBridge8 : (1 : Rat) < q11EdgeS003G016082F00AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS003G016082F00AtanShifted.lo = N3.frac (369578796573875122090884276793985587641870448190037973895332493516561658185193999958437801066993166146754182828650856278980344950038674217217466630094096355) (((9009 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_ff3350a2a94b5c81
  have hBridge24 : q11EdgeS003G016082F00AtanShifted.hi = N3.frac (369578796577354205955328798168846919066890760103533197586530379034095424992433193001316812405116960943327215283915119789809962485822951232310772941412988957) (((9009 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_115d109f539d06c5
  have hInt25 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (((9009 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt32 : (((859165191650390625 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt33 : ((157079632679489661923 : Int) * ((9009 * 2 ^ 507 : Nat) : Int) - (369578796577354205955328798168846919066890760103533197586530379034095424992433193001316812405116960943327215283915119789809962485822951232310772941412988957 : Int) * 100000000000000000000) * (((859165191650390625 * 2 ^ 507 : Nat) : Int) : Int) = (530217426863530445873046032959432133284286884332946777461313428553971726081738512999199515362363262275434689728883292425080176989733549613180903690825694727299894280569971 : Int) * 100000000000000000000 * ((9009 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS003G016082F00AtanShifted.hi) = N3.frac (530217426863530445873046032959432133284286884332946777461313428553971726081738512999199515362363262275434689728883292425080176989733549613180903690825694727299894280569971) (((859165191650390625 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (((9009 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt42 : (((859165191650390625 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt43 : ((314159265358979323847 : Int) * ((9009 * 2 ^ 507 : Nat) : Int) - (369578796573875122090884276793985587641870448190037973895332493516561658185193999958437801066993166146754182828650856278980344950038674217217466630094096355 : Int) * 200000000000000000000) * (((859165191650390625 * 2 ^ 507 : Nat) : Int) : Int) = (530217426863862237167460372597784011486102256851474373150999489608289870693845825686252525896276112765827069091256002525632155477097326561167068813851674414594964880243597 : Int) * 200000000000000000000 * ((9009 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS003G016082F00AtanShifted.lo) = N3.frac (530217426863862237167460372597784011486102256851474373150999489608289870693845825686252525896276112765827069091256002525632155477097326561167068813851674414594964880243597) (((859165191650390625 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS003G016082F00AtanPositive.lo = N3.frac (530217426863530445873046032959432133284286884332946777461313428553971726081738512999199515362363262275434689728883292425080176989733549613180903690825694727299894280569971) (((859165191650390625 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_518a5bb622e54cce
  have hBridge46 : q11EdgeS003G016082F00AtanPositive.hi = N3.frac (530217426863862237167460372597784011486102256851474373150999489608289870693845825686252525896276112765827069091256002525632155477097326561167068813851674414594964880243597) (((859165191650390625 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_4c9f95939223d542
  have hInt47 : (((859165191650390625 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt48 : (((859165191650390625 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt49 : (530217426863530445873046032959432133284286884332946777461313428553971726081738512999199515362363262275434689728883292425080176989733549613180903690825694727299894280569971 : Int) * ((859165191650390625 * 2 ^ 507 : Nat) : Int) = (530217426863530445873046032959432133284286884332946777461313428553971726081738512999199515362363262275434689728883292425080176989733549613180903690825694727299894280569971 : Int) * ((859165191650390625 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS003G016082F00AtanShifted.hi) = q11EdgeS003G016082F00AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((859165191650390625 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt52 : (((859165191650390625 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt53 : (530217426863862237167460372597784011486102256851474373150999489608289870693845825686252525896276112765827069091256002525632155477097326561167068813851674414594964880243597 : Int) * ((859165191650390625 * 2 ^ 507 : Nat) : Int) = (530217426863862237167460372597784011486102256851474373150999489608289870693845825686252525896276112765827069091256002525632155477097326561167068813851674414594964880243597 : Int) * ((859165191650390625 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS003G016082F00AtanShifted.lo) = q11EdgeS003G016082F00AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS003G016082F00AtanValue_exact : atanI q11EdgeS003G016082F00AtanArgument = q11EdgeS003G016082F00AtanValue := by
  refine q11AtanI082_exact q11EdgeS003G016082F00AtanArgument q11EdgeS003G016082F00AtanMagnitude q11EdgeS003G016082F00AtanPositive q11EdgeS003G016082F00AtanValue
    q11EdgeS003G016082F00AtanMagnitude_exact q11EdgeS003G016082F00AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G016082F00AtanArgument = N3.frac (32498398668550269627) (3192092543750000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (3192092543750000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 3192092543749999999 rfl
  have hInt7 : (0 : Int) * 3192092543750000000 ≤ (32498398668550269627 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 32498398668550269627 rfl
  have hBridge8 : (0 : Rat) ≤ q11EdgeS003G016082F00AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS003G016082F00AtanPositive.lo = N3.frac (530217426863530445873046032959432133284286884332946777461313428553971726081738512999199515362363262275434689728883292425080176989733549613180903690825694727299894280569971) (((859165191650390625 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_518a5bb622e54cce
  have hBridge10 : q11EdgeS003G016082F00AtanPositive.hi = N3.frac (530217426863862237167460372597784011486102256851474373150999489608289870693845825686252525896276112765827069091256002525632155477097326561167068813851674414594964880243597) (((859165191650390625 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_4c9f95939223d542
  have hInt11 : 0 < ((859165191650390625 * 2 ^ 507) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 859165191650390625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt12 : (1619456731425 : Int) * ((859165191650390625 * 2 ^ 507 : Nat) : Int) ≤ (530217426863530445873046032959432133284286884332946777461313428553971726081738512999199515362363262275434689728883292425080176989733549613180903690825694727299894280569971 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 10916002313770630412677803009545630046709255919267909273885489539306499046170221266174670905427518884836877474900293115982638272243059555216931551407185742201263275114496 rfl
  have hInt13 : (530217426863530445873046032959432133284286884332946777461313428553971726081738512999199515362363262275434689728883292425080176989733549613180903690825694727299894280569971 : Int) * 1099511627776 < ((1619456731425 : Int)+1) * ((859165191650390625 * 2 ^ 507 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 349069056115628076947537357863499301133951488621771771981668367091285168090178815171122451430559670467852797052750935884530524132809204922534981352068014257798736724885503 rfl
  have hBridge14 : (rdn q11EdgeS003G016082F00AtanPositive.lo) = N3.frac (1619456731425) 1099511627776 := root129_rdn_cert (1619456731425 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((859165191650390625 * 2 ^ 507) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 859165191650390625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt16 : ((1619456731427 : Int)-1) * ((859165191650390625 * 2 ^ 507 : Nat) : Int) < (530217426863862237167460372597784011486102256851474373150999489608289870693845825686252525896276112765827069091256002525632155477097326561167068813851674414594964880243597 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 15739330087788555412855401681412774932141966920550592269393569138990322044493277372670641784885211200274651205711566854150115006844494623679243362846527210190240871350271 rfl
  have hInt17 : (530217426863862237167460372597784011486102256851474373150999489608289870693845825686252525896276112765827069091256002525632155477097326561167068813851674414594964880243597 : Int) * 1099511627776 ≤ (1619456731427 : Int) * ((859165191650390625 * 2 ^ 507 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 344245728341610151947359759191632156248518777620489088986160287491601345091855759064626480551101978152415023321939662146363047398207769854072669540628672789809759128649728 rfl
  have hBridge18 : (rup q11EdgeS003G016082F00AtanPositive.hi) = N3.frac (1619456731427) 1099511627776 := root129_rup_cert (1619456731427 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS003G016082F00AtanValue.lo = N3.frac (1619456731425) (1099511627776) := rfl
  have hBridge20 : q11EdgeS003G016082F00AtanValue.hi = N3.frac (1619456731427) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1619456731425 : Int) * 1099511627776 = (1619456731425 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn q11EdgeS003G016082F00AtanPositive.lo) = q11EdgeS003G016082F00AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1619456731427 : Int) * 1099511627776 = (1619456731427 : Int) * 1099511627776 := rfl
  have hBridge28 : (rup q11EdgeS003G016082F00AtanPositive.hi) = q11EdgeS003G016082F00AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS003G016082F00 : EV := ⟨⟨((639267272301 : Rat) / 1099511627776), ((639267272305 : Rat) / 1099511627776)⟩, ⟨((290851903941 : Rat) / 274877906944), ((1163407615765 : Rat) / 1099511627776)⟩, ⟨((1619456731425 : Rat) / 1099511627776), ((1619456731427 : Rat) / 1099511627776)⟩⟩
theorem q11EdgeS003G016082F00AtU_exact : edge q11EdgeS003G016082F00U q11EdgeS003G016082Y = q11EdgeS003G016082F00 := by
  refine q11Edge082_exact q11EdgeS003G016082F00U q11EdgeS003G016082Y q11EdgeS003G016082F00LogArgument q11EdgeS003G016082F00AtanArgument q11EdgeS003G016082F00LogValue q11EdgeS003G016082F00AtanValue q11EdgeS003G016082F00
    q11EdgeS003G016082F00LogArgument_exact q11EdgeS003G016082F00AtanArgument_exact q11EdgeS003G016082F00LogValue_exact q11EdgeS003G016082F00AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G016082F00U = N3.frac (227488790679851887389) (79343669753721805000) := rfl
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
  have hInt18 : (0 : Int) * 79343669753721805000 ≤ (227488790679851887389 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 227488790679851887389 rfl
  have hBridge19 : (0 : Rat) ≤ q11EdgeS003G016082F00U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt21 : 0 < (15868733950744361 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 15868733950744360 rfl
  have hInt22 : (0 : Int) * 15868733950744361 ≤ (4468929561250000 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 4468929561250000 rfl
  have hBridge23 : (0 : Rat) ≤ q11EdgeS003G016082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS003G016082F00LogValue.lo = N3.frac (290851903941) (137438953472) := rfl
  have hBridge25 : q11EdgeS003G016082F00LogValue.hi = N3.frac (1163407615765) (549755813888) := rfl
  have hInt26 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) * (290851903941 : Int) * (274877906944 : Int) = (290851903941 : Int) * 2 * 137438953472 := rfl
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS003G016082F00LogValue.lo) = N3.frac (290851903941) (274877906944) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1 : Int) * (1163407615765 : Int) * (1099511627776 : Int) = (1163407615765 : Int) * 2 * 549755813888 := rfl
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS003G016082F00LogValue.hi) = N3.frac (1163407615765) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS003G016082F00AtanValue.lo = N3.frac (1619456731425) (1099511627776) := rfl
  have hBridge37 : q11EdgeS003G016082F00AtanValue.hi = N3.frac (1619456731427) (1099511627776) := rfl
  have hInt38 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : ((290851903941 : Int) * 1 - (1 : Int) * 274877906944) * (274877906944 : Int) = (15973996997 : Int) * 274877906944 * 1 := rfl
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G016082F00LogValue.lo) - (1 : Rat)) = N3.frac (15973996997) (274877906944) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (79343669753721805000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt44 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (21809821871159009712453713920000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (227488790679851887389 : Int) * (15973996997 : Int) * (21809821871159009712453713920000 : Int) = (3633905259171115637556668170833 : Int) * 79343669753721805000 * 274877906944 := rfl
  have hBridge47 : (q11EdgeS003G016082F00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G016082F00LogValue.lo) - (1 : Rat))) = N3.frac (3633905259171115637556668170833) (21809821871159009712453713920000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (15868733950744361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt50 : (1090491093557950485622685696 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (4468929561250000 : Int) * (1619456731425 : Int) * (1090491093557950485622685696 : Int) = (452327378764405271080078125 : Int) * 15868733950744361 * 1099511627776 := rfl
  have hBridge52 : (q11EdgeS003G016082Y * q11EdgeS003G016082F00AtanValue.lo) = N3.frac (452327378764405271080078125) (1090491093557950485622685696) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (21809821871159009712453713920000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (1090491093557950485622685696 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt55 : (21809821871159009712453713920000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt56 : ((3633905259171115637556668170833 : Int) * 1090491093557950485622685696 + (452327378764405271080078125 : Int) * 21809821871159009712453713920000) * (21809821871159009712453713920000 : Int) = (12680452834459221059158230670833 : Int) * 21809821871159009712453713920000 * 1090491093557950485622685696 := rfl
  have hBridge57 : ((q11EdgeS003G016082F00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G016082F00LogValue.lo) - (1 : Rat))) + (q11EdgeS003G016082Y * q11EdgeS003G016082F00AtanValue.lo)) = N3.frac (12680452834459221059158230670833) (21809821871159009712453713920000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt59 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt60 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt61 : ((1163407615765 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (63895987989 : Int) * 1099511627776 * 1 := rfl
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G016082F00LogValue.hi) - (1 : Rat)) = N3.frac (63895987989) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (79343669753721805000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt64 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt65 : (87239287484636038849814855680000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt66 : (227488790679851887389 : Int) * (63895987989 : Int) * (87239287484636038849814855680000 : Int) = (14535621036911951340906524570721 : Int) * 79343669753721805000 * 1099511627776 := rfl
  have hBridge67 : (q11EdgeS003G016082F00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G016082F00LogValue.hi) - (1 : Rat))) = N3.frac (14535621036911951340906524570721) (87239287484636038849814855680000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (15868733950744361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : (1090491093557950485622685696 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt71 : (4468929561250000 : Int) * (1619456731427 : Int) * (1090491093557950485622685696 : Int) = (452327378764963887275234375 : Int) * 15868733950744361 * 1099511627776 := rfl
  have hBridge72 : (q11EdgeS003G016082Y * q11EdgeS003G016082F00AtanValue.hi) = N3.frac (452327378764963887275234375) (1090491093557950485622685696) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (87239287484636038849814855680000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (1090491093557950485622685696 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (87239287484636038849814855680000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : ((14535621036911951340906524570721 : Int) * 1090491093557950485622685696 + (452327378764963887275234375 : Int) * 87239287484636038849814855680000) * (87239287484636038849814855680000 : Int) = (50721811338109062322925274570721 : Int) * 87239287484636038849814855680000 * 1090491093557950485622685696 := rfl
  have hBridge77 : ((q11EdgeS003G016082F00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G016082F00LogValue.hi) - (1 : Rat))) + (q11EdgeS003G016082Y * q11EdgeS003G016082F00AtanValue.hi)) = N3.frac (50721811338109062322925274570721) (87239287484636038849814855680000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (21809821871159009712453713920000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt79 : (639267272301 : Int) * 21809821871159009712453713920000 ≤ (12680452834459221059158230670833 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 6539211127432949880286145937408 rfl
  have hInt80 : (12680452834459221059158230670833 : Int) * 1099511627776 < ((639267272301 : Int)+1) * 21809821871159009712453713920000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 15270610743726059832167567982591 rfl
  have hBridge81 : (rdn ((q11EdgeS003G016082F00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G016082F00LogValue.lo) - (1 : Rat))) + (q11EdgeS003G016082Y * q11EdgeS003G016082F00AtanValue.lo))) = N3.frac (639267272301) 1099511627776 := root129_rdn_cert (639267272301 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (87239287484636038849814855680000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt83 : ((639267272305 : Int)-1) * 87239287484636038849814855680000 < (50721811338109062322925274570721 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 63701952760084099294165253226495 rfl
  have hInt84 : (50721811338109062322925274570721 : Int) * 1099511627776 ≤ (639267272305 : Int) * 87239287484636038849814855680000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 23537334724551939555649602453504 rfl
  have hBridge85 : (rup ((q11EdgeS003G016082F00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G016082F00LogValue.hi) - (1 : Rat))) + (q11EdgeS003G016082Y * q11EdgeS003G016082F00AtanValue.hi))) = N3.frac (639267272305) 1099511627776 := root129_rup_cert (639267272305 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS003G016082F00.g.lo = N3.frac (639267272301) (1099511627776) := rfl
  have hInt87 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (639267272301 : Int) * 1099511627776 = (639267272301 : Int) * 1099511627776 := rfl
  have hBridge90 : (rdn ((q11EdgeS003G016082F00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G016082F00LogValue.lo) - (1 : Rat))) + (q11EdgeS003G016082Y * q11EdgeS003G016082F00AtanValue.lo))) = q11EdgeS003G016082F00.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS003G016082F00.g.hi = N3.frac (639267272305) (1099511627776) := rfl
  have hInt92 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (639267272305 : Int) * 1099511627776 = (639267272305 : Int) * 1099511627776 := rfl
  have hBridge95 : (rup ((q11EdgeS003G016082F00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G016082F00LogValue.hi) - (1 : Rat))) + (q11EdgeS003G016082Y * q11EdgeS003G016082F00AtanValue.hi))) = q11EdgeS003G016082F00.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS003G016082F00.l.lo = N3.frac (290851903941) (274877906944) := rfl
  have hInt97 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (290851903941 : Int) * 274877906944 = (290851903941 : Int) * 274877906944 := rfl
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS003G016082F00LogValue.lo) = q11EdgeS003G016082F00.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS003G016082F00.l.hi = N3.frac (1163407615765) (1099511627776) := rfl
  have hInt102 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (1163407615765 : Int) * 1099511627776 = (1163407615765 : Int) * 1099511627776 := rfl
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS003G016082F00LogValue.hi) = q11EdgeS003G016082F00.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS003G016082F00.a.lo = N3.frac (1619456731425) (1099511627776) := rfl
  have hInt107 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (1619456731425 : Int) * 1099511627776 = (1619456731425 : Int) * 1099511627776 := rfl
  have hBridge110 : q11EdgeS003G016082F00AtanValue.lo = q11EdgeS003G016082F00.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS003G016082F00.a.hi = N3.frac (1619456731427) (1099511627776) := rfl
  have hInt112 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt113 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt114 : (1619456731427 : Int) * 1099511627776 = (1619456731427 : Int) * 1099511627776 := rfl
  have hBridge115 : q11EdgeS003G016082F00AtanValue.hi = q11EdgeS003G016082F00.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS003G016082F00_exact : edge (q11EdgeS003G016082X + frequencyEdge 0) q11EdgeS003G016082Y = q11EdgeS003G016082F00 := by
  rw [q11EdgeS003G016082F00U_exact]
  exact q11EdgeS003G016082F00AtU_exact

end Li2Lean.P0.Q11Data
end
