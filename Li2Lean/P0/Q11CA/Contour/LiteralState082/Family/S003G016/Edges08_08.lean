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
def q11EdgeS003G016082P08U : Rat := ((88637368610838728639 : Rat) / 79343669753721805000)
def q11EdgeS003G016082P08LogArgument : Rat := ((8355866399839051668717379209309878792321 : Rat) / 6295417929987668396101649332458025000000)
def q11EdgeS003G016082P08AtanArgument : Rat := ((12662481230119818377 : Rat) / 3192092543750000000)
theorem q11EdgeS003G016082P08U_exact : q11EdgeS003G016082X - pinnedEdge 8 = q11EdgeS003G016082P08U := by
  have hBridge1 : q11EdgeS003G016082X = N3.frac (187816955802990984889) (79343669753721805000) := rfl
  have hBridge2 : pinnedEdge 8 = N3.frac (40) (32) := by simp only [pinnedEdge, pinnedEdge32Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (79343669753721805000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (32 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (79343669753721805000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((187816955802990984889 : Int) * 32 - (40 : Int) * 79343669753721805000) * (79343669753721805000 : Int) = (88637368610838728639 : Int) * 79343669753721805000 * 32 := rfl
  have hBridge7 : (q11EdgeS003G016082X - pinnedEdge 8) = N3.frac (88637368610838728639) (79343669753721805000) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS003G016082P08U = N3.frac (88637368610838728639) (79343669753721805000) := rfl
  have hInt9 : (79343669753721805000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (79343669753721805000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (88637368610838728639 : Int) * 79343669753721805000 = (88637368610838728639 : Int) * 79343669753721805000 := rfl
  have hBridge12 : (q11EdgeS003G016082X - pinnedEdge 8) = q11EdgeS003G016082P08U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS003G016082P08LogArgument_exact : q11EdgeS003G016082P08U ^ 2 + q11EdgeS003G016082Y ^ 2 = q11EdgeS003G016082P08LogArgument := by
  have hBridge1 : q11EdgeS003G016082P08U = N3.frac (88637368610838728639) (79343669753721805000) := rfl
  have hInt2 : (79343669753721805000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (79343669753721805000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (6295417929987668396101649332458025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (88637368610838728639 : Int) * (88637368610838728639 : Int) * (6295417929987668396101649332458025000000 : Int) = (7856583114253698731178316709309878792321 : Int) * 79343669753721805000 * 79343669753721805000 := rfl
  have hBridge6 : (q11EdgeS003G016082P08U * q11EdgeS003G016082P08U) = N3.frac (7856583114253698731178316709309878792321) (6295417929987668396101649332458025000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G016082P08U ^ 2) = (q11EdgeS003G016082P08U * q11EdgeS003G016082P08U) := pow_two q11EdgeS003G016082P08U
  have hBridge8 : (q11EdgeS003G016082P08U ^ 2) = N3.frac (7856583114253698731178316709309878792321) (6295417929987668396101649332458025000000) := hBridge7.trans hBridge6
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
  have hInt20 : ((7856583114253698731178316709309878792321 : Int) * 251816717199506735844065973298321 + (19971331423414117501562500000000 : Int) * 6295417929987668396101649332458025000000) * (6295417929987668396101649332458025000000 : Int) = (8355866399839051668717379209309878792321 : Int) * 6295417929987668396101649332458025000000 * 251816717199506735844065973298321 := rfl
  have hBridge21 : ((q11EdgeS003G016082P08U ^ 2) + (q11EdgeS003G016082Y ^ 2)) = N3.frac (8355866399839051668717379209309878792321) (6295417929987668396101649332458025000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS003G016082P08LogArgument = N3.frac (8355866399839051668717379209309878792321) (6295417929987668396101649332458025000000) := rfl
  have hInt23 : (6295417929987668396101649332458025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (6295417929987668396101649332458025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (8355866399839051668717379209309878792321 : Int) * 6295417929987668396101649332458025000000 = (8355866399839051668717379209309878792321 : Int) * 6295417929987668396101649332458025000000 := rfl
  have hBridge26 : ((q11EdgeS003G016082P08U ^ 2) + (q11EdgeS003G016082Y ^ 2)) = q11EdgeS003G016082P08LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS003G016082P08AtanArgument_exact : q11EdgeS003G016082P08U / q11EdgeS003G016082Y = q11EdgeS003G016082P08AtanArgument := by
  have hBridge1 : q11EdgeS003G016082P08U = N3.frac (88637368610838728639) (79343669753721805000) := rfl
  have hBridge2 : q11EdgeS003G016082Y = N3.frac (4468929561250000) (15868733950744361) := rfl
  have hInt3 : (79343669753721805000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (15868733950744361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (3192092543750000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4468929561250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (88637368610838728639 : Int) * 15868733950744361 * (3192092543750000000 : Int) = (12662481230119818377 : Int) * 79343669753721805000 * (4468929561250000 : Int) := rfl
  have hBridge8 : (q11EdgeS003G016082P08U / q11EdgeS003G016082Y) = N3.frac (12662481230119818377) (3192092543750000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS003G016082P08AtanArgument = N3.frac (12662481230119818377) (3192092543750000000) := rfl
  have hInt10 : (3192092543750000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (3192092543750000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (12662481230119818377 : Int) * 3192092543750000000 = (12662481230119818377 : Int) * 3192092543750000000 := rfl
  have hBridge13 : (q11EdgeS003G016082P08U / q11EdgeS003G016082Y) = q11EdgeS003G016082P08AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS003G016082P08LogK : Int := 0
def q11EdgeS003G016082P08LogDown : Rat := ((729687239905 : Rat) / 549755813888)
def q11EdgeS003G016082P08LogUp : Rat := ((1459374479811 : Rat) / 1099511627776)
def q11EdgeS003G016082P08LogY : Rat := ((179931426017 : Rat) / 1279443053793)
theorem q11EdgeS003G016082P08LogK_exact : logRed q11EdgeS003G016082P08LogArgument = q11EdgeS003G016082P08LogK := by
  have hBridge1 : q11EdgeS003G016082P08LogArgument = N3.frac (8355866399839051668717379209309878792321) (6295417929987668396101649332458025000000) := rfl
  have hInt2 : (6295417929987668396101649332458025000000 : Nat) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.natNe0 _ rfl
  have hInt3 : (-1832412303422031298020589898451002417919 : Int) * 8355866399839051668717379209309878792321 + (2432148678149128843387518598118811609706 : Int) * 6295417929987668396101649332458025000000 = 1 := rfl
  have hBridge4 : q11EdgeS003G016082P08LogArgument.num = (8355866399839051668717379209309878792321 : Int) ∧ q11EdgeS003G016082P08LogArgument.den = (6295417929987668396101649332458025000000 : Nat) := N3.canonical hInt2 (-1832412303422031298020589898451002417919) (2432148678149128843387518598118811609706) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 132 ≤ 8355866399839051668717379209309878792321 := Nat.le_of_ble_eq_true rfl
  have hInt6 : (8355866399839051668717379209309878792321 : Nat) < 2 ^ (132 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge7 : Nat.log2 8355866399839051668717379209309878792321 = 132 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 132 ≤ 6295417929987668396101649332458025000000 := Nat.le_of_ble_eq_true rfl
  have hInt9 : (6295417929987668396101649332458025000000 : Nat) < 2 ^ (132 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge10 : Nat.log2 6295417929987668396101649332458025000000 = 132 := N3.log2 hInt8 hInt9
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : 0 ≤ (0 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 0 rfl
  have hInt13 : ((2 : Int) ^ 0) = 1 := rfl
  have hBridge14 : pow2z (0 : Int) = (1 : Rat) := by rw [root129_pow2z_nonneg _ hInt12]; exact_mod_cast hInt13
  have hBridge15 : pow2z (0 : Int) = (1 : Rat) := hBridge14
  have hBridge16 : pow2z (0 : Int) = N3.frac (1) (1) := hBridge15.trans hBridge11
  have hInt17 : (6295417929987668396101649332458025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (6295417929987668396101649332458025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (8355866399839051668717379209309878792321 : Int) * 1 * (6295417929987668396101649332458025000000 : Int) = (8355866399839051668717379209309878792321 : Int) * 6295417929987668396101649332458025000000 * (1 : Int) := rfl
  have hBridge22 : (q11EdgeS003G016082P08LogArgument / pow2z (0 : Int)) = N3.frac (8355866399839051668717379209309878792321) (6295417929987668396101649332458025000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt41 : (8355866399839051668717379209309878792321 : Int) * 3 ≤ (4 : Int) * 6295417929987668396101649332458025000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 114072520433518578254459701902463623037 rfl
  have hBridge42 : (q11EdgeS003G016082P08LogArgument / pow2z (0 : Int)) ≤ ((4 : Rat) / (3 : Rat)) := by simpa only [hBridge22, hBridge30] using N3.le hInt39 hInt40 hInt41
  have hInt43 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt44 : 0 < (6295417929987668396101649332458025000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 6295417929987668396101649332458024999999 rfl
  have hInt45 : (2 : Int) * 6295417929987668396101649332458025000000 ≤ (8355866399839051668717379209309878792321 : Int) * 3 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 12476763339541818213948838963013586376963 rfl
  have hBridge46 : ((2 : Rat) / (3 : Rat)) ≤ (q11EdgeS003G016082P08LogArgument / pow2z (0 : Int)) := by simpa only [hBridge38, hBridge22] using N3.le hInt43 hInt44 hInt45
  have hInt47 : (132 : Int) - 132 = 0 := rfl
  have he : (Nat.log2 q11EdgeS003G016082P08LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS003G016082P08LogArgument.den : Int) = 0 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 8355866399839051668717379209309878792321 : Int) - (Nat.log2 6295417929987668396101649332458025000000 : Int)) = 0
    rw [hBridge7, hBridge10]
    exact hInt47
  exact root129_logRed_middle q11EdgeS003G016082P08LogArgument (0) he hBridge42 hBridge46
theorem q11EdgeS003G016082P08LogDown_exact : rdn (q11EdgeS003G016082P08LogArgument / pow2z q11EdgeS003G016082P08LogK) = q11EdgeS003G016082P08LogDown := by
  have hBridge1 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt2 : 0 ≤ (0 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 0 rfl
  have hInt3 : ((2 : Int) ^ 0) = 1 := rfl
  have hBridge4 : pow2z (0 : Int) = (1 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (0 : Int) = (1 : Rat) := hBridge4
  have hBridge6 : pow2z (0 : Int) = N3.frac (1) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS003G016082P08LogK = pow2z (0 : Int) := by simp only [q11EdgeS003G016082P08LogK]
  have hBridge8 : pow2z q11EdgeS003G016082P08LogK = N3.frac (1) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G016082P08LogArgument = N3.frac (8355866399839051668717379209309878792321) (6295417929987668396101649332458025000000) := rfl
  have hInt10 : (6295417929987668396101649332458025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (6295417929987668396101649332458025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (8355866399839051668717379209309878792321 : Int) * 1 * (6295417929987668396101649332458025000000 : Int) = (8355866399839051668717379209309878792321 : Int) * 6295417929987668396101649332458025000000 * (1 : Int) := rfl
  have hBridge15 : (q11EdgeS003G016082P08LogArgument / pow2z q11EdgeS003G016082P08LogK) = N3.frac (8355866399839051668717379209309878792321) (6295417929987668396101649332458025000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (6295417929987668396101649332458025000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : (1459374479810 : Int) * 6295417929987668396101649332458025000000 ≤ (8355866399839051668717379209309878792321 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3519999407993186090000661507148509108096 rfl
  have hInt18 : (8355866399839051668717379209309878792321 : Int) * 1099511627776 < ((1459374479810 : Int)+1) * 6295417929987668396101649332458025000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2775418521994482306100987825309515891903 rfl
  have hBridge19 : (rdn (q11EdgeS003G016082P08LogArgument / pow2z q11EdgeS003G016082P08LogK)) = N3.frac (1459374479810) 1099511627776 := root129_rdn_cert (1459374479810 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS003G016082P08LogDown = N3.frac (729687239905) (549755813888) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1459374479810 : Int) * 549755813888 = (729687239905 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn (q11EdgeS003G016082P08LogArgument / pow2z q11EdgeS003G016082P08LogK)) = q11EdgeS003G016082P08LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS003G016082P08LogUp_exact : rup (q11EdgeS003G016082P08LogArgument / pow2z q11EdgeS003G016082P08LogK) = q11EdgeS003G016082P08LogUp := by
  have hBridge1 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt2 : 0 ≤ (0 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 0 rfl
  have hInt3 : ((2 : Int) ^ 0) = 1 := rfl
  have hBridge4 : pow2z (0 : Int) = (1 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (0 : Int) = (1 : Rat) := hBridge4
  have hBridge6 : pow2z (0 : Int) = N3.frac (1) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS003G016082P08LogK = pow2z (0 : Int) := by simp only [q11EdgeS003G016082P08LogK]
  have hBridge8 : pow2z q11EdgeS003G016082P08LogK = N3.frac (1) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G016082P08LogArgument = N3.frac (8355866399839051668717379209309878792321) (6295417929987668396101649332458025000000) := rfl
  have hInt10 : (6295417929987668396101649332458025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (6295417929987668396101649332458025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (8355866399839051668717379209309878792321 : Int) * 1 * (6295417929987668396101649332458025000000 : Int) = (8355866399839051668717379209309878792321 : Int) * 6295417929987668396101649332458025000000 * (1 : Int) := rfl
  have hBridge15 : (q11EdgeS003G016082P08LogArgument / pow2z q11EdgeS003G016082P08LogK) = N3.frac (8355866399839051668717379209309878792321) (6295417929987668396101649332458025000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (6295417929987668396101649332458025000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : ((1459374479811 : Int)-1) * 6295417929987668396101649332458025000000 < (8355866399839051668717379209309878792321 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 3519999407993186090000661507148509108095 rfl
  have hInt18 : (8355866399839051668717379209309878792321 : Int) * 1099511627776 ≤ (1459374479811 : Int) * 6295417929987668396101649332458025000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2775418521994482306100987825309515891904 rfl
  have hBridge19 : (rup (q11EdgeS003G016082P08LogArgument / pow2z q11EdgeS003G016082P08LogK)) = N3.frac (1459374479811) 1099511627776 := root129_rup_cert (1459374479811 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS003G016082P08LogUp = N3.frac (1459374479811) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1459374479811 : Int) * 1099511627776 = (1459374479811 : Int) * 1099511627776 := rfl
  have hBridge24 : (rup (q11EdgeS003G016082P08LogArgument / pow2z q11EdgeS003G016082P08LogK)) = q11EdgeS003G016082P08LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS003G016082P08LogY_exact : logCoordinate q11EdgeS003G016082P08LogDown = q11EdgeS003G016082P08LogY := by
  have hBridge1 : q11EdgeS003G016082P08LogDown = N3.frac (729687239905) (549755813888) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((729687239905 : Int) * 1 - (1 : Int) * 549755813888) * (549755813888 : Int) = (179931426017 : Int) * 549755813888 * 1 := rfl
  have hBridge7 : (q11EdgeS003G016082P08LogDown - (1 : Rat)) = N3.frac (179931426017) (549755813888) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : ((729687239905 : Int) * 1 + (1 : Int) * 549755813888) * (549755813888 : Int) = (1279443053793 : Int) * 549755813888 * 1 := rfl
  have hBridge13 : (q11EdgeS003G016082P08LogDown + (1 : Rat)) = N3.frac (1279443053793) (549755813888) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1279443053793 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1279443053793 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (179931426017 : Int) * 549755813888 * (1279443053793 : Int) = (179931426017 : Int) * 549755813888 * (1279443053793 : Int) := rfl
  have hBridge19 : ((q11EdgeS003G016082P08LogDown - (1 : Rat)) / (q11EdgeS003G016082P08LogDown + (1 : Rat))) = N3.frac (179931426017) (1279443053793) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS003G016082P08LogDown = ((q11EdgeS003G016082P08LogDown - (1 : Rat)) / (q11EdgeS003G016082P08LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS003G016082P08LogDown = N3.frac (179931426017) (1279443053793) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS003G016082P08LogY = N3.frac (179931426017) (1279443053793) := rfl
  have hInt23 : (1279443053793 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1279443053793 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (179931426017 : Int) * 1279443053793 = (179931426017 : Int) * 1279443053793 := rfl
  have hBridge26 : logCoordinate q11EdgeS003G016082P08LogDown = q11EdgeS003G016082P08LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS003G016082P08LogH0 : Rat := ((72313223012016851183665291989972457143442873568044592434985186197416566571844927200670173981888417930189312914138459402996 : Rat) / 71833956648022612274510320455090053074288813668897774268222334642325393136084002954083865644866220757860713523020454889855)
def q11EdgeS003G016082P08LogH1 : Rat := ((14803448818017407221081310448392520735249259537453957868331714983306927477164172548051216020594869 : Rat) / 43882146865297954125876931476252848679738760321521127212533073708810293613537057568239068858840895)
def q11EdgeS003G016082P08LogH2 : Rat := ((5438294975578989925872692854910367334199165654805720066928609989486021536 : Rat) / 26806859922014147015739097355239572110692610477748894401985375351088665855)
def q11EdgeS003G016082P08LogH3 : Rat := ((3326366938503322990781419142405390724275389591999 : Rat) / 22926199064920172809083504264872473166427547250853)
def q11EdgeS003G016082P08LogH4 : Rat := ((225902440364288058134740 : Rat) / 2000746645210081378728371)
def q11EdgeS003G016082P08LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS003G016082P08LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS003G016082P08LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS003G016082P08LogP1 : Rat := ((32375318068511144484289 : Rat) / 1636974527899157491686849)
def q11EdgeS003G016082P08LogP2 : Rat := ((1048161220037264183139381676351123067767835521 : Rat) / 2679685604990669549113656342647431928543479548801)
def q11EdgeS003G016082P08LogP3 : Rat := ((33934552885785124567949361002971873063960424880043655313763320629569 : Rat) / 4386577078147769511666397749039202709022427169086182720324879602905418049)
def q11EdgeS003G016082P08LogP4 : Rat := ((1098641943190006143324744075204721983771571609109484508195661082337322407759697201309341441 : Rat) / 7180714941594210675143497877932284329411797143521638998414502970532593500396973056620938540537601)
def q11EdgeS003G016082P08LogP5 : Rat := ((35568882354183600218482704975119854570289990951650668185670381671680255796522526432610809409790515934418161120449 : Rat) / 11754647451494609281283506983560190503065442236728726698436382032380518876813745937940996196432654305831753121948801709249)
def q11EdgeS003G016082P08LogP6 : Rat := ((1151553879558147525570397154501809008095615292696827949261967043550652575947330283647929431989863529714224436525029041883719614517125761 : Rat) / 19242058462531422789427983726110451914044698983884513551707593997693058667833831696971646484455255799397211301008510978783808675625254839454966401)
theorem q11EdgeS003G016082P08LogH6_exact : hsum (q11EdgeS003G016082P08LogY ^ 2) 6 0 = q11EdgeS003G016082P08LogH6 := by
  have hBridge1 : q11EdgeS003G016082P08LogY = N3.frac (179931426017) (1279443053793) := rfl
  have hInt2 : (1279443053793 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1279443053793 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1636974527899157491686849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (179931426017 : Int) * (179931426017 : Int) * (1636974527899157491686849 : Int) = (32375318068511144484289 : Int) * 1279443053793 * 1279443053793 := rfl
  have hBridge6 : (q11EdgeS003G016082P08LogY * q11EdgeS003G016082P08LogY) = N3.frac (32375318068511144484289) (1636974527899157491686849) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G016082P08LogY ^ 2) = (q11EdgeS003G016082P08LogY * q11EdgeS003G016082P08LogY) := pow_two q11EdgeS003G016082P08LogY
  have hBridge8 : (q11EdgeS003G016082P08LogY ^ 2) = N3.frac (32375318068511144484289) (1636974527899157491686849) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G016082P08LogH6 = N3.frac (0) (1) := rfl
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge14 : (0 : Rat) = q11EdgeS003G016082P08LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS003G016082P08LogH5_exact : hsum (q11EdgeS003G016082P08LogY ^ 2) 5 1 = q11EdgeS003G016082P08LogH5 := by
  have hBridge1 : q11EdgeS003G016082P08LogY = N3.frac (179931426017) (1279443053793) := rfl
  have hInt2 : (1279443053793 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1279443053793 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1636974527899157491686849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (179931426017 : Int) * (179931426017 : Int) * (1636974527899157491686849 : Int) = (32375318068511144484289 : Int) * 1279443053793 * 1279443053793 := rfl
  have hBridge6 : (q11EdgeS003G016082P08LogY * q11EdgeS003G016082P08LogY) = N3.frac (32375318068511144484289) (1636974527899157491686849) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G016082P08LogY ^ 2) = (q11EdgeS003G016082P08LogY * q11EdgeS003G016082P08LogY) := pow_two q11EdgeS003G016082P08LogY
  have hBridge8 : (q11EdgeS003G016082P08LogY ^ 2) = N3.frac (32375318068511144484289) (1636974527899157491686849) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G016082P08LogH5 = N3.frac (1) (11) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G016082P08LogH6 = N3.frac (0) (1) := rfl
  have hInt19 : (1636974527899157491686849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (32375318068511144484289 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 1636974527899157491686849 * 1 := rfl
  have hBridge23 : ((q11EdgeS003G016082P08LogY ^ 2) * q11EdgeS003G016082P08LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS003G016082P08LogY ^ 2) * q11EdgeS003G016082P08LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS003G016082P08LogY ^ 2) * q11EdgeS003G016082P08LogH6)) = q11EdgeS003G016082P08LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G016082P08LogY ^ 2) 5 0 q11EdgeS003G016082P08LogH6 q11EdgeS003G016082P08LogH5 q11EdgeS003G016082P08LogH6_exact hBridge32
theorem q11EdgeS003G016082P08LogH4_exact : hsum (q11EdgeS003G016082P08LogY ^ 2) 4 2 = q11EdgeS003G016082P08LogH4 := by
  have hBridge1 : q11EdgeS003G016082P08LogY = N3.frac (179931426017) (1279443053793) := rfl
  have hInt2 : (1279443053793 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1279443053793 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1636974527899157491686849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (179931426017 : Int) * (179931426017 : Int) * (1636974527899157491686849 : Int) = (32375318068511144484289 : Int) * 1279443053793 * 1279443053793 := rfl
  have hBridge6 : (q11EdgeS003G016082P08LogY * q11EdgeS003G016082P08LogY) = N3.frac (32375318068511144484289) (1636974527899157491686849) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G016082P08LogY ^ 2) = (q11EdgeS003G016082P08LogY * q11EdgeS003G016082P08LogY) := pow_two q11EdgeS003G016082P08LogY
  have hBridge8 : (q11EdgeS003G016082P08LogY ^ 2) = N3.frac (32375318068511144484289) (1636974527899157491686849) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G016082P08LogH4 = N3.frac (225902440364288058134740) (2000746645210081378728371) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G016082P08LogH5 = N3.frac (1) (11) := rfl
  have hInt19 : (1636974527899157491686849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (18006719806890732408555339 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (32375318068511144484289 : Int) * (1 : Int) * (18006719806890732408555339 : Int) = (32375318068511144484289 : Int) * 1636974527899157491686849 * 11 := rfl
  have hBridge23 : ((q11EdgeS003G016082P08LogY ^ 2) * q11EdgeS003G016082P08LogH5) = N3.frac (32375318068511144484289) (18006719806890732408555339) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (18006719806890732408555339 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (2000746645210081378728371 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 18006719806890732408555339 + (32375318068511144484289 : Int) * 9) * (2000746645210081378728371 : Int) = (225902440364288058134740 : Int) * 9 * 18006719806890732408555339 := rfl
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS003G016082P08LogY ^ 2) * q11EdgeS003G016082P08LogH5)) = N3.frac (225902440364288058134740) (2000746645210081378728371) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (2000746645210081378728371 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (2000746645210081378728371 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (225902440364288058134740 : Int) * 2000746645210081378728371 = (225902440364288058134740 : Int) * 2000746645210081378728371 := rfl
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS003G016082P08LogY ^ 2) * q11EdgeS003G016082P08LogH5)) = q11EdgeS003G016082P08LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G016082P08LogY ^ 2) 4 1 q11EdgeS003G016082P08LogH5 q11EdgeS003G016082P08LogH4 q11EdgeS003G016082P08LogH5_exact hBridge32
theorem q11EdgeS003G016082P08LogH3_exact : hsum (q11EdgeS003G016082P08LogY ^ 2) 3 3 = q11EdgeS003G016082P08LogH3 := by
  have hBridge1 : q11EdgeS003G016082P08LogY = N3.frac (179931426017) (1279443053793) := rfl
  have hInt2 : (1279443053793 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1279443053793 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1636974527899157491686849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (179931426017 : Int) * (179931426017 : Int) * (1636974527899157491686849 : Int) = (32375318068511144484289 : Int) * 1279443053793 * 1279443053793 := rfl
  have hBridge6 : (q11EdgeS003G016082P08LogY * q11EdgeS003G016082P08LogY) = N3.frac (32375318068511144484289) (1636974527899157491686849) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G016082P08LogY ^ 2) = (q11EdgeS003G016082P08LogY * q11EdgeS003G016082P08LogY) := pow_two q11EdgeS003G016082P08LogY
  have hBridge8 : (q11EdgeS003G016082P08LogY ^ 2) = N3.frac (32375318068511144484289) (1636974527899157491686849) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G016082P08LogH3 = N3.frac (3326366938503322990781419142405390724275389591999) (22926199064920172809083504264872473166427547250853) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G016082P08LogH4 = N3.frac (225902440364288058134740) (2000746645210081378728371) := rfl
  have hInt19 : (1636974527899157491686849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (2000746645210081378728371 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (3275171294988596115583357752124639023775363892979 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (32375318068511144484289 : Int) * (225902440364288058134740 : Int) * (3275171294988596115583357752124639023775363892979 : Int) = (7313663359246696456865912897250242928575099860 : Int) * 1636974527899157491686849 * 2000746645210081378728371 := rfl
  have hBridge23 : ((q11EdgeS003G016082P08LogY ^ 2) * q11EdgeS003G016082P08LogH4) = N3.frac (7313663359246696456865912897250242928575099860) (3275171294988596115583357752124639023775363892979) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (3275171294988596115583357752124639023775363892979 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (22926199064920172809083504264872473166427547250853 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 3275171294988596115583357752124639023775363892979 + (7313663359246696456865912897250242928575099860 : Int) * 7) * (22926199064920172809083504264872473166427547250853 : Int) = (3326366938503322990781419142405390724275389591999 : Int) * 7 * 3275171294988596115583357752124639023775363892979 := rfl
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS003G016082P08LogY ^ 2) * q11EdgeS003G016082P08LogH4)) = N3.frac (3326366938503322990781419142405390724275389591999) (22926199064920172809083504264872473166427547250853) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (22926199064920172809083504264872473166427547250853 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (22926199064920172809083504264872473166427547250853 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (3326366938503322990781419142405390724275389591999 : Int) * 22926199064920172809083504264872473166427547250853 = (3326366938503322990781419142405390724275389591999 : Int) * 22926199064920172809083504264872473166427547250853 := rfl
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS003G016082P08LogY ^ 2) * q11EdgeS003G016082P08LogH4)) = q11EdgeS003G016082P08LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G016082P08LogY ^ 2) 3 2 q11EdgeS003G016082P08LogH4 q11EdgeS003G016082P08LogH3 q11EdgeS003G016082P08LogH4_exact hBridge32
theorem q11EdgeS003G016082P08LogH2_exact : hsum (q11EdgeS003G016082P08LogY ^ 2) 2 4 = q11EdgeS003G016082P08LogH2 := by
  have hBridge1 : q11EdgeS003G016082P08LogY = N3.frac (179931426017) (1279443053793) := rfl
  have hInt2 : (1279443053793 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1279443053793 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1636974527899157491686849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (179931426017 : Int) * (179931426017 : Int) * (1636974527899157491686849 : Int) = (32375318068511144484289 : Int) * 1279443053793 * 1279443053793 := rfl
  have hBridge6 : (q11EdgeS003G016082P08LogY * q11EdgeS003G016082P08LogY) = N3.frac (32375318068511144484289) (1636974527899157491686849) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G016082P08LogY ^ 2) = (q11EdgeS003G016082P08LogY * q11EdgeS003G016082P08LogY) := pow_two q11EdgeS003G016082P08LogY
  have hBridge8 : (q11EdgeS003G016082P08LogY ^ 2) = N3.frac (32375318068511144484289) (1636974527899157491686849) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G016082P08LogH2 = N3.frac (5438294975578989925872692854910367334199165654805720066928609989486021536) (26806859922014147015739097355239572110692610477748894401985375351088665855) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G016082P08LogH3 = N3.frac (3326366938503322990781419142405390724275389591999) (22926199064920172809083504264872473166427547250853) := rfl
  have hInt19 : (1636974527899157491686849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (22926199064920172809083504264872473166427547250853 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (5361371984402829403147819471047914422138522095549778880397075070217733171 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (32375318068511144484289 : Int) * (3326366938503322990781419142405390724275389591999 : Int) * (5361371984402829403147819471047914422138522095549778880397075070217733171 : Int) = (15384598235232104544974676772490582412128711851188237306306983853657673 : Int) * 1636974527899157491686849 * 22926199064920172809083504264872473166427547250853 := rfl
  have hBridge23 : ((q11EdgeS003G016082P08LogY ^ 2) * q11EdgeS003G016082P08LogH3) = N3.frac (15384598235232104544974676772490582412128711851188237306306983853657673) (5361371984402829403147819471047914422138522095549778880397075070217733171) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (5361371984402829403147819471047914422138522095549778880397075070217733171 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (26806859922014147015739097355239572110692610477748894401985375351088665855 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 5361371984402829403147819471047914422138522095549778880397075070217733171 + (15384598235232104544974676772490582412128711851188237306306983853657673 : Int) * 5) * (26806859922014147015739097355239572110692610477748894401985375351088665855 : Int) = (5438294975578989925872692854910367334199165654805720066928609989486021536 : Int) * 5 * 5361371984402829403147819471047914422138522095549778880397075070217733171 := rfl
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS003G016082P08LogY ^ 2) * q11EdgeS003G016082P08LogH3)) = N3.frac (5438294975578989925872692854910367334199165654805720066928609989486021536) (26806859922014147015739097355239572110692610477748894401985375351088665855) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (26806859922014147015739097355239572110692610477748894401985375351088665855 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (26806859922014147015739097355239572110692610477748894401985375351088665855 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (5438294975578989925872692854910367334199165654805720066928609989486021536 : Int) * 26806859922014147015739097355239572110692610477748894401985375351088665855 = (5438294975578989925872692854910367334199165654805720066928609989486021536 : Int) * 26806859922014147015739097355239572110692610477748894401985375351088665855 := rfl
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS003G016082P08LogY ^ 2) * q11EdgeS003G016082P08LogH3)) = q11EdgeS003G016082P08LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G016082P08LogY ^ 2) 2 3 q11EdgeS003G016082P08LogH3 q11EdgeS003G016082P08LogH2 q11EdgeS003G016082P08LogH3_exact hBridge32
theorem q11EdgeS003G016082P08LogH1_exact : hsum (q11EdgeS003G016082P08LogY ^ 2) 1 5 = q11EdgeS003G016082P08LogH1 := by
  have hBridge1 : q11EdgeS003G016082P08LogY = N3.frac (179931426017) (1279443053793) := rfl
  have hInt2 : (1279443053793 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1279443053793 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1636974527899157491686849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (179931426017 : Int) * (179931426017 : Int) * (1636974527899157491686849 : Int) = (32375318068511144484289 : Int) * 1279443053793 * 1279443053793 := rfl
  have hBridge6 : (q11EdgeS003G016082P08LogY * q11EdgeS003G016082P08LogY) = N3.frac (32375318068511144484289) (1636974527899157491686849) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G016082P08LogY ^ 2) = (q11EdgeS003G016082P08LogY * q11EdgeS003G016082P08LogY) := pow_two q11EdgeS003G016082P08LogY
  have hBridge8 : (q11EdgeS003G016082P08LogY ^ 2) = N3.frac (32375318068511144484289) (1636974527899157491686849) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G016082P08LogH1 = N3.frac (14803448818017407221081310448392520735249259537453957868331714983306927477164172548051216020594869) (43882146865297954125876931476252848679738760321521127212533073708810293613537057568239068858840895) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G016082P08LogH2 = N3.frac (5438294975578989925872692854910367334199165654805720066928609989486021536) (26806859922014147015739097355239572110692610477748894401985375351088665855) := rfl
  have hInt19 : (1636974527899157491686849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (26806859922014147015739097355239572110692610477748894401985375351088665855 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (43882146865297954125876931476252848679738760321521127212533073708810293613537057568239068858840895 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (32375318068511144484289 : Int) * (5438294975578989925872692854910367334199165654805720066928609989486021536 : Int) * (43882146865297954125876931476252848679738760321521127212533073708810293613537057568239068858840895 : Int) = (176066529584755845788999956308237842003006096946915464154023747036829605985153358638193067647904 : Int) * 1636974527899157491686849 * 26806859922014147015739097355239572110692610477748894401985375351088665855 := rfl
  have hBridge23 : ((q11EdgeS003G016082P08LogY ^ 2) * q11EdgeS003G016082P08LogH2) = N3.frac (176066529584755845788999956308237842003006096946915464154023747036829605985153358638193067647904) (43882146865297954125876931476252848679738760321521127212533073708810293613537057568239068858840895) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (43882146865297954125876931476252848679738760321521127212533073708810293613537057568239068858840895 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (43882146865297954125876931476252848679738760321521127212533073708810293613537057568239068858840895 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 43882146865297954125876931476252848679738760321521127212533073708810293613537057568239068858840895 + (176066529584755845788999956308237842003006096946915464154023747036829605985153358638193067647904 : Int) * 3) * (43882146865297954125876931476252848679738760321521127212533073708810293613537057568239068858840895 : Int) = (14803448818017407221081310448392520735249259537453957868331714983306927477164172548051216020594869 : Int) * 3 * 43882146865297954125876931476252848679738760321521127212533073708810293613537057568239068858840895 := rfl
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS003G016082P08LogY ^ 2) * q11EdgeS003G016082P08LogH2)) = N3.frac (14803448818017407221081310448392520735249259537453957868331714983306927477164172548051216020594869) (43882146865297954125876931476252848679738760321521127212533073708810293613537057568239068858840895) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (43882146865297954125876931476252848679738760321521127212533073708810293613537057568239068858840895 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (43882146865297954125876931476252848679738760321521127212533073708810293613537057568239068858840895 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (14803448818017407221081310448392520735249259537453957868331714983306927477164172548051216020594869 : Int) * 43882146865297954125876931476252848679738760321521127212533073708810293613537057568239068858840895 = (14803448818017407221081310448392520735249259537453957868331714983306927477164172548051216020594869 : Int) * 43882146865297954125876931476252848679738760321521127212533073708810293613537057568239068858840895 := rfl
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS003G016082P08LogY ^ 2) * q11EdgeS003G016082P08LogH2)) = q11EdgeS003G016082P08LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G016082P08LogY ^ 2) 1 4 q11EdgeS003G016082P08LogH2 q11EdgeS003G016082P08LogH1 q11EdgeS003G016082P08LogH2_exact hBridge32
theorem q11EdgeS003G016082P08LogH0_exact : hsum (q11EdgeS003G016082P08LogY ^ 2) 0 6 = q11EdgeS003G016082P08LogH0 := by
  have hBridge1 : q11EdgeS003G016082P08LogY = N3.frac (179931426017) (1279443053793) := rfl
  have hInt2 : (1279443053793 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1279443053793 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1636974527899157491686849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (179931426017 : Int) * (179931426017 : Int) * (1636974527899157491686849 : Int) = (32375318068511144484289 : Int) * 1279443053793 * 1279443053793 := rfl
  have hBridge6 : (q11EdgeS003G016082P08LogY * q11EdgeS003G016082P08LogY) = N3.frac (32375318068511144484289) (1636974527899157491686849) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G016082P08LogY ^ 2) = (q11EdgeS003G016082P08LogY * q11EdgeS003G016082P08LogY) := pow_two q11EdgeS003G016082P08LogY
  have hBridge8 : (q11EdgeS003G016082P08LogY ^ 2) = N3.frac (32375318068511144484289) (1636974527899157491686849) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G016082P08LogH0 = N3.frac (72313223012016851183665291989972457143442873568044592434985186197416566571844927200670173981888417930189312914138459402996) (71833956648022612274510320455090053074288813668897774268222334642325393136084002954083865644866220757860713523020454889855) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G016082P08LogH1 = N3.frac (14803448818017407221081310448392520735249259537453957868331714983306927477164172548051216020594869) (43882146865297954125876931476252848679738760321521127212533073708810293613537057568239068858840895) := rfl
  have hInt19 : (1636974527899157491686849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (43882146865297954125876931476252848679738760321521127212533073708810293613537057568239068858840895 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (71833956648022612274510320455090053074288813668897774268222334642325393136084002954083865644866220757860713523020454889855 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (32375318068511144484289 : Int) * (14803448818017407221081310448392520735249259537453957868331714983306927477164172548051216020594869 : Int) * (71833956648022612274510320455090053074288813668897774268222334642325393136084002954083865644866220757860713523020454889855 : Int) = (479266363994238909154971534882404069154059899146818166762851555091173435760924246586308337022197172328599391118004513141 : Int) * 1636974527899157491686849 * 43882146865297954125876931476252848679738760321521127212533073708810293613537057568239068858840895 := rfl
  have hBridge23 : ((q11EdgeS003G016082P08LogY ^ 2) * q11EdgeS003G016082P08LogH1) = N3.frac (479266363994238909154971534882404069154059899146818166762851555091173435760924246586308337022197172328599391118004513141) (71833956648022612274510320455090053074288813668897774268222334642325393136084002954083865644866220757860713523020454889855) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (71833956648022612274510320455090053074288813668897774268222334642325393136084002954083865644866220757860713523020454889855 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (71833956648022612274510320455090053074288813668897774268222334642325393136084002954083865644866220757860713523020454889855 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 71833956648022612274510320455090053074288813668897774268222334642325393136084002954083865644866220757860713523020454889855 + (479266363994238909154971534882404069154059899146818166762851555091173435760924246586308337022197172328599391118004513141 : Int) * 1) * (71833956648022612274510320455090053074288813668897774268222334642325393136084002954083865644866220757860713523020454889855 : Int) = (72313223012016851183665291989972457143442873568044592434985186197416566571844927200670173981888417930189312914138459402996 : Int) * 1 * 71833956648022612274510320455090053074288813668897774268222334642325393136084002954083865644866220757860713523020454889855 := rfl
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS003G016082P08LogY ^ 2) * q11EdgeS003G016082P08LogH1)) = N3.frac (72313223012016851183665291989972457143442873568044592434985186197416566571844927200670173981888417930189312914138459402996) (71833956648022612274510320455090053074288813668897774268222334642325393136084002954083865644866220757860713523020454889855) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (71833956648022612274510320455090053074288813668897774268222334642325393136084002954083865644866220757860713523020454889855 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (71833956648022612274510320455090053074288813668897774268222334642325393136084002954083865644866220757860713523020454889855 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (72313223012016851183665291989972457143442873568044592434985186197416566571844927200670173981888417930189312914138459402996 : Int) * 71833956648022612274510320455090053074288813668897774268222334642325393136084002954083865644866220757860713523020454889855 = (72313223012016851183665291989972457143442873568044592434985186197416566571844927200670173981888417930189312914138459402996 : Int) * 71833956648022612274510320455090053074288813668897774268222334642325393136084002954083865644866220757860713523020454889855 := rfl
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS003G016082P08LogY ^ 2) * q11EdgeS003G016082P08LogH1)) = q11EdgeS003G016082P08LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G016082P08LogY ^ 2) 0 5 q11EdgeS003G016082P08LogH1 q11EdgeS003G016082P08LogH0 q11EdgeS003G016082P08LogH1_exact hBridge32
theorem q11EdgeS003G016082P08LogP0_exact : (q11EdgeS003G016082P08LogY ^ 2) ^ (0 : Nat) = q11EdgeS003G016082P08LogP0 := by
  have hBridge1 : q11EdgeS003G016082P08LogP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS003G016082P08LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS003G016082P08LogP1_exact : (q11EdgeS003G016082P08LogY ^ 2) ^ (1 : Nat) = q11EdgeS003G016082P08LogP1 := by
  have hBridge1 : q11EdgeS003G016082P08LogP1 = N3.frac (32375318068511144484289) (1636974527899157491686849) := rfl
  have hBridge2 : q11EdgeS003G016082P08LogP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS003G016082P08LogY = N3.frac (179931426017) (1279443053793) := rfl
  have hInt4 : (1279443053793 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1279443053793 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (1636974527899157491686849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (179931426017 : Int) * (179931426017 : Int) * (1636974527899157491686849 : Int) = (32375318068511144484289 : Int) * 1279443053793 * 1279443053793 := rfl
  have hBridge8 : (q11EdgeS003G016082P08LogY * q11EdgeS003G016082P08LogY) = N3.frac (32375318068511144484289) (1636974527899157491686849) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G016082P08LogY ^ 2) = (q11EdgeS003G016082P08LogY * q11EdgeS003G016082P08LogY) := pow_two q11EdgeS003G016082P08LogY
  have hBridge10 : (q11EdgeS003G016082P08LogY ^ 2) = N3.frac (32375318068511144484289) (1636974527899157491686849) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1636974527899157491686849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1636974527899157491686849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) * (32375318068511144484289 : Int) * (1636974527899157491686849 : Int) = (32375318068511144484289 : Int) * 1 * 1636974527899157491686849 := rfl
  have hBridge15 : (q11EdgeS003G016082P08LogP0 * (q11EdgeS003G016082P08LogY ^ 2)) = N3.frac (32375318068511144484289) (1636974527899157491686849) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1636974527899157491686849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1636974527899157491686849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (32375318068511144484289 : Int) * 1636974527899157491686849 = (32375318068511144484289 : Int) * 1636974527899157491686849 := rfl
  have hBridge19 : (q11EdgeS003G016082P08LogP0 * (q11EdgeS003G016082P08LogY ^ 2)) = q11EdgeS003G016082P08LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G016082P08LogY ^ 2) 0 q11EdgeS003G016082P08LogP0 q11EdgeS003G016082P08LogP1 q11EdgeS003G016082P08LogP0_exact hBridge19
theorem q11EdgeS003G016082P08LogP2_exact : (q11EdgeS003G016082P08LogY ^ 2) ^ (2 : Nat) = q11EdgeS003G016082P08LogP2 := by
  have hBridge1 : q11EdgeS003G016082P08LogP2 = N3.frac (1048161220037264183139381676351123067767835521) (2679685604990669549113656342647431928543479548801) := rfl
  have hBridge2 : q11EdgeS003G016082P08LogP1 = N3.frac (32375318068511144484289) (1636974527899157491686849) := rfl
  have hBridge3 : q11EdgeS003G016082P08LogY = N3.frac (179931426017) (1279443053793) := rfl
  have hInt4 : (1279443053793 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1279443053793 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (1636974527899157491686849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (179931426017 : Int) * (179931426017 : Int) * (1636974527899157491686849 : Int) = (32375318068511144484289 : Int) * 1279443053793 * 1279443053793 := rfl
  have hBridge8 : (q11EdgeS003G016082P08LogY * q11EdgeS003G016082P08LogY) = N3.frac (32375318068511144484289) (1636974527899157491686849) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G016082P08LogY ^ 2) = (q11EdgeS003G016082P08LogY * q11EdgeS003G016082P08LogY) := pow_two q11EdgeS003G016082P08LogY
  have hBridge10 : (q11EdgeS003G016082P08LogY ^ 2) = N3.frac (32375318068511144484289) (1636974527899157491686849) := hBridge9.trans hBridge8
  have hInt11 : (1636974527899157491686849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1636974527899157491686849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2679685604990669549113656342647431928543479548801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (32375318068511144484289 : Int) * (32375318068511144484289 : Int) * (2679685604990669549113656342647431928543479548801 : Int) = (1048161220037264183139381676351123067767835521 : Int) * 1636974527899157491686849 * 1636974527899157491686849 := rfl
  have hBridge15 : (q11EdgeS003G016082P08LogP1 * (q11EdgeS003G016082P08LogY ^ 2)) = N3.frac (1048161220037264183139381676351123067767835521) (2679685604990669549113656342647431928543479548801) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (2679685604990669549113656342647431928543479548801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (2679685604990669549113656342647431928543479548801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1048161220037264183139381676351123067767835521 : Int) * 2679685604990669549113656342647431928543479548801 = (1048161220037264183139381676351123067767835521 : Int) * 2679685604990669549113656342647431928543479548801 := rfl
  have hBridge19 : (q11EdgeS003G016082P08LogP1 * (q11EdgeS003G016082P08LogY ^ 2)) = q11EdgeS003G016082P08LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G016082P08LogY ^ 2) 1 q11EdgeS003G016082P08LogP1 q11EdgeS003G016082P08LogP2 q11EdgeS003G016082P08LogP1_exact hBridge19
theorem q11EdgeS003G016082P08LogP3_exact : (q11EdgeS003G016082P08LogY ^ 2) ^ (3 : Nat) = q11EdgeS003G016082P08LogP3 := by
  have hBridge1 : q11EdgeS003G016082P08LogP3 = N3.frac (33934552885785124567949361002971873063960424880043655313763320629569) (4386577078147769511666397749039202709022427169086182720324879602905418049) := rfl
  have hBridge2 : q11EdgeS003G016082P08LogP2 = N3.frac (1048161220037264183139381676351123067767835521) (2679685604990669549113656342647431928543479548801) := rfl
  have hBridge3 : q11EdgeS003G016082P08LogY = N3.frac (179931426017) (1279443053793) := rfl
  have hInt4 : (1279443053793 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1279443053793 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (1636974527899157491686849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (179931426017 : Int) * (179931426017 : Int) * (1636974527899157491686849 : Int) = (32375318068511144484289 : Int) * 1279443053793 * 1279443053793 := rfl
  have hBridge8 : (q11EdgeS003G016082P08LogY * q11EdgeS003G016082P08LogY) = N3.frac (32375318068511144484289) (1636974527899157491686849) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G016082P08LogY ^ 2) = (q11EdgeS003G016082P08LogY * q11EdgeS003G016082P08LogY) := pow_two q11EdgeS003G016082P08LogY
  have hBridge10 : (q11EdgeS003G016082P08LogY ^ 2) = N3.frac (32375318068511144484289) (1636974527899157491686849) := hBridge9.trans hBridge8
  have hInt11 : (2679685604990669549113656342647431928543479548801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1636974527899157491686849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4386577078147769511666397749039202709022427169086182720324879602905418049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1048161220037264183139381676351123067767835521 : Int) * (32375318068511144484289 : Int) * (4386577078147769511666397749039202709022427169086182720324879602905418049 : Int) = (33934552885785124567949361002971873063960424880043655313763320629569 : Int) * 2679685604990669549113656342647431928543479548801 * 1636974527899157491686849 := rfl
  have hBridge15 : (q11EdgeS003G016082P08LogP2 * (q11EdgeS003G016082P08LogY ^ 2)) = N3.frac (33934552885785124567949361002971873063960424880043655313763320629569) (4386577078147769511666397749039202709022427169086182720324879602905418049) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (4386577078147769511666397749039202709022427169086182720324879602905418049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (4386577078147769511666397749039202709022427169086182720324879602905418049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (33934552885785124567949361002971873063960424880043655313763320629569 : Int) * 4386577078147769511666397749039202709022427169086182720324879602905418049 = (33934552885785124567949361002971873063960424880043655313763320629569 : Int) * 4386577078147769511666397749039202709022427169086182720324879602905418049 := rfl
  have hBridge19 : (q11EdgeS003G016082P08LogP2 * (q11EdgeS003G016082P08LogY ^ 2)) = q11EdgeS003G016082P08LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G016082P08LogY ^ 2) 2 q11EdgeS003G016082P08LogP2 q11EdgeS003G016082P08LogP3 q11EdgeS003G016082P08LogP2_exact hBridge19
theorem q11EdgeS003G016082P08LogP4_exact : (q11EdgeS003G016082P08LogY ^ 2) ^ (4 : Nat) = q11EdgeS003G016082P08LogP4 := by
  have hBridge1 : q11EdgeS003G016082P08LogP4 = N3.frac (1098641943190006143324744075204721983771571609109484508195661082337322407759697201309341441) (7180714941594210675143497877932284329411797143521638998414502970532593500396973056620938540537601) := rfl
  have hBridge2 : q11EdgeS003G016082P08LogP3 = N3.frac (33934552885785124567949361002971873063960424880043655313763320629569) (4386577078147769511666397749039202709022427169086182720324879602905418049) := rfl
  have hBridge3 : q11EdgeS003G016082P08LogY = N3.frac (179931426017) (1279443053793) := rfl
  have hInt4 : (1279443053793 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1279443053793 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (1636974527899157491686849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (179931426017 : Int) * (179931426017 : Int) * (1636974527899157491686849 : Int) = (32375318068511144484289 : Int) * 1279443053793 * 1279443053793 := rfl
  have hBridge8 : (q11EdgeS003G016082P08LogY * q11EdgeS003G016082P08LogY) = N3.frac (32375318068511144484289) (1636974527899157491686849) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G016082P08LogY ^ 2) = (q11EdgeS003G016082P08LogY * q11EdgeS003G016082P08LogY) := pow_two q11EdgeS003G016082P08LogY
  have hBridge10 : (q11EdgeS003G016082P08LogY ^ 2) = N3.frac (32375318068511144484289) (1636974527899157491686849) := hBridge9.trans hBridge8
  have hInt11 : (4386577078147769511666397749039202709022427169086182720324879602905418049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1636974527899157491686849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (7180714941594210675143497877932284329411797143521638998414502970532593500396973056620938540537601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (33934552885785124567949361002971873063960424880043655313763320629569 : Int) * (32375318068511144484289 : Int) * (7180714941594210675143497877932284329411797143521638998414502970532593500396973056620938540537601 : Int) = (1098641943190006143324744075204721983771571609109484508195661082337322407759697201309341441 : Int) * 4386577078147769511666397749039202709022427169086182720324879602905418049 * 1636974527899157491686849 := rfl
  have hBridge15 : (q11EdgeS003G016082P08LogP3 * (q11EdgeS003G016082P08LogY ^ 2)) = N3.frac (1098641943190006143324744075204721983771571609109484508195661082337322407759697201309341441) (7180714941594210675143497877932284329411797143521638998414502970532593500396973056620938540537601) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (7180714941594210675143497877932284329411797143521638998414502970532593500396973056620938540537601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (7180714941594210675143497877932284329411797143521638998414502970532593500396973056620938540537601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1098641943190006143324744075204721983771571609109484508195661082337322407759697201309341441 : Int) * 7180714941594210675143497877932284329411797143521638998414502970532593500396973056620938540537601 = (1098641943190006143324744075204721983771571609109484508195661082337322407759697201309341441 : Int) * 7180714941594210675143497877932284329411797143521638998414502970532593500396973056620938540537601 := rfl
  have hBridge19 : (q11EdgeS003G016082P08LogP3 * (q11EdgeS003G016082P08LogY ^ 2)) = q11EdgeS003G016082P08LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G016082P08LogY ^ 2) 3 q11EdgeS003G016082P08LogP3 q11EdgeS003G016082P08LogP4 q11EdgeS003G016082P08LogP3_exact hBridge19
theorem q11EdgeS003G016082P08LogP5_exact : (q11EdgeS003G016082P08LogY ^ 2) ^ (5 : Nat) = q11EdgeS003G016082P08LogP5 := by
  have hBridge1 : q11EdgeS003G016082P08LogP5 = N3.frac (35568882354183600218482704975119854570289990951650668185670381671680255796522526432610809409790515934418161120449) (11754647451494609281283506983560190503065442236728726698436382032380518876813745937940996196432654305831753121948801709249) := rfl
  have hBridge2 : q11EdgeS003G016082P08LogP4 = N3.frac (1098641943190006143324744075204721983771571609109484508195661082337322407759697201309341441) (7180714941594210675143497877932284329411797143521638998414502970532593500396973056620938540537601) := rfl
  have hBridge3 : q11EdgeS003G016082P08LogY = N3.frac (179931426017) (1279443053793) := rfl
  have hInt4 : (1279443053793 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1279443053793 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (1636974527899157491686849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (179931426017 : Int) * (179931426017 : Int) * (1636974527899157491686849 : Int) = (32375318068511144484289 : Int) * 1279443053793 * 1279443053793 := rfl
  have hBridge8 : (q11EdgeS003G016082P08LogY * q11EdgeS003G016082P08LogY) = N3.frac (32375318068511144484289) (1636974527899157491686849) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G016082P08LogY ^ 2) = (q11EdgeS003G016082P08LogY * q11EdgeS003G016082P08LogY) := pow_two q11EdgeS003G016082P08LogY
  have hBridge10 : (q11EdgeS003G016082P08LogY ^ 2) = N3.frac (32375318068511144484289) (1636974527899157491686849) := hBridge9.trans hBridge8
  have hInt11 : (7180714941594210675143497877932284329411797143521638998414502970532593500396973056620938540537601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1636974527899157491686849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (11754647451494609281283506983560190503065442236728726698436382032380518876813745937940996196432654305831753121948801709249 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1098641943190006143324744075204721983771571609109484508195661082337322407759697201309341441 : Int) * (32375318068511144484289 : Int) * (11754647451494609281283506983560190503065442236728726698436382032380518876813745937940996196432654305831753121948801709249 : Int) = (35568882354183600218482704975119854570289990951650668185670381671680255796522526432610809409790515934418161120449 : Int) * 7180714941594210675143497877932284329411797143521638998414502970532593500396973056620938540537601 * 1636974527899157491686849 := rfl
  have hBridge15 : (q11EdgeS003G016082P08LogP4 * (q11EdgeS003G016082P08LogY ^ 2)) = N3.frac (35568882354183600218482704975119854570289990951650668185670381671680255796522526432610809409790515934418161120449) (11754647451494609281283506983560190503065442236728726698436382032380518876813745937940996196432654305831753121948801709249) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (11754647451494609281283506983560190503065442236728726698436382032380518876813745937940996196432654305831753121948801709249 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (11754647451494609281283506983560190503065442236728726698436382032380518876813745937940996196432654305831753121948801709249 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (35568882354183600218482704975119854570289990951650668185670381671680255796522526432610809409790515934418161120449 : Int) * 11754647451494609281283506983560190503065442236728726698436382032380518876813745937940996196432654305831753121948801709249 = (35568882354183600218482704975119854570289990951650668185670381671680255796522526432610809409790515934418161120449 : Int) * 11754647451494609281283506983560190503065442236728726698436382032380518876813745937940996196432654305831753121948801709249 := rfl
  have hBridge19 : (q11EdgeS003G016082P08LogP4 * (q11EdgeS003G016082P08LogY ^ 2)) = q11EdgeS003G016082P08LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G016082P08LogY ^ 2) 4 q11EdgeS003G016082P08LogP4 q11EdgeS003G016082P08LogP5 q11EdgeS003G016082P08LogP4_exact hBridge19
theorem q11EdgeS003G016082P08LogP6_exact : (q11EdgeS003G016082P08LogY ^ 2) ^ (6 : Nat) = q11EdgeS003G016082P08LogP6 := by
  have hBridge1 : q11EdgeS003G016082P08LogP6 = N3.frac (1151553879558147525570397154501809008095615292696827949261967043550652575947330283647929431989863529714224436525029041883719614517125761) (19242058462531422789427983726110451914044698983884513551707593997693058667833831696971646484455255799397211301008510978783808675625254839454966401) := rfl
  have hBridge2 : q11EdgeS003G016082P08LogP5 = N3.frac (35568882354183600218482704975119854570289990951650668185670381671680255796522526432610809409790515934418161120449) (11754647451494609281283506983560190503065442236728726698436382032380518876813745937940996196432654305831753121948801709249) := rfl
  have hBridge3 : q11EdgeS003G016082P08LogY = N3.frac (179931426017) (1279443053793) := rfl
  have hInt4 : (1279443053793 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1279443053793 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (1636974527899157491686849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (179931426017 : Int) * (179931426017 : Int) * (1636974527899157491686849 : Int) = (32375318068511144484289 : Int) * 1279443053793 * 1279443053793 := rfl
  have hBridge8 : (q11EdgeS003G016082P08LogY * q11EdgeS003G016082P08LogY) = N3.frac (32375318068511144484289) (1636974527899157491686849) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G016082P08LogY ^ 2) = (q11EdgeS003G016082P08LogY * q11EdgeS003G016082P08LogY) := pow_two q11EdgeS003G016082P08LogY
  have hBridge10 : (q11EdgeS003G016082P08LogY ^ 2) = N3.frac (32375318068511144484289) (1636974527899157491686849) := hBridge9.trans hBridge8
  have hInt11 : (11754647451494609281283506983560190503065442236728726698436382032380518876813745937940996196432654305831753121948801709249 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1636974527899157491686849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (19242058462531422789427983726110451914044698983884513551707593997693058667833831696971646484455255799397211301008510978783808675625254839454966401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (35568882354183600218482704975119854570289990951650668185670381671680255796522526432610809409790515934418161120449 : Int) * (32375318068511144484289 : Int) * (19242058462531422789427983726110451914044698983884513551707593997693058667833831696971646484455255799397211301008510978783808675625254839454966401 : Int) = (1151553879558147525570397154501809008095615292696827949261967043550652575947330283647929431989863529714224436525029041883719614517125761 : Int) * 11754647451494609281283506983560190503065442236728726698436382032380518876813745937940996196432654305831753121948801709249 * 1636974527899157491686849 := rfl
  have hBridge15 : (q11EdgeS003G016082P08LogP5 * (q11EdgeS003G016082P08LogY ^ 2)) = N3.frac (1151553879558147525570397154501809008095615292696827949261967043550652575947330283647929431989863529714224436525029041883719614517125761) (19242058462531422789427983726110451914044698983884513551707593997693058667833831696971646484455255799397211301008510978783808675625254839454966401) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (19242058462531422789427983726110451914044698983884513551707593997693058667833831696971646484455255799397211301008510978783808675625254839454966401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (19242058462531422789427983726110451914044698983884513551707593997693058667833831696971646484455255799397211301008510978783808675625254839454966401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1151553879558147525570397154501809008095615292696827949261967043550652575947330283647929431989863529714224436525029041883719614517125761 : Int) * 19242058462531422789427983726110451914044698983884513551707593997693058667833831696971646484455255799397211301008510978783808675625254839454966401 = (1151553879558147525570397154501809008095615292696827949261967043550652575947330283647929431989863529714224436525029041883719614517125761 : Int) * 19242058462531422789427983726110451914044698983884513551707593997693058667833831696971646484455255799397211301008510978783808675625254839454966401 := rfl
  have hBridge19 : (q11EdgeS003G016082P08LogP5 * (q11EdgeS003G016082P08LogY ^ 2)) = q11EdgeS003G016082P08LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G016082P08LogY ^ 2) 5 q11EdgeS003G016082P08LogP5 q11EdgeS003G016082P08LogP6 q11EdgeS003G016082P08LogP5_exact hBridge19
def q11EdgeS003G016082P08LogPositive : QI := ⟨((77829425061 : Rat) / 274877906944), ((311317700283 : Rat) / 1099511627776)⟩
theorem q11EdgeS003G016082P08LogPositive_exact : logPos q11EdgeS003G016082P08LogArgument q11EdgeS003G016082P08LogK = q11EdgeS003G016082P08LogPositive := by
  refine q11LogPos082_exact q11EdgeS003G016082P08LogArgument q11EdgeS003G016082P08LogK q11EdgeS003G016082P08LogDown q11EdgeS003G016082P08LogUp q11EdgeS003G016082P08LogY q11EdgeS003G016082P08LogH0 q11EdgeS003G016082P08LogP6 q11EdgeS003G016082P08LogPositive
    q11EdgeS003G016082P08LogDown_exact q11EdgeS003G016082P08LogUp_exact q11EdgeS003G016082P08LogY_exact q11EdgeS003G016082P08LogH0_exact q11EdgeS003G016082P08LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G016082P08LogDown = N3.frac (729687239905) (549755813888) := rfl
  have hBridge5 : q11EdgeS003G016082P08LogUp = N3.frac (1459374479811) (1099511627776) := rfl
  have hBridge6 : q11EdgeS003G016082P08LogY = N3.frac (179931426017) (1279443053793) := rfl
  have hBridge7 : q11EdgeS003G016082P08LogH0 = N3.frac (72313223012016851183665291989972457143442873568044592434985186197416566571844927200670173981888417930189312914138459402996) (71833956648022612274510320455090053074288813668897774268222334642325393136084002954083865644866220757860713523020454889855) := rfl
  have hBridge8 : q11EdgeS003G016082P08LogP6 = N3.frac (1151553879558147525570397154501809008095615292696827949261967043550652575947330283647929431989863529714224436525029041883719614517125761) (19242058462531422789427983726110451914044698983884513551707593997693058667833831696971646484455255799397211301008510978783808675625254839454966401) := rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : 0 < (549755813888 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 549755813887 rfl
  have hInt11 : (0 : Int) * 549755813888 < (729687239905 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 729687239904 rfl
  have hBridge12 : (0 : Rat) < q11EdgeS003G016082P08LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt14 : 0 < (1279443053793 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1279443053792 rfl
  have hInt15 : (0 : Int) * 1279443053793 ≤ (179931426017 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 179931426017 rfl
  have hBridge16 : (0 : Rat) ≤ q11EdgeS003G016082P08LogY := by simpa only [hBridge1, hBridge6] using N3.le hInt13 hInt14 hInt15
  have hInt17 : (1279443053793 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (71833956648022612274510320455090053074288813668897774268222334642325393136084002954083865644866220757860713523020454889855 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (91907456859780025083416690016755451016186527652193728694075159712264775384820597960948694221297956719388198119635222409480080654970015 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (179931426017 : Int) * (72313223012016851183665291989972457143442873568044592434985186197416566571844927200670173981888417930189312914138459402996 : Int) * (91907456859780025083416690016755451016186527652193728694075159712264775384820597960948694221297956719388198119635222409480080654970015 : Int) = (13011421336437531960710970364584431878373094562074500399072454912771428504652070833804136322640674168755034627414366881364532762146932 : Int) * 1279443053793 * 71833956648022612274510320455090053074288813668897774268222334642325393136084002954083865644866220757860713523020454889855 := rfl
  have hBridge21 : (q11EdgeS003G016082P08LogY * q11EdgeS003G016082P08LogH0) = N3.frac (13011421336437531960710970364584431878373094562074500399072454912771428504652070833804136322640674168755034627414366881364532762146932) (91907456859780025083416690016755451016186527652193728694075159712264775384820597960948694221297956719388198119635222409480080654970015) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (91907456859780025083416690016755451016186527652193728694075159712264775384820597960948694221297956719388198119635222409480080654970015 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (91907456859780025083416690016755451016186527652193728694075159712264775384820597960948694221297956719388198119635222409480080654970015 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (2 : Int) * (13011421336437531960710970364584431878373094562074500399072454912771428504652070833804136322640674168755034627414366881364532762146932 : Int) * (91907456859780025083416690016755451016186527652193728694075159712264775384820597960948694221297956719388198119635222409480080654970015 : Int) = (26022842672875063921421940729168863756746189124149000798144909825542857009304141667608272645281348337510069254828733762729065524293864 : Int) * 1 * 91907456859780025083416690016755451016186527652193728694075159712264775384820597960948694221297956719388198119635222409480080654970015 := rfl
  have hBridge26 : ((2 : Rat) * (q11EdgeS003G016082P08LogY * q11EdgeS003G016082P08LogH0)) = N3.frac (26022842672875063921421940729168863756746189124149000798144909825542857009304141667608272645281348337510069254828733762729065524293864) (91907456859780025083416690016755451016186527652193728694075159712264775384820597960948694221297956719388198119635222409480080654970015) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge21).trans (N3.mul hInt22 hInt23 hInt24 hInt25)
  have hInt27 : (1279443053793 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (19242058462531422789427983726110451914044698983884513551707593997693058667833831696971646484455255799397211301008510978783808675625254839454966401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (24619118040564642042926933894185463506920631614244646112237056674197003979052026046653802768206665184049741435570419827378923605085423015466114155795650608993 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (179931426017 : Int) * (1151553879558147525570397154501809008095615292696827949261967043550652575947330283647929431989863529714224436525029041883719614517125761 : Int) * (24619118040564642042926933894185463506920631614244646112237056674197003979052026046653802768206665184049741435570419827378923605085423015466114155795650608993 : Int) = (207200731684306150146741531330549566032820357099973098563207452848526460961137532620861039467320962790701455353136775618476890136259973044856323937 : Int) * 1279443053793 * 19242058462531422789427983726110451914044698983884513551707593997693058667833831696971646484455255799397211301008510978783808675625254839454966401 := rfl
  have hBridge31 : (q11EdgeS003G016082P08LogY * q11EdgeS003G016082P08LogP6) = N3.frac (207200731684306150146741531330549566032820357099973098563207452848526460961137532620861039467320962790701455353136775618476890136259973044856323937) (24619118040564642042926933894185463506920631614244646112237056674197003979052026046653802768206665184049741435570419827378923605085423015466114155795650608993) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge8).trans (N3.mul hInt27 hInt28 hInt29 hInt30)
  have hInt32 : (1279443053793 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (1279443053793 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1636974527899157491686849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (179931426017 : Int) * (179931426017 : Int) * (1636974527899157491686849 : Int) = (32375318068511144484289 : Int) * 1279443053793 * 1279443053793 := rfl
  have hBridge36 : (q11EdgeS003G016082P08LogY * q11EdgeS003G016082P08LogY) = N3.frac (32375318068511144484289) (1636974527899157491686849) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt32 hInt33 hInt34 hInt35)
  have hBridge37 : (q11EdgeS003G016082P08LogY ^ 2) = (q11EdgeS003G016082P08LogY * q11EdgeS003G016082P08LogY) := pow_two q11EdgeS003G016082P08LogY
  have hBridge38 : (q11EdgeS003G016082P08LogY ^ 2) = N3.frac (32375318068511144484289) (1636974527899157491686849) := hBridge37.trans hBridge36
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (1636974527899157491686849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1636974527899157491686849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((1 : Int) * 1636974527899157491686849 - (32375318068511144484289 : Int) * 1) * (1636974527899157491686849 : Int) = (1604599209830646347202560 : Int) * 1 * 1636974527899157491686849 := rfl
  have hBridge43 : ((1 : Rat) - (q11EdgeS003G016082P08LogY ^ 2)) = N3.frac (1604599209830646347202560) (1636974527899157491686849) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge38).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (24619118040564642042926933894185463506920631614244646112237056674197003979052026046653802768206665184049741435570419827378923605085423015466114155795650608993 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (1636974527899157491686849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (24132212616231367442853336546367005682225742843328018338185345294601405425704868344524463734014556858873039320749598396831202956085710767976139535014606929920 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (1604599209830646347202560 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt48 : (207200731684306150146741531330549566032820357099973098563207452848526460961137532620861039467320962790701455353136775618476890136259973044856323937 : Int) * 1636974527899157491686849 * (24132212616231367442853336546367005682225742843328018338185345294601405425704868344524463734014556858873039320749598396831202956085710767976139535014606929920 : Int) = (207200731684306150146741531330549566032820357099973098563207452848526460961137532620861039467320962790701455353136775618476890136259973044856323937 : Int) * 24619118040564642042926933894185463506920631614244646112237056674197003979052026046653802768206665184049741435570419827378923605085423015466114155795650608993 * (1604599209830646347202560 : Int) := rfl
  have hBridge49 : ((q11EdgeS003G016082P08LogY * q11EdgeS003G016082P08LogP6) / ((1 : Rat) - (q11EdgeS003G016082P08LogY ^ 2))) = N3.frac (207200731684306150146741531330549566032820357099973098563207452848526460961137532620861039467320962790701455353136775618476890136259973044856323937) (24132212616231367442853336546367005682225742843328018338185345294601405425704868344524463734014556858873039320749598396831202956085710767976139535014606929920) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge31 hBridge43).trans (N3.div hInt44 hInt47 hInt45 hInt46 hInt48)
  have hInt50 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (24132212616231367442853336546367005682225742843328018338185345294601405425704868344524463734014556858873039320749598396831202956085710767976139535014606929920 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt52 : (12066106308115683721426668273183502841112871421664009169092672647300702712852434172262231867007278429436519660374799198415601478042855383988069767507303464960 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt53 : (2 : Int) * (207200731684306150146741531330549566032820357099973098563207452848526460961137532620861039467320962790701455353136775618476890136259973044856323937 : Int) * (12066106308115683721426668273183502841112871421664009169092672647300702712852434172262231867007278429436519660374799198415601478042855383988069767507303464960 : Int) = (207200731684306150146741531330549566032820357099973098563207452848526460961137532620861039467320962790701455353136775618476890136259973044856323937 : Int) * 1 * 24132212616231367442853336546367005682225742843328018338185345294601405425704868344524463734014556858873039320749598396831202956085710767976139535014606929920 := rfl
  have hBridge54 : ((2 : Rat) * ((q11EdgeS003G016082P08LogY * q11EdgeS003G016082P08LogP6) / ((1 : Rat) - (q11EdgeS003G016082P08LogY ^ 2)))) = N3.frac (207200731684306150146741531330549566032820357099973098563207452848526460961137532620861039467320962790701455353136775618476890136259973044856323937) (12066106308115683721426668273183502841112871421664009169092672647300702712852434172262231867007278429436519660374799198415601478042855383988069767507303464960) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge49).trans (N3.mul hInt50 hInt51 hInt52 hInt53)
  have hInt55 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge56 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt55
  have hBridge57 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge56, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge58 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge56, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge60 : (q11EdgeS003G016082P08LogK : Rat) = (0 : Rat) := by simp only [q11EdgeS003G016082P08LogK, Int.cast_ofNat, Int.cast_zero]
  have hBridge61 : (q11EdgeS003G016082P08LogK : Rat) = N3.frac (0) (1) := hBridge60.trans hBridge59
  have hInt62 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt63 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt64 : (0 : Int) * 1 ≤ (0 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 0 rfl
  have hBridge65 : (0 : Rat) ≤ (q11EdgeS003G016082P08LogK : Rat) := by simpa only [hBridge1, hBridge61] using N3.le hInt62 hInt63 hInt64
  have hInt66 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt67 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt68 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : ((1459374479811 : Int) * 549755813888 - (729687239905 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 549755813888 := rfl
  have hBridge70 : (q11EdgeS003G016082P08LogUp - q11EdgeS003G016082P08LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt66 hInt67 hInt68 hInt69)
  have hInt71 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt72 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt73 : (1459374479810 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (729687239905 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (1 : Int) * 549755813888 * (1459374479810 : Int) = (1 : Int) * 1099511627776 * (729687239905 : Int) := rfl
  have hBridge76 : ((q11EdgeS003G016082P08LogUp - q11EdgeS003G016082P08LogDown) / q11EdgeS003G016082P08LogDown) = N3.frac (1) (1459374479810) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge70 hBridge4).trans (N3.div hInt71 hInt74 hInt72 hInt73 hInt75)
  have hInt77 : (91907456859780025083416690016755451016186527652193728694075159712264775384820597960948694221297956719388198119635222409480080654970015 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt78 : (12066106308115683721426668273183502841112871421664009169092672647300702712852434172262231867007278429436519660374799198415601478042855383988069767507303464960 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt79 : (132727169389272520935693351005018531252241585638304100860019399120307729841376775894884550537080062723801716264122791182571616258471409223868767442580338114560 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt80 : ((26022842672875063921421940729168863756746189124149000798144909825542857009304141667608272645281348337510069254828733762729065524293864 : Int) * 12066106308115683721426668273183502841112871421664009169092672647300702712852434172262231867007278429436519660374799198415601478042855383988069767507303464960 - (207200731684306150146741531330549566032820357099973098563207452848526460961137532620861039467320962790701455353136775618476890136259973044856323937 : Int) * 91907456859780025083416690016755451016186527652193728694075159712264775384820597960948694221297956719388198119635222409480080654970015) * (132727169389272520935693351005018531252241585638304100860019399120307729841376775894884550537080062723801716264122791182571616258471409223868767442580338114560 : Int) = (37580609509119089232242425533712543719949363113579603883100422351002972528536220114554257092374390930575718791286255873985367962642862426170422355350776219349 : Int) * 91907456859780025083416690016755451016186527652193728694075159712264775384820597960948694221297956719388198119635222409480080654970015 * 12066106308115683721426668273183502841112871421664009169092672647300702712852434172262231867007278429436519660374799198415601478042855383988069767507303464960 := rfl
  have hBridge81 : (((2 : Rat) * (q11EdgeS003G016082P08LogY * q11EdgeS003G016082P08LogH0)) - ((2 : Rat) * ((q11EdgeS003G016082P08LogY * q11EdgeS003G016082P08LogP6) / ((1 : Rat) - (q11EdgeS003G016082P08LogY ^ 2))))) = N3.frac (37580609509119089232242425533712543719949363113579603883100422351002972528536220114554257092374390930575718791286255873985367962642862426170422355350776219349) (132727169389272520935693351005018531252241585638304100860019399120307729841376775894884550537080062723801716264122791182571616258471409223868767442580338114560) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge26 hBridge54).trans (N3.sub hInt77 hInt78 hInt79 hInt80)
  have hInt82 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt83 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt84 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt85 : (0 : Int) * (693147180559945309417 : Int) * (1 : Int) = (0 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge86 : ((q11EdgeS003G016082P08LogK : Rat) * L2.lo) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge61 hBridge57).trans (N3.mul hInt82 hInt83 hInt84 hInt85)
  have hInt87 : (132727169389272520935693351005018531252241585638304100860019399120307729841376775894884550537080062723801716264122791182571616258471409223868767442580338114560 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (132727169389272520935693351005018531252241585638304100860019399120307729841376775894884550537080062723801716264122791182571616258471409223868767442580338114560 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt90 : ((37580609509119089232242425533712543719949363113579603883100422351002972528536220114554257092374390930575718791286255873985367962642862426170422355350776219349 : Int) * 1 + (0 : Int) * 132727169389272520935693351005018531252241585638304100860019399120307729841376775894884550537080062723801716264122791182571616258471409223868767442580338114560) * (132727169389272520935693351005018531252241585638304100860019399120307729841376775894884550537080062723801716264122791182571616258471409223868767442580338114560 : Int) = (37580609509119089232242425533712543719949363113579603883100422351002972528536220114554257092374390930575718791286255873985367962642862426170422355350776219349 : Int) * 132727169389272520935693351005018531252241585638304100860019399120307729841376775894884550537080062723801716264122791182571616258471409223868767442580338114560 * 1 := rfl
  have hBridge91 : ((((2 : Rat) * (q11EdgeS003G016082P08LogY * q11EdgeS003G016082P08LogH0)) - ((2 : Rat) * ((q11EdgeS003G016082P08LogY * q11EdgeS003G016082P08LogP6) / ((1 : Rat) - (q11EdgeS003G016082P08LogY ^ 2))))) + ((q11EdgeS003G016082P08LogK : Rat) * L2.lo)) = N3.frac (37580609509119089232242425533712543719949363113579603883100422351002972528536220114554257092374390930575718791286255873985367962642862426170422355350776219349) (132727169389272520935693351005018531252241585638304100860019399120307729841376775894884550537080062723801716264122791182571616258471409223868767442580338114560) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge81 hBridge86).trans (N3.add hInt87 hInt88 hInt89 hInt90)
  have hInt92 : (91907456859780025083416690016755451016186527652193728694075159712264775384820597960948694221297956719388198119635222409480080654970015 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (12066106308115683721426668273183502841112871421664009169092672647300702712852434172262231867007278429436519660374799198415601478042855383988069767507303464960 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (132727169389272520935693351005018531252241585638304100860019399120307729841376775894884550537080062723801716264122791182571616258471409223868767442580338114560 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt95 : ((26022842672875063921421940729168863756746189124149000798144909825542857009304141667608272645281348337510069254828733762729065524293864 : Int) * 12066106308115683721426668273183502841112871421664009169092672647300702712852434172262231867007278429436519660374799198415601478042855383988069767507303464960 + (207200731684306150146741531330549566032820357099973098563207452848526460961137532620861039467320962790701455353136775618476890136259973044856323937 : Int) * 91907456859780025083416690016755451016186527652193728694075159712264775384820597960948694221297956719388198119635222409480080654970015) * (132727169389272520935693351005018531252241585638304100860019399120307729841376775894884550537080062723801716264122791182571616258471409223868767442580338114560 : Int) = (37580609513677505329297160836940857409221453566301651739299830519393536491203802255699282810033333798856779972681687891754377026249354009168141762337615345963 : Int) * 91907456859780025083416690016755451016186527652193728694075159712264775384820597960948694221297956719388198119635222409480080654970015 * 12066106308115683721426668273183502841112871421664009169092672647300702712852434172262231867007278429436519660374799198415601478042855383988069767507303464960 := rfl
  have hBridge96 : (((2 : Rat) * (q11EdgeS003G016082P08LogY * q11EdgeS003G016082P08LogH0)) + ((2 : Rat) * ((q11EdgeS003G016082P08LogY * q11EdgeS003G016082P08LogP6) / ((1 : Rat) - (q11EdgeS003G016082P08LogY ^ 2))))) = N3.frac (37580609513677505329297160836940857409221453566301651739299830519393536491203802255699282810033333798856779972681687891754377026249354009168141762337615345963) (132727169389272520935693351005018531252241585638304100860019399120307729841376775894884550537080062723801716264122791182571616258471409223868767442580338114560) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge26 hBridge54).trans (N3.add hInt92 hInt93 hInt94 hInt95)
  have hInt97 : (132727169389272520935693351005018531252241585638304100860019399120307729841376775894884550537080062723801716264122791182571616258471409223868767442580338114560 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (1459374479810 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (132727169389272520935693351005018531252241585638304100860019399120307729841376775894884550537080062723801716264122791182571616258471409223868767442580338114560 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt100 : ((37580609513677505329297160836940857409221453566301651739299830519393536491203802255699282810033333798856779972681687891754377026249354009168141762337615345963 : Int) * 1459374479810 + (1 : Int) * 132727169389272520935693351005018531252241585638304100860019399120307729841376775894884550537080062723801716264122791182571616258471409223868767442580338114560) * (132727169389272520935693351005018531252241585638304100860019399120307729841376775894884550537080062723801716264122791182571616258471409223868767442580338114560 : Int) = (37580609513768453315044145146429139244743061481496487193408444805385885839027709732776666811252532527594812873725721474870404361450266121833456226813024368939 : Int) * 132727169389272520935693351005018531252241585638304100860019399120307729841376775894884550537080062723801716264122791182571616258471409223868767442580338114560 * 1459374479810 := rfl
  have hBridge101 : ((((2 : Rat) * (q11EdgeS003G016082P08LogY * q11EdgeS003G016082P08LogH0)) + ((2 : Rat) * ((q11EdgeS003G016082P08LogY * q11EdgeS003G016082P08LogP6) / ((1 : Rat) - (q11EdgeS003G016082P08LogY ^ 2))))) + ((q11EdgeS003G016082P08LogUp - q11EdgeS003G016082P08LogDown) / q11EdgeS003G016082P08LogDown)) = N3.frac (37580609513768453315044145146429139244743061481496487193408444805385885839027709732776666811252532527594812873725721474870404361450266121833456226813024368939) (132727169389272520935693351005018531252241585638304100860019399120307729841376775894884550537080062723801716264122791182571616258471409223868767442580338114560) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge96 hBridge76).trans (N3.add hInt97 hInt98 hInt99 hInt100)
  have hInt102 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt105 : (0 : Int) * (693147180559945309418 : Int) * (1 : Int) = (0 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge106 : ((q11EdgeS003G016082P08LogK : Rat) * L2.hi) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge61 hBridge58).trans (N3.mul hInt102 hInt103 hInt104 hInt105)
  have hInt107 : (132727169389272520935693351005018531252241585638304100860019399120307729841376775894884550537080062723801716264122791182571616258471409223868767442580338114560 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (132727169389272520935693351005018531252241585638304100860019399120307729841376775894884550537080062723801716264122791182571616258471409223868767442580338114560 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt110 : ((37580609513768453315044145146429139244743061481496487193408444805385885839027709732776666811252532527594812873725721474870404361450266121833456226813024368939 : Int) * 1 + (0 : Int) * 132727169389272520935693351005018531252241585638304100860019399120307729841376775894884550537080062723801716264122791182571616258471409223868767442580338114560) * (132727169389272520935693351005018531252241585638304100860019399120307729841376775894884550537080062723801716264122791182571616258471409223868767442580338114560 : Int) = (37580609513768453315044145146429139244743061481496487193408444805385885839027709732776666811252532527594812873725721474870404361450266121833456226813024368939 : Int) * 132727169389272520935693351005018531252241585638304100860019399120307729841376775894884550537080062723801716264122791182571616258471409223868767442580338114560 * 1 := rfl
  have hBridge111 : (((((2 : Rat) * (q11EdgeS003G016082P08LogY * q11EdgeS003G016082P08LogH0)) + ((2 : Rat) * ((q11EdgeS003G016082P08LogY * q11EdgeS003G016082P08LogP6) / ((1 : Rat) - (q11EdgeS003G016082P08LogY ^ 2))))) + ((q11EdgeS003G016082P08LogUp - q11EdgeS003G016082P08LogDown) / q11EdgeS003G016082P08LogDown)) + ((q11EdgeS003G016082P08LogK : Rat) * L2.hi)) = N3.frac (37580609513768453315044145146429139244743061481496487193408444805385885839027709732776666811252532527594812873725721474870404361450266121833456226813024368939) (132727169389272520935693351005018531252241585638304100860019399120307729841376775894884550537080062723801716264122791182571616258471409223868767442580338114560) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge101 hBridge106).trans (N3.add hInt107 hInt108 hInt109 hInt110)
  have hInt112 : 0 < (132727169389272520935693351005018531252241585638304100860019399120307729841376775894884550537080062723801716264122791182571616258471409223868767442580338114560 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt113 : (311317700244 : Int) * 132727169389272520935693351005018531252241585638304100860019399120307729841376775894884550537080062723801716264122791182571616258471409223868767442580338114560 ≤ (37580609509119089232242425533712543719949363113579603883100422351002972528536220114554257092374390930575718791286255873985367962642862426170422355350776219349 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 21598895693066352734509257940598610489590359605573897463412019271601202420951047217599194816659109021463763797656753594375422746036073234179681364772005085184 rfl
  have hInt114 : (37580609509119089232242425533712543719949363113579603883100422351002972528536220114554257092374390930575718791286255873985367962642862426170422355350776219349 : Int) * 1099511627776 < ((311317700244 : Int)+1) * 132727169389272520935693351005018531252241585638304100860019399120307729841376775894884550537080062723801716264122791182571616258471409223868767442580338114560 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 111128273696206168201184093064419920762651226032730203396607379848706527420425728677285355720420953702337952466466037588196193512435335989689086077808333029375 rfl
  have hBridge115 : (rdn ((((2 : Rat) * (q11EdgeS003G016082P08LogY * q11EdgeS003G016082P08LogH0)) - ((2 : Rat) * ((q11EdgeS003G016082P08LogY * q11EdgeS003G016082P08LogP6) / ((1 : Rat) - (q11EdgeS003G016082P08LogY ^ 2))))) + ((q11EdgeS003G016082P08LogK : Rat) * L2.lo))) = N3.frac (311317700244) 1099511627776 := root129_rdn_cert (311317700244 : Int) hInt112 hBridge91 hInt113 hInt114
  have hInt116 : 0 < (132727169389272520935693351005018531252241585638304100860019399120307729841376775894884550537080062723801716264122791182571616258471409223868767442580338114560 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt117 : ((311317700283 : Int)-1) * 132727169389272520935693351005018531252241585638304100860019399120307729841376775894884550537080062723801716264122791182571616258471409223868767442580338114560 < (37580609513768453315044145146429139244743061481496487193408444805385885839027709732776666811252532527594812873725721474870404361450266121833456226813024368939 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 89996329705298535208130174584810681999857008139439153552790572319502117175360064816894298331897089452904505573655005750391547462943006329246134834864003743743 rfl
  have hInt118 : (37580609513768453315044145146429139244743061481496487193408444805385885839027709732776666811252532527594812873725721474870404361450266121833456226813024368939 : Int) * 1099511627776 ≤ (311317700283 : Int) * 132727169389272520935693351005018531252241585638304100860019399120307729841376775894884550537080062723801716264122791182571616258471409223868767442580338114560 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 42730839683973985727563176420207849252384577498864947307228826800805612666016711077990252205182973270897210690467785432180068795528402894622632607716334370816 rfl
  have hBridge119 : (rup (((((2 : Rat) * (q11EdgeS003G016082P08LogY * q11EdgeS003G016082P08LogH0)) + ((2 : Rat) * ((q11EdgeS003G016082P08LogY * q11EdgeS003G016082P08LogP6) / ((1 : Rat) - (q11EdgeS003G016082P08LogY ^ 2))))) + ((q11EdgeS003G016082P08LogUp - q11EdgeS003G016082P08LogDown) / q11EdgeS003G016082P08LogDown)) + ((q11EdgeS003G016082P08LogK : Rat) * L2.hi))) = N3.frac (311317700283) 1099511627776 := root129_rup_cert (311317700283 : Int) hInt116 hBridge111 hInt117 hInt118
  have hBridge120 : q11EdgeS003G016082P08LogPositive.lo = N3.frac (77829425061) (274877906944) := rfl
  have hBridge121 : q11EdgeS003G016082P08LogPositive.hi = N3.frac (311317700283) (1099511627776) := rfl
  have hInt122 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt123 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt124 : (311317700244 : Int) * 274877906944 = (77829425061 : Int) * 1099511627776 := rfl
  have hBridge125 : (rdn ((((2 : Rat) * (q11EdgeS003G016082P08LogY * q11EdgeS003G016082P08LogH0)) - ((2 : Rat) * ((q11EdgeS003G016082P08LogY * q11EdgeS003G016082P08LogP6) / ((1 : Rat) - (q11EdgeS003G016082P08LogY ^ 2))))) + ((q11EdgeS003G016082P08LogK : Rat) * L2.lo))) = q11EdgeS003G016082P08LogPositive.lo := by simpa only [hBridge115, hBridge120] using N3.eq hInt122 hInt123 hInt124
  have hInt126 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt127 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt128 : (311317700283 : Int) * 1099511627776 = (311317700283 : Int) * 1099511627776 := rfl
  have hBridge129 : (rup (((((2 : Rat) * (q11EdgeS003G016082P08LogY * q11EdgeS003G016082P08LogH0)) + ((2 : Rat) * ((q11EdgeS003G016082P08LogY * q11EdgeS003G016082P08LogP6) / ((1 : Rat) - (q11EdgeS003G016082P08LogY ^ 2))))) + ((q11EdgeS003G016082P08LogUp - q11EdgeS003G016082P08LogDown) / q11EdgeS003G016082P08LogDown)) + ((q11EdgeS003G016082P08LogK : Rat) * L2.hi))) = q11EdgeS003G016082P08LogPositive.hi := by simpa only [hBridge119, hBridge121] using N3.eq hInt126 hInt127 hInt128
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge65, abs_of_nonneg hBridge16]
  exact ⟨hBridge125, hBridge129⟩
def q11EdgeS003G016082P08LogValue : QI := ⟨((77829425061 : Rat) / 274877906944), ((311317700283 : Rat) / 1099511627776)⟩
theorem q11EdgeS003G016082P08LogValue_exact : logI q11EdgeS003G016082P08LogArgument = q11EdgeS003G016082P08LogValue := by
  refine q11LogI082_exact q11EdgeS003G016082P08LogArgument q11EdgeS003G016082P08LogK q11EdgeS003G016082P08LogPositive q11EdgeS003G016082P08LogValue q11EdgeS003G016082P08LogK_exact q11EdgeS003G016082P08LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G016082P08LogArgument = N3.frac (8355866399839051668717379209309878792321) (6295417929987668396101649332458025000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (6295417929987668396101649332458025000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 6295417929987668396101649332458024999999 rfl
  have hInt7 : (0 : Int) * 6295417929987668396101649332458025000000 < (8355866399839051668717379209309878792321 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 8355866399839051668717379209309878792320 rfl
  have hBridge8 : (0 : Rat) < q11EdgeS003G016082P08LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS003G016082P08LogPositive.lo = N3.frac (77829425061) (274877906944) := rfl
  have hBridge10 : q11EdgeS003G016082P08LogPositive.hi = N3.frac (311317700283) (1099511627776) := rfl
  have hBridge11 : q11EdgeS003G016082P08LogValue.lo = N3.frac (77829425061) (274877906944) := rfl
  have hBridge12 : q11EdgeS003G016082P08LogValue.hi = N3.frac (311317700283) (1099511627776) := rfl
  have hInt13 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (77829425061 : Int) * 274877906944 = (77829425061 : Int) * 274877906944 := rfl
  have hBridge16 : q11EdgeS003G016082P08LogPositive.lo = q11EdgeS003G016082P08LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (311317700283 : Int) * 1099511627776 = (311317700283 : Int) * 1099511627776 := rfl
  have hBridge20 : q11EdgeS003G016082P08LogPositive.hi = q11EdgeS003G016082P08LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS003G016082P08AtanMagnitude : Rat := ((12662481230119818377 : Rat) / 3192092543750000000)
def q11EdgeS003G016082P08AtanReduced : Rat := ((3192092543750000000 : Rat) / 12662481230119818377)
def q11EdgeS003G016082P08AtanRatio : Rat := ((105888944880181623 : Rat) / 53842017464229273508)
def q11EdgeS003G016082P08AtanDown : Rat := ((2162365595 : Rat) / 1099511627776)
def q11EdgeS003G016082P08AtanUp : Rat := ((540591399 : Rat) / 274877906944)
def q11EdgeS003G016082P08AtanIndex : Nat := 1
theorem q11EdgeS003G016082P08AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS003G016082P08AtanArgument = q11EdgeS003G016082P08AtanMagnitude := by
  have hBridge1 : q11EdgeS003G016082P08AtanArgument = N3.frac (12662481230119818377) (3192092543750000000) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (3192092543750000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 3192092543749999999 rfl
  have hInt5 : (0 : Int) * 3192092543750000000 ≤ (12662481230119818377 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 12662481230119818377 rfl
  have hBridge6 : (0 : Rat) ≤ q11EdgeS003G016082P08AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS003G016082P08AtanMagnitude = N3.frac (12662481230119818377) (3192092543750000000) := rfl
  have hInt8 : (3192092543750000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (3192092543750000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (12662481230119818377 : Int) * 3192092543750000000 = (12662481230119818377 : Int) * 3192092543750000000 := rfl
  have hBridge11 : q11EdgeS003G016082P08AtanArgument = q11EdgeS003G016082P08AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS003G016082P08AtanReduced_exact : q11AtanPArg082 q11EdgeS003G016082P08AtanMagnitude = q11EdgeS003G016082P08AtanReduced := by
  have hBridge1 : q11EdgeS003G016082P08AtanMagnitude = N3.frac (12662481230119818377) (3192092543750000000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (3192092543750000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 3192092543749999999 rfl
  have hInt5 : (1 : Int) * 3192092543750000000 < (12662481230119818377 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 9470388686369818376 rfl
  have hBridge6 : (1 : Rat) < q11EdgeS003G016082P08AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (3192092543750000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (12662481230119818377 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (12662481230119818377 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) * 3192092543750000000 * (12662481230119818377 : Int) = (3192092543750000000 : Int) * 1 * (12662481230119818377 : Int) := rfl
  have hBridge12 : ((1 : Rat) / q11EdgeS003G016082P08AtanMagnitude) = N3.frac (3192092543750000000) (12662481230119818377) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS003G016082P08AtanReduced = N3.frac (3192092543750000000) (12662481230119818377) := rfl
  have hInt14 : (12662481230119818377 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (12662481230119818377 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3192092543750000000 : Int) * 12662481230119818377 = (3192092543750000000 : Int) * 12662481230119818377 := rfl
  have hBridge17 : ((1 : Rat) / q11EdgeS003G016082P08AtanMagnitude) = q11EdgeS003G016082P08AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS003G016082P08AtanIndex_exact : atIdx q11EdgeS003G016082P08AtanReduced = q11EdgeS003G016082P08AtanIndex := by
  have hBridge1 : q11EdgeS003G016082P08AtanReduced = N3.frac (3192092543750000000) (12662481230119818377) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt11 : 0 < (12662481230119818377 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 12662481230119818376 rfl
  have hInt12 : (1 : Int) * 12662481230119818377 ≤ (3192092543750000000 : Int) * 8 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 12874259119880181623 rfl
  have hBridge13 : ((1 : Rat) / (8 : Rat)) ≤ q11EdgeS003G016082P08AtanReduced := by simpa only [hBridge9, hBridge1] using N3.le hInt10 hInt11 hInt12
  have hBridge14 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hBridge15 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (3 : Int) * 1 * (8 : Int) = (3 : Int) * 1 * (8 : Int) := rfl
  have hBridge21 : ((3 : Rat) / (8 : Rat)) = N3.frac (3) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge14 hBridge15).trans (N3.div hInt16 hInt19 hInt17 hInt18 hInt20)
  have hInt22 : 0 < (12662481230119818377 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 12662481230119818376 rfl
  have hInt23 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt24 : (3192092543750000000 : Int) * 8 < (3 : Int) * 12662481230119818377 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 12450703340359455130 rfl
  have hBridge25 : q11EdgeS003G016082P08AtanReduced < ((3 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge21] using N3.lt hInt22 hInt23 hInt24
  simp only [atIdx, if_neg (not_lt_of_ge hBridge13), if_pos hBridge25, q11EdgeS003G016082P08AtanIndex]
theorem q11EdgeS003G016082P08AtanRatio_exact : (q11EdgeS003G016082P08AtanReduced - (q11EdgeS003G016082P08AtanIndex : Rat) / 4) / (1 + q11EdgeS003G016082P08AtanReduced * ((q11EdgeS003G016082P08AtanIndex : Rat) / 4)) = q11EdgeS003G016082P08AtanRatio := by
  have hBridge1 : q11EdgeS003G016082P08AtanReduced = N3.frac (3192092543750000000) (12662481230119818377) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (q11EdgeS003G016082P08AtanIndex : Rat) = (1 : Rat) := by simp only [q11EdgeS003G016082P08AtanIndex, Nat.cast_one]
  have hBridge4 : (q11EdgeS003G016082P08AtanIndex : Rat) = N3.frac (1) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) * 1 * (4 : Int) = (1 : Int) * 1 * (4 : Int) := rfl
  have hBridge11 : ((q11EdgeS003G016082P08AtanIndex : Rat) / (4 : Rat)) = N3.frac (1) (4) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (12662481230119818377 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (50649924920479273508 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : ((3192092543750000000 : Int) * 4 - (1 : Int) * 12662481230119818377) * (50649924920479273508 : Int) = (105888944880181623 : Int) * 12662481230119818377 * 4 := rfl
  have hBridge16 : (q11EdgeS003G016082P08AtanReduced - ((q11EdgeS003G016082P08AtanIndex : Rat) / (4 : Rat))) = N3.frac (105888944880181623) (50649924920479273508) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (12662481230119818377 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (12662481230119818377 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (3192092543750000000 : Int) * (1 : Int) * (12662481230119818377 : Int) = (798023135937500000 : Int) * 12662481230119818377 * 4 := rfl
  have hBridge22 : (q11EdgeS003G016082P08AtanReduced * ((q11EdgeS003G016082P08AtanIndex : Rat) / (4 : Rat))) = N3.frac (798023135937500000) (12662481230119818377) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (12662481230119818377 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (12662481230119818377 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : ((1 : Int) * 12662481230119818377 + (798023135937500000 : Int) * 1) * (12662481230119818377 : Int) = (13460504366057318377 : Int) * 1 * 12662481230119818377 := rfl
  have hBridge27 : ((1 : Rat) + (q11EdgeS003G016082P08AtanReduced * ((q11EdgeS003G016082P08AtanIndex : Rat) / (4 : Rat)))) = N3.frac (13460504366057318377) (12662481230119818377) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (50649924920479273508 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (12662481230119818377 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (53842017464229273508 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (13460504366057318377 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (105888944880181623 : Int) * 12662481230119818377 * (53842017464229273508 : Int) = (105888944880181623 : Int) * 50649924920479273508 * (13460504366057318377 : Int) := rfl
  have hBridge33 : ((q11EdgeS003G016082P08AtanReduced - ((q11EdgeS003G016082P08AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS003G016082P08AtanReduced * ((q11EdgeS003G016082P08AtanIndex : Rat) / (4 : Rat))))) = N3.frac (105888944880181623) (53842017464229273508) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS003G016082P08AtanRatio = N3.frac (105888944880181623) (53842017464229273508) := rfl
  have hInt35 : (53842017464229273508 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (53842017464229273508 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (105888944880181623 : Int) * 53842017464229273508 = (105888944880181623 : Int) * 53842017464229273508 := rfl
  have hBridge38 : ((q11EdgeS003G016082P08AtanReduced - ((q11EdgeS003G016082P08AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS003G016082P08AtanReduced * ((q11EdgeS003G016082P08AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS003G016082P08AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS003G016082P08AtanDown_exact : rdn q11EdgeS003G016082P08AtanRatio = q11EdgeS003G016082P08AtanDown := by
  have hBridge1 : q11EdgeS003G016082P08AtanRatio = N3.frac (105888944880181623) (53842017464229273508) := rfl
  have hInt2 : 0 < (53842017464229273508 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : (2162365595 : Int) * 53842017464229273508 ≤ (105888944880181623 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 18653113361707403188 rfl
  have hInt4 : (105888944880181623 : Int) * 1099511627776 < ((2162365595 : Int)+1) * 53842017464229273508 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 35188904102521870319 rfl
  have hBridge5 : (rdn q11EdgeS003G016082P08AtanRatio) = N3.frac (2162365595) 1099511627776 := root129_rdn_cert (2162365595 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS003G016082P08AtanDown = N3.frac (2162365595) (1099511627776) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (2162365595 : Int) * 1099511627776 = (2162365595 : Int) * 1099511627776 := rfl
  have hBridge10 : (rdn q11EdgeS003G016082P08AtanRatio) = q11EdgeS003G016082P08AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS003G016082P08AtanUp_exact : rup q11EdgeS003G016082P08AtanRatio = q11EdgeS003G016082P08AtanUp := by
  have hBridge1 : q11EdgeS003G016082P08AtanRatio = N3.frac (105888944880181623) (53842017464229273508) := rfl
  have hInt2 : 0 < (53842017464229273508 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : ((2162365596 : Int)-1) * 53842017464229273508 < (105888944880181623 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 18653113361707403187 rfl
  have hInt4 : (105888944880181623 : Int) * 1099511627776 ≤ (2162365596 : Int) * 53842017464229273508 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 35188904102521870320 rfl
  have hBridge5 : (rup q11EdgeS003G016082P08AtanRatio) = N3.frac (2162365596) 1099511627776 := root129_rup_cert (2162365596 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS003G016082P08AtanUp = N3.frac (540591399) (274877906944) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (2162365596 : Int) * 274877906944 = (540591399 : Int) * 1099511627776 := rfl
  have hBridge10 : (rup q11EdgeS003G016082P08AtanRatio) = q11EdgeS003G016082P08AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS003G016082P08AtanH0 : Rat := ((1789496858406732704536346311096221178094059746849526365842009546363052834779190995942373513229806197319048517646730090940793 : Rat) / (693 * 2 ^ 400))
def q11EdgeS003G016082P08AtanH1 : Rat := ((493411860261481829115882853456709257040692421409385492148684643960835539870519747225387867015140191 : Rat) / (693 * 2 ^ 320))
def q11EdgeS003G016082P08AtanH2 : Rat := ((1224421633207303362387029381922666314492580685124440102908410825009415374893 : Rat) / (3465 * 2 ^ 240))
def q11EdgeS003G016082P08AtanH3 : Rat := ((144688226837270974836306002048109537361769171397199 : Rat) / (693 * 2 ^ 160))
def q11EdgeS003G016082P08AtanH4 : Rat := ((13298141933336222964431711 : Rat) / (99 * 2 ^ 80))
def q11EdgeS003G016082P08AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS003G016082P08AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS003G016082P08AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS003G016082P08AtanP1 : Rat := ((4675824966439704025 : Rat) / (1 * 2 ^ 80))
def q11EdgeS003G016082P08AtanP2 : Rat := ((21863339116780859271684715929601200625 : Rat) / (1 * 2 ^ 160))
def q11EdgeS003G016082P08AtanP3 : Rat := ((102229146891981729543064460488965530431177068309645015625 : Rat) / (1 * 2 ^ 240))
def q11EdgeS003G016082P08AtanP4 : Rat := ((478005597335360043574041183208172448814982092585774125080285953441500390625 : Rat) / (1 * 2 ^ 320))
def q11EdgeS003G016082P08AtanP5 : Rat := ((2235070506118600551463236719940634005174846221993540256900095356059536328862317667546884765625 : Rat) / (1 * 2 ^ 400))
def q11EdgeS003G016082P08AtanP6 : Rat := ((10450798474262377713212305876111971344550813693135424536506122808602345299821597589973096511883410701406494140625 : Rat) / (1 * 2 ^ 480))
theorem q11EdgeS003G016082P08AtanH6_exact : hsum (-q11EdgeS003G016082P08AtanDown ^ 2) 6 0 = q11EdgeS003G016082P08AtanH6 := by
  have hBridge1 : q11EdgeS003G016082P08AtanDown = N3.frac (2162365595) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (2162365595 : Int) * (2162365595 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (4675824966439704025 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS003G016082P08AtanDown * q11EdgeS003G016082P08AtanDown) = N3.frac (4675824966439704025) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G016082P08AtanDown ^ 2) = (q11EdgeS003G016082P08AtanDown * q11EdgeS003G016082P08AtanDown) := pow_two q11EdgeS003G016082P08AtanDown
  have hBridge8 : (q11EdgeS003G016082P08AtanDown ^ 2) = N3.frac (4675824966439704025) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G016082P08AtanDown ^ 2)) = N3.frac (-4675824966439704025) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (4675824966439704025) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G016082P08AtanH6 = N3.frac (0) (1) := rfl
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge15 : (0 : Rat) = q11EdgeS003G016082P08AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS003G016082P08AtanH5_exact : hsum (-q11EdgeS003G016082P08AtanDown ^ 2) 5 1 = q11EdgeS003G016082P08AtanH5 := by
  have hBridge1 : q11EdgeS003G016082P08AtanDown = N3.frac (2162365595) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (2162365595 : Int) * (2162365595 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (4675824966439704025 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS003G016082P08AtanDown * q11EdgeS003G016082P08AtanDown) = N3.frac (4675824966439704025) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G016082P08AtanDown ^ 2) = (q11EdgeS003G016082P08AtanDown * q11EdgeS003G016082P08AtanDown) := pow_two q11EdgeS003G016082P08AtanDown
  have hBridge8 : (q11EdgeS003G016082P08AtanDown ^ 2) = N3.frac (4675824966439704025) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G016082P08AtanDown ^ 2)) = N3.frac (-4675824966439704025) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (4675824966439704025) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G016082P08AtanH5 = N3.frac (1) (11) := rfl
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G016082P08AtanH6 = N3.frac (0) (1) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (-4675824966439704025 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS003G016082P08AtanDown ^ 2)) * q11EdgeS003G016082P08AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS003G016082P08AtanDown ^ 2)) * q11EdgeS003G016082P08AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS003G016082P08AtanDown ^ 2)) * q11EdgeS003G016082P08AtanH6)) = q11EdgeS003G016082P08AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G016082P08AtanDown ^ 2) 5 0 q11EdgeS003G016082P08AtanH6 q11EdgeS003G016082P08AtanH5 q11EdgeS003G016082P08AtanH6_exact hBridge33
private theorem root158SharedFracBridge_7c24596956c38124 : q11EdgeS003G016082P08AtanH4 = N3.frac (13298141933336222964431711) (((99 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS003G016082P08AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G016082P08AtanH4_exact : hsum (-q11EdgeS003G016082P08AtanDown ^ 2) 4 2 = q11EdgeS003G016082P08AtanH4 := by
  have hBridge1 : q11EdgeS003G016082P08AtanDown = N3.frac (2162365595) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (2162365595 : Int) * (2162365595 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (4675824966439704025 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS003G016082P08AtanDown * q11EdgeS003G016082P08AtanDown) = N3.frac (4675824966439704025) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G016082P08AtanDown ^ 2) = (q11EdgeS003G016082P08AtanDown * q11EdgeS003G016082P08AtanDown) := pow_two q11EdgeS003G016082P08AtanDown
  have hBridge8 : (q11EdgeS003G016082P08AtanDown ^ 2) = N3.frac (4675824966439704025) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G016082P08AtanDown ^ 2)) = N3.frac (-4675824966439704025) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (4675824966439704025) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G016082P08AtanH4 = N3.frac (13298141933336222964431711) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_7c24596956c38124
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G016082P08AtanH5 = N3.frac (1) (11) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-4675824966439704025 : Int) * (1 : Int) * (((11 * 2 ^ 80 : Nat) : Int) : Int) = (-4675824966439704025 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS003G016082P08AtanDown ^ 2)) * q11EdgeS003G016082P08AtanH5) = N3.frac (-4675824966439704025) (((11 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 80 : Nat) : Int) + (-4675824966439704025 : Int) * 9) * (((99 * 2 ^ 80 : Nat) : Int) : Int) = (13298141933336222964431711 : Int) * 9 * ((11 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS003G016082P08AtanDown ^ 2)) * q11EdgeS003G016082P08AtanH5)) = N3.frac (13298141933336222964431711) (((99 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (13298141933336222964431711 : Int) * ((99 * 2 ^ 80 : Nat) : Int) = (13298141933336222964431711 : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS003G016082P08AtanDown ^ 2)) * q11EdgeS003G016082P08AtanH5)) = q11EdgeS003G016082P08AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G016082P08AtanDown ^ 2) 4 1 q11EdgeS003G016082P08AtanH5 q11EdgeS003G016082P08AtanH4 q11EdgeS003G016082P08AtanH5_exact hBridge33
private theorem root158SharedFracBridge_7b5ed9038316232f : q11EdgeS003G016082P08AtanH3 = N3.frac (144688226837270974836306002048109537361769171397199) (((693 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS003G016082P08AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G016082P08AtanH3_exact : hsum (-q11EdgeS003G016082P08AtanDown ^ 2) 3 3 = q11EdgeS003G016082P08AtanH3 := by
  have hBridge1 : q11EdgeS003G016082P08AtanDown = N3.frac (2162365595) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (2162365595 : Int) * (2162365595 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (4675824966439704025 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS003G016082P08AtanDown * q11EdgeS003G016082P08AtanDown) = N3.frac (4675824966439704025) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G016082P08AtanDown ^ 2) = (q11EdgeS003G016082P08AtanDown * q11EdgeS003G016082P08AtanDown) := pow_two q11EdgeS003G016082P08AtanDown
  have hBridge8 : (q11EdgeS003G016082P08AtanDown ^ 2) = N3.frac (4675824966439704025) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G016082P08AtanDown ^ 2)) = N3.frac (-4675824966439704025) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (4675824966439704025) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G016082P08AtanH3 = N3.frac (144688226837270974836306002048109537361769171397199) (((693 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_7b5ed9038316232f
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G016082P08AtanH4 = N3.frac (13298141933336222964431711) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_7c24596956c38124
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((99 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt23 : (-4675824966439704025 : Int) * (13298141933336222964431711 : Int) * (((99 * 2 ^ 160 : Nat) : Int) : Int) = (-62179784059152265542341543211654881164336775 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS003G016082P08AtanDown ^ 2)) * q11EdgeS003G016082P08AtanH4) = N3.frac (-62179784059152265542341543211654881164336775) (((99 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((99 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt27 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt28 : ((1 : Int) * ((99 * 2 ^ 160 : Nat) : Int) + (-62179784059152265542341543211654881164336775 : Int) * 7) * (((693 * 2 ^ 160 : Nat) : Int) : Int) = (144688226837270974836306002048109537361769171397199 : Int) * 7 * ((99 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS003G016082P08AtanDown ^ 2)) * q11EdgeS003G016082P08AtanH4)) = N3.frac (144688226837270974836306002048109537361769171397199) (((693 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt31 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt32 : (144688226837270974836306002048109537361769171397199 : Int) * ((693 * 2 ^ 160 : Nat) : Int) = (144688226837270974836306002048109537361769171397199 : Int) * ((693 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS003G016082P08AtanDown ^ 2)) * q11EdgeS003G016082P08AtanH4)) = q11EdgeS003G016082P08AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G016082P08AtanDown ^ 2) 3 2 q11EdgeS003G016082P08AtanH4 q11EdgeS003G016082P08AtanH3 q11EdgeS003G016082P08AtanH4_exact hBridge33
private theorem root158SharedFracBridge_79506338fba9b4e3 : q11EdgeS003G016082P08AtanH2 = N3.frac (1224421633207303362387029381922666314492580685124440102908410825009415374893) (((3465 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS003G016082P08AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G016082P08AtanH2_exact : hsum (-q11EdgeS003G016082P08AtanDown ^ 2) 2 4 = q11EdgeS003G016082P08AtanH2 := by
  have hBridge1 : q11EdgeS003G016082P08AtanDown = N3.frac (2162365595) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (2162365595 : Int) * (2162365595 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (4675824966439704025 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS003G016082P08AtanDown * q11EdgeS003G016082P08AtanDown) = N3.frac (4675824966439704025) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G016082P08AtanDown ^ 2) = (q11EdgeS003G016082P08AtanDown * q11EdgeS003G016082P08AtanDown) := pow_two q11EdgeS003G016082P08AtanDown
  have hBridge8 : (q11EdgeS003G016082P08AtanDown ^ 2) = N3.frac (4675824966439704025) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G016082P08AtanDown ^ 2)) = N3.frac (-4675824966439704025) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (4675824966439704025) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G016082P08AtanH2 = N3.frac (1224421633207303362387029381922666314492580685124440102908410825009415374893) (((3465 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_79506338fba9b4e3
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G016082P08AtanH3 = N3.frac (144688226837270974836306002048109537361769171397199) (((693 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_7b5ed9038316232f
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt22 : (((693 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt23 : (-4675824966439704025 : Int) * (144688226837270974836306002048109537361769171397199 : Int) * (((693 * 2 ^ 240 : Nat) : Int) : Int) = (-676536823395602839157218435243395173131082072767013972454497274025975 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((693 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS003G016082P08AtanDown ^ 2)) * q11EdgeS003G016082P08AtanH3) = N3.frac (-676536823395602839157218435243395173131082072767013972454497274025975) (((693 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((693 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt27 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((693 * 2 ^ 240 : Nat) : Int) + (-676536823395602839157218435243395173131082072767013972454497274025975 : Int) * 5) * (((3465 * 2 ^ 240 : Nat) : Int) : Int) = (1224421633207303362387029381922666314492580685124440102908410825009415374893 : Int) * 5 * ((693 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS003G016082P08AtanDown ^ 2)) * q11EdgeS003G016082P08AtanH3)) = N3.frac (1224421633207303362387029381922666314492580685124440102908410825009415374893) (((3465 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (1224421633207303362387029381922666314492580685124440102908410825009415374893 : Int) * ((3465 * 2 ^ 240 : Nat) : Int) = (1224421633207303362387029381922666314492580685124440102908410825009415374893 : Int) * ((3465 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS003G016082P08AtanDown ^ 2)) * q11EdgeS003G016082P08AtanH3)) = q11EdgeS003G016082P08AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G016082P08AtanDown ^ 2) 2 3 q11EdgeS003G016082P08AtanH3 q11EdgeS003G016082P08AtanH2 q11EdgeS003G016082P08AtanH3_exact hBridge33
private theorem root158SharedFracBridge_0ac51374338b17d0 : q11EdgeS003G016082P08AtanH1 = N3.frac (493411860261481829115882853456709257040692421409385492148684643960835539870519747225387867015140191) (((693 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS003G016082P08AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G016082P08AtanH1_exact : hsum (-q11EdgeS003G016082P08AtanDown ^ 2) 1 5 = q11EdgeS003G016082P08AtanH1 := by
  have hBridge1 : q11EdgeS003G016082P08AtanDown = N3.frac (2162365595) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (2162365595 : Int) * (2162365595 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (4675824966439704025 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS003G016082P08AtanDown * q11EdgeS003G016082P08AtanDown) = N3.frac (4675824966439704025) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G016082P08AtanDown ^ 2) = (q11EdgeS003G016082P08AtanDown * q11EdgeS003G016082P08AtanDown) := pow_two q11EdgeS003G016082P08AtanDown
  have hBridge8 : (q11EdgeS003G016082P08AtanDown ^ 2) = N3.frac (4675824966439704025) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G016082P08AtanDown ^ 2)) = N3.frac (-4675824966439704025) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (4675824966439704025) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G016082P08AtanH1 = N3.frac (493411860261481829115882853456709257040692421409385492148684643960835539870519747225387867015140191) (((693 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_0ac51374338b17d0
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G016082P08AtanH2 = N3.frac (1224421633207303362387029381922666314492580685124440102908410825009415374893) (((3465 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_79506338fba9b4e3
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((693 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt23 : (-4675824966439704025 : Int) * (1224421633207303362387029381922666314492580685124440102908410825009415374893 : Int) * (((693 * 2 ^ 320 : Nat) : Int) : Int) = (-1145036248399917367160668457281432532323255001297709081967446097216784808219829916375067208865 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((3465 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS003G016082P08AtanDown ^ 2)) * q11EdgeS003G016082P08AtanH2) = N3.frac (-1145036248399917367160668457281432532323255001297709081967446097216784808219829916375067208865) (((693 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((693 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt27 : (((693 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt28 : ((1 : Int) * ((693 * 2 ^ 320 : Nat) : Int) + (-1145036248399917367160668457281432532323255001297709081967446097216784808219829916375067208865 : Int) * 3) * (((693 * 2 ^ 320 : Nat) : Int) : Int) = (493411860261481829115882853456709257040692421409385492148684643960835539870519747225387867015140191 : Int) * 3 * ((693 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS003G016082P08AtanDown ^ 2)) * q11EdgeS003G016082P08AtanH2)) = N3.frac (493411860261481829115882853456709257040692421409385492148684643960835539870519747225387867015140191) (((693 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((693 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt31 : (((693 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt32 : (493411860261481829115882853456709257040692421409385492148684643960835539870519747225387867015140191 : Int) * ((693 * 2 ^ 320 : Nat) : Int) = (493411860261481829115882853456709257040692421409385492148684643960835539870519747225387867015140191 : Int) * ((693 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS003G016082P08AtanDown ^ 2)) * q11EdgeS003G016082P08AtanH2)) = q11EdgeS003G016082P08AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G016082P08AtanDown ^ 2) 1 4 q11EdgeS003G016082P08AtanH2 q11EdgeS003G016082P08AtanH1 q11EdgeS003G016082P08AtanH2_exact hBridge33
private theorem root158SharedFracBridge_1e0490f16e5024da : q11EdgeS003G016082P08AtanH0 = N3.frac (1789496858406732704536346311096221178094059746849526365842009546363052834779190995942373513229806197319048517646730090940793) (((693 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS003G016082P08AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G016082P08AtanH0_exact : hsum (-q11EdgeS003G016082P08AtanDown ^ 2) 0 6 = q11EdgeS003G016082P08AtanH0 := by
  have hBridge1 : q11EdgeS003G016082P08AtanDown = N3.frac (2162365595) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (2162365595 : Int) * (2162365595 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (4675824966439704025 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS003G016082P08AtanDown * q11EdgeS003G016082P08AtanDown) = N3.frac (4675824966439704025) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G016082P08AtanDown ^ 2) = (q11EdgeS003G016082P08AtanDown * q11EdgeS003G016082P08AtanDown) := pow_two q11EdgeS003G016082P08AtanDown
  have hBridge8 : (q11EdgeS003G016082P08AtanDown ^ 2) = N3.frac (4675824966439704025) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G016082P08AtanDown ^ 2)) = N3.frac (-4675824966439704025) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (4675824966439704025) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G016082P08AtanH0 = N3.frac (1789496858406732704536346311096221178094059746849526365842009546363052834779190995942373513229806197319048517646730090940793) (((693 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_1e0490f16e5024da
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G016082P08AtanH1 = N3.frac (493411860261481829115882853456709257040692421409385492148684643960835539870519747225387867015140191) (((693 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_0ac51374338b17d0
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((693 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt22 : (((693 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt23 : (-4675824966439704025 : Int) * (493411860261481829115882853456709257040692421409385492148684643960835539870519747225387867015140191 : Int) * (((693 * 2 ^ 400 : Nat) : Int) : Int) = (-2307107494948095205675101866050816426367581125528549637387719615967278479951935970716593329319866032380530383921968775 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((693 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS003G016082P08AtanDown ^ 2)) * q11EdgeS003G016082P08AtanH1) = N3.frac (-2307107494948095205675101866050816426367581125528549637387719615967278479951935970716593329319866032380530383921968775) (((693 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((693 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt27 : (((693 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt28 : ((1 : Int) * ((693 * 2 ^ 400 : Nat) : Int) + (-2307107494948095205675101866050816426367581125528549637387719615967278479951935970716593329319866032380530383921968775 : Int) * 1) * (((693 * 2 ^ 400 : Nat) : Int) : Int) = (1789496858406732704536346311096221178094059746849526365842009546363052834779190995942373513229806197319048517646730090940793 : Int) * 1 * ((693 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS003G016082P08AtanDown ^ 2)) * q11EdgeS003G016082P08AtanH1)) = N3.frac (1789496858406732704536346311096221178094059746849526365842009546363052834779190995942373513229806197319048517646730090940793) (((693 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((693 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt31 : (((693 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt32 : (1789496858406732704536346311096221178094059746849526365842009546363052834779190995942373513229806197319048517646730090940793 : Int) * ((693 * 2 ^ 400 : Nat) : Int) = (1789496858406732704536346311096221178094059746849526365842009546363052834779190995942373513229806197319048517646730090940793 : Int) * ((693 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS003G016082P08AtanDown ^ 2)) * q11EdgeS003G016082P08AtanH1)) = q11EdgeS003G016082P08AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G016082P08AtanDown ^ 2) 0 5 q11EdgeS003G016082P08AtanH1 q11EdgeS003G016082P08AtanH0 q11EdgeS003G016082P08AtanH1_exact hBridge33
theorem q11EdgeS003G016082P08AtanP0_exact : (q11EdgeS003G016082P08AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS003G016082P08AtanP0 := by
  have hBridge1 : q11EdgeS003G016082P08AtanP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS003G016082P08AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_93f8b1a90e623004 : q11EdgeS003G016082P08AtanP1 = N3.frac (4675824966439704025) (((1 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS003G016082P08AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G016082P08AtanP1_exact : (q11EdgeS003G016082P08AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS003G016082P08AtanP1 := by
  have hBridge1 : q11EdgeS003G016082P08AtanP1 = N3.frac (4675824966439704025) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_93f8b1a90e623004
  have hBridge2 : q11EdgeS003G016082P08AtanP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS003G016082P08AtanDown = N3.frac (2162365595) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (2162365595 : Int) * (2162365595 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (4675824966439704025 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS003G016082P08AtanDown * q11EdgeS003G016082P08AtanDown) = N3.frac (4675824966439704025) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G016082P08AtanDown ^ 2) = (q11EdgeS003G016082P08AtanDown * q11EdgeS003G016082P08AtanDown) := pow_two q11EdgeS003G016082P08AtanDown
  have hBridge10 : (q11EdgeS003G016082P08AtanDown ^ 2) = N3.frac (4675824966439704025) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (4675824966439704025 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (4675824966439704025 : Int) * 1 * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G016082P08AtanP0 * (q11EdgeS003G016082P08AtanDown ^ 2)) = N3.frac (4675824966439704025) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (4675824966439704025 : Int) * ((1 * 2 ^ 80 : Nat) : Int) = (4675824966439704025 : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G016082P08AtanP0 * (q11EdgeS003G016082P08AtanDown ^ 2)) = q11EdgeS003G016082P08AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G016082P08AtanDown ^ 2) 0 q11EdgeS003G016082P08AtanP0 q11EdgeS003G016082P08AtanP1 q11EdgeS003G016082P08AtanP0_exact hBridge19
private theorem root158SharedFracBridge_0efa9e7f6897301f : q11EdgeS003G016082P08AtanP2 = N3.frac (21863339116780859271684715929601200625) (((1 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS003G016082P08AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G016082P08AtanP2_exact : (q11EdgeS003G016082P08AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS003G016082P08AtanP2 := by
  have hBridge1 : q11EdgeS003G016082P08AtanP2 = N3.frac (21863339116780859271684715929601200625) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_0efa9e7f6897301f
  have hBridge2 : q11EdgeS003G016082P08AtanP1 = N3.frac (4675824966439704025) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_93f8b1a90e623004
  have hBridge3 : q11EdgeS003G016082P08AtanDown = N3.frac (2162365595) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (2162365595 : Int) * (2162365595 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (4675824966439704025 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS003G016082P08AtanDown * q11EdgeS003G016082P08AtanDown) = N3.frac (4675824966439704025) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G016082P08AtanDown ^ 2) = (q11EdgeS003G016082P08AtanDown * q11EdgeS003G016082P08AtanDown) := pow_two q11EdgeS003G016082P08AtanDown
  have hBridge10 : (q11EdgeS003G016082P08AtanDown ^ 2) = N3.frac (4675824966439704025) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (4675824966439704025 : Int) * (4675824966439704025 : Int) * (((1 * 2 ^ 160 : Nat) : Int) : Int) = (21863339116780859271684715929601200625 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G016082P08AtanP1 * (q11EdgeS003G016082P08AtanDown ^ 2)) = N3.frac (21863339116780859271684715929601200625) (((1 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (21863339116780859271684715929601200625 : Int) * ((1 * 2 ^ 160 : Nat) : Int) = (21863339116780859271684715929601200625 : Int) * ((1 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G016082P08AtanP1 * (q11EdgeS003G016082P08AtanDown ^ 2)) = q11EdgeS003G016082P08AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G016082P08AtanDown ^ 2) 1 q11EdgeS003G016082P08AtanP1 q11EdgeS003G016082P08AtanP2 q11EdgeS003G016082P08AtanP1_exact hBridge19
private theorem root158SharedFracBridge_53bb29f939b02092 : q11EdgeS003G016082P08AtanP3 = N3.frac (102229146891981729543064460488965530431177068309645015625) (((1 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS003G016082P08AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G016082P08AtanP3_exact : (q11EdgeS003G016082P08AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS003G016082P08AtanP3 := by
  have hBridge1 : q11EdgeS003G016082P08AtanP3 = N3.frac (102229146891981729543064460488965530431177068309645015625) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_53bb29f939b02092
  have hBridge2 : q11EdgeS003G016082P08AtanP2 = N3.frac (21863339116780859271684715929601200625) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_0efa9e7f6897301f
  have hBridge3 : q11EdgeS003G016082P08AtanDown = N3.frac (2162365595) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (2162365595 : Int) * (2162365595 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (4675824966439704025 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS003G016082P08AtanDown * q11EdgeS003G016082P08AtanDown) = N3.frac (4675824966439704025) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G016082P08AtanDown ^ 2) = (q11EdgeS003G016082P08AtanDown * q11EdgeS003G016082P08AtanDown) := pow_two q11EdgeS003G016082P08AtanDown
  have hBridge10 : (q11EdgeS003G016082P08AtanDown ^ 2) = N3.frac (4675824966439704025) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (21863339116780859271684715929601200625 : Int) * (4675824966439704025 : Int) * (((1 * 2 ^ 240 : Nat) : Int) : Int) = (102229146891981729543064460488965530431177068309645015625 : Int) * ((1 * 2 ^ 160 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G016082P08AtanP2 * (q11EdgeS003G016082P08AtanDown ^ 2)) = N3.frac (102229146891981729543064460488965530431177068309645015625) (((1 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (102229146891981729543064460488965530431177068309645015625 : Int) * ((1 * 2 ^ 240 : Nat) : Int) = (102229146891981729543064460488965530431177068309645015625 : Int) * ((1 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G016082P08AtanP2 * (q11EdgeS003G016082P08AtanDown ^ 2)) = q11EdgeS003G016082P08AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G016082P08AtanDown ^ 2) 2 q11EdgeS003G016082P08AtanP2 q11EdgeS003G016082P08AtanP3 q11EdgeS003G016082P08AtanP2_exact hBridge19
private theorem root158SharedFracBridge_3db96a0fb78da42a : q11EdgeS003G016082P08AtanP4 = N3.frac (478005597335360043574041183208172448814982092585774125080285953441500390625) (((1 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS003G016082P08AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G016082P08AtanP4_exact : (q11EdgeS003G016082P08AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS003G016082P08AtanP4 := by
  have hBridge1 : q11EdgeS003G016082P08AtanP4 = N3.frac (478005597335360043574041183208172448814982092585774125080285953441500390625) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_3db96a0fb78da42a
  have hBridge2 : q11EdgeS003G016082P08AtanP3 = N3.frac (102229146891981729543064460488965530431177068309645015625) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_53bb29f939b02092
  have hBridge3 : q11EdgeS003G016082P08AtanDown = N3.frac (2162365595) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (2162365595 : Int) * (2162365595 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (4675824966439704025 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS003G016082P08AtanDown * q11EdgeS003G016082P08AtanDown) = N3.frac (4675824966439704025) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G016082P08AtanDown ^ 2) = (q11EdgeS003G016082P08AtanDown * q11EdgeS003G016082P08AtanDown) := pow_two q11EdgeS003G016082P08AtanDown
  have hBridge10 : (q11EdgeS003G016082P08AtanDown ^ 2) = N3.frac (4675824966439704025) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (102229146891981729543064460488965530431177068309645015625 : Int) * (4675824966439704025 : Int) * (((1 * 2 ^ 320 : Nat) : Int) : Int) = (478005597335360043574041183208172448814982092585774125080285953441500390625 : Int) * ((1 * 2 ^ 240 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G016082P08AtanP3 * (q11EdgeS003G016082P08AtanDown ^ 2)) = N3.frac (478005597335360043574041183208172448814982092585774125080285953441500390625) (((1 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (478005597335360043574041183208172448814982092585774125080285953441500390625 : Int) * ((1 * 2 ^ 320 : Nat) : Int) = (478005597335360043574041183208172448814982092585774125080285953441500390625 : Int) * ((1 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G016082P08AtanP3 * (q11EdgeS003G016082P08AtanDown ^ 2)) = q11EdgeS003G016082P08AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G016082P08AtanDown ^ 2) 3 q11EdgeS003G016082P08AtanP3 q11EdgeS003G016082P08AtanP4 q11EdgeS003G016082P08AtanP3_exact hBridge19
private theorem root158SharedFracBridge_40295088c820a71c : q11EdgeS003G016082P08AtanP5 = N3.frac (2235070506118600551463236719940634005174846221993540256900095356059536328862317667546884765625) (((1 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS003G016082P08AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G016082P08AtanP5_exact : (q11EdgeS003G016082P08AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS003G016082P08AtanP5 := by
  have hBridge1 : q11EdgeS003G016082P08AtanP5 = N3.frac (2235070506118600551463236719940634005174846221993540256900095356059536328862317667546884765625) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_40295088c820a71c
  have hBridge2 : q11EdgeS003G016082P08AtanP4 = N3.frac (478005597335360043574041183208172448814982092585774125080285953441500390625) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_3db96a0fb78da42a
  have hBridge3 : q11EdgeS003G016082P08AtanDown = N3.frac (2162365595) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (2162365595 : Int) * (2162365595 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (4675824966439704025 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS003G016082P08AtanDown * q11EdgeS003G016082P08AtanDown) = N3.frac (4675824966439704025) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G016082P08AtanDown ^ 2) = (q11EdgeS003G016082P08AtanDown * q11EdgeS003G016082P08AtanDown) := pow_two q11EdgeS003G016082P08AtanDown
  have hBridge10 : (q11EdgeS003G016082P08AtanDown ^ 2) = N3.frac (4675824966439704025) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (478005597335360043574041183208172448814982092585774125080285953441500390625 : Int) * (4675824966439704025 : Int) * (((1 * 2 ^ 400 : Nat) : Int) : Int) = (2235070506118600551463236719940634005174846221993540256900095356059536328862317667546884765625 : Int) * ((1 * 2 ^ 320 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G016082P08AtanP4 * (q11EdgeS003G016082P08AtanDown ^ 2)) = N3.frac (2235070506118600551463236719940634005174846221993540256900095356059536328862317667546884765625) (((1 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (2235070506118600551463236719940634005174846221993540256900095356059536328862317667546884765625 : Int) * ((1 * 2 ^ 400 : Nat) : Int) = (2235070506118600551463236719940634005174846221993540256900095356059536328862317667546884765625 : Int) * ((1 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G016082P08AtanP4 * (q11EdgeS003G016082P08AtanDown ^ 2)) = q11EdgeS003G016082P08AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G016082P08AtanDown ^ 2) 4 q11EdgeS003G016082P08AtanP4 q11EdgeS003G016082P08AtanP5 q11EdgeS003G016082P08AtanP4_exact hBridge19
private theorem root158SharedFracBridge_300e69bd0e77f5ea : q11EdgeS003G016082P08AtanP6 = N3.frac (10450798474262377713212305876111971344550813693135424536506122808602345299821597589973096511883410701406494140625) (((1 * 2 ^ 480 : Nat) : Int)) := by simp only [q11EdgeS003G016082P08AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G016082P08AtanP6_exact : (q11EdgeS003G016082P08AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS003G016082P08AtanP6 := by
  have hBridge1 : q11EdgeS003G016082P08AtanP6 = N3.frac (10450798474262377713212305876111971344550813693135424536506122808602345299821597589973096511883410701406494140625) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_300e69bd0e77f5ea
  have hBridge2 : q11EdgeS003G016082P08AtanP5 = N3.frac (2235070506118600551463236719940634005174846221993540256900095356059536328862317667546884765625) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_40295088c820a71c
  have hBridge3 : q11EdgeS003G016082P08AtanDown = N3.frac (2162365595) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (2162365595 : Int) * (2162365595 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (4675824966439704025 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS003G016082P08AtanDown * q11EdgeS003G016082P08AtanDown) = N3.frac (4675824966439704025) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G016082P08AtanDown ^ 2) = (q11EdgeS003G016082P08AtanDown * q11EdgeS003G016082P08AtanDown) := pow_two q11EdgeS003G016082P08AtanDown
  have hBridge10 : (q11EdgeS003G016082P08AtanDown ^ 2) = N3.frac (4675824966439704025) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (2235070506118600551463236719940634005174846221993540256900095356059536328862317667546884765625 : Int) * (4675824966439704025 : Int) * (((1 * 2 ^ 480 : Nat) : Int) : Int) = (10450798474262377713212305876111971344550813693135424536506122808602345299821597589973096511883410701406494140625 : Int) * ((1 * 2 ^ 400 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G016082P08AtanP5 * (q11EdgeS003G016082P08AtanDown ^ 2)) = N3.frac (10450798474262377713212305876111971344550813693135424536506122808602345299821597589973096511883410701406494140625) (((1 * 2 ^ 480 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (10450798474262377713212305876111971344550813693135424536506122808602345299821597589973096511883410701406494140625 : Int) * ((1 * 2 ^ 480 : Nat) : Int) = (10450798474262377713212305876111971344550813693135424536506122808602345299821597589973096511883410701406494140625 : Int) * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G016082P08AtanP5 * (q11EdgeS003G016082P08AtanDown ^ 2)) = q11EdgeS003G016082P08AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G016082P08AtanDown ^ 2) 5 q11EdgeS003G016082P08AtanP5 q11EdgeS003G016082P08AtanP6 q11EdgeS003G016082P08AtanP5_exact hBridge19
def q11EdgeS003G016082P08AtanSeries : QI := ⟨((4677994600279926338260069280057124691204643453967524098139669689144553360639997193252666153094118358499878729052538473710449796812299130159521157279552501085 : Rat) / (693 * 2 ^ 520)), ((4677994602443298083629051896404573980793432825275423991303654678960014939232870529580037199767551632441599936207577103049803806087889918770064893584213936803 : Rat) / (693 * 2 ^ 520))⟩
def q11EdgeS003G016082P08AtanShifted : QI := ⟨((280092752913787041823361395792588630180405732497826929248827229224373615823257381190370888924459473470396043970817373845983964969013899258837334327101112512663362515553257473 : Rat) / (330448150634765625 * 2 ^ 520)), ((280092752914818617860828535701769253150067085907151244030365097558578657817019987102361508809316655457234697076616775432487289646037733021592856708878143967646174348746913791 : Rat) / (330448150634765625 * 2 ^ 520))⟩
def q11EdgeS003G016082P08AtanPositive : QI := ⟨((1501551322351373453675553666441722935844504669010689260422541235262391892504880140021377410244520833118663520307833462599068803850864735855876664212553774812621896399879702529 : Rat) / (330448150634765625 * 2 ^ 520)), ((1501551322352405029718691955579083624603963873569767390735294435941366544246422548228594581931649113771837438848587493137836039708139567441655655491296552711069599907121952767 : Rat) / (330448150634765625 * 2 ^ 520))⟩
def q11EdgeS003G016082P08AtanValue : QI := ⟨((1455589574705 : Rat) / 1099511627776), ((1455589574707 : Rat) / 1099511627776)⟩
private theorem root158SharedFracBridge_245505d7bcd085c8 : q11EdgeS003G016082P08AtanSeries.lo = N3.frac (4677994600279926338260069280057124691204643453967524098139669689144553360639997193252666153094118358499878729052538473710449796812299130159521157279552501085) (((693 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS003G016082P08AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_1d719b4021c8d9b3 : q11EdgeS003G016082P08AtanSeries.hi = N3.frac (4677994602443298083629051896404573980793432825275423991303654678960014939232870529580037199767551632441599936207577103049803806087889918770064893584213936803) (((693 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS003G016082P08AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G016082P08AtanSeries_exact : atser q11EdgeS003G016082P08AtanRatio = q11EdgeS003G016082P08AtanSeries := by
  refine q11Atser082_exact q11EdgeS003G016082P08AtanRatio q11EdgeS003G016082P08AtanDown q11EdgeS003G016082P08AtanUp q11EdgeS003G016082P08AtanH0 q11EdgeS003G016082P08AtanP6 q11EdgeS003G016082P08AtanSeries
    q11EdgeS003G016082P08AtanDown_exact q11EdgeS003G016082P08AtanUp_exact q11EdgeS003G016082P08AtanH0_exact q11EdgeS003G016082P08AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G016082P08AtanDown = N3.frac (2162365595) (1099511627776) := rfl
  have hBridge5 : q11EdgeS003G016082P08AtanUp = N3.frac (540591399) (274877906944) := rfl
  have hBridge6 : q11EdgeS003G016082P08AtanH0 = N3.frac (1789496858406732704536346311096221178094059746849526365842009546363052834779190995942373513229806197319048517646730090940793) (((693 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_1e0490f16e5024da
  have hBridge7 : q11EdgeS003G016082P08AtanP6 = N3.frac (10450798474262377713212305876111971344550813693135424536506122808602345299821597589973096511883410701406494140625) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_300e69bd0e77f5ea
  have hInt8 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt9 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt10 : (0 : Int) * 1099511627776 ≤ (2162365595 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2162365595 rfl
  have hBridge11 : (0 : Rat) ≤ q11EdgeS003G016082P08AtanDown := by simpa only [hBridge1, hBridge4] using N3.le hInt8 hInt9 hInt10
  have hInt12 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((693 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt14 : (((693 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt15 : (2162365595 : Int) * (1789496858406732704536346311096221178094059746849526365842009546363052834779190995942373513229806197319048517646730090940793 : Int) * (((693 * 2 ^ 440 : Nat) : Int) : Int) = (3869546438979305316650695690119635410020962470461825455542144648717022829093742031559573087647410249600491752695039512901591965216835 : Int) * 1099511627776 * ((693 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS003G016082P08AtanDown * q11EdgeS003G016082P08AtanH0) = N3.frac (3869546438979305316650695690119635410020962470461825455542144648717022829093742031559573087647410249600491752695039512901591965216835) (((693 * 2 ^ 440 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hInt17 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt19 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (2162365595 : Int) * (10450798474262377713212305876111971344550813693135424536506122808602345299821597589973096511883410701406494140625 : Int) * (((1 * 2 ^ 520 : Nat) : Int) : Int) = (22598447061023458569945067157120859203082570259290929693459661468166481512644182266492740872911195951976221039256591796875 : Int) * 1099511627776 * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge21 : (q11EdgeS003G016082P08AtanDown * q11EdgeS003G016082P08AtanP6) = N3.frac (22598447061023458569945067157120859203082570259290929693459661468166481512644182266492740872911195951976221039256591796875) (((1 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt23 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt26 : (13 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (22598447061023458569945067157120859203082570259290929693459661468166481512644182266492740872911195951976221039256591796875 : Int) * 1 * (((1 * 2 ^ 520 : Nat) : Int) : Int) = (1738342081617189120765005165932373784852505404560840745650743189858960116357244789730210836377784303998170849173583984375 : Int) * ((1 * 2 ^ 520 : Nat) : Int) * (13 : Int) := rfl
  have hBridge28 : ((q11EdgeS003G016082P08AtanDown * q11EdgeS003G016082P08AtanP6) / (13 : Rat)) = N3.frac (1738342081617189120765005165932373784852505404560840745650743189858960116357244789730210836377784303998170849173583984375) (((1 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge21 hBridge22).trans (N3.div hInt23 hInt26 hInt24 hInt25 hInt27)
  have hInt29 : (((693 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt30 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt31 : (((693 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt32 : ((3869546438979305316650695690119635410020962470461825455542144648717022829093742031559573087647410249600491752695039512901591965216835 : Int) * ((1 * 2 ^ 520 : Nat) : Int) - (1738342081617189120765005165932373784852505404560840745650743189858960116357244789730210836377784303998170849173583984375 : Int) * ((693 * 2 ^ 440 : Nat) : Int)) * (((693 * 2 ^ 520 : Nat) : Int) : Int) = (4677994600279926338260069280057124691204643453967524098139669689144553360639997193252666153094118358499878729052538473710449796812299130159521157279552501085 : Int) * ((693 * 2 ^ 440 : Nat) : Int) * ((1 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge33 : ((q11EdgeS003G016082P08AtanDown * q11EdgeS003G016082P08AtanH0) - ((q11EdgeS003G016082P08AtanDown * q11EdgeS003G016082P08AtanP6) / (13 : Rat))) = N3.frac (4677994600279926338260069280057124691204643453967524098139669689144553360639997193252666153094118358499878729052538473710449796812299130159521157279552501085) (((693 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge28).trans (N3.sub hInt29 hInt30 hInt31 hInt32)
  have hInt34 : (((693 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt35 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt36 : (((693 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt37 : ((3869546438979305316650695690119635410020962470461825455542144648717022829093742031559573087647410249600491752695039512901591965216835 : Int) * ((1 * 2 ^ 520 : Nat) : Int) + (1738342081617189120765005165932373784852505404560840745650743189858960116357244789730210836377784303998170849173583984375 : Int) * ((693 * 2 ^ 440 : Nat) : Int)) * (((693 * 2 ^ 520 : Nat) : Int) : Int) = (4677994600279926338260069280057127100546768575391645478436829671414619166212487914577939625024179503018600000193817039782669016421344471624318111866954844835 : Int) * ((693 * 2 ^ 440 : Nat) : Int) * ((1 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge38 : ((q11EdgeS003G016082P08AtanDown * q11EdgeS003G016082P08AtanH0) + ((q11EdgeS003G016082P08AtanDown * q11EdgeS003G016082P08AtanP6) / (13 : Rat))) = N3.frac (4677994600279926338260069280057127100546768575391645478436829671414619166212487914577939625024179503018600000193817039782669016421344471624318111866954844835) (((693 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge28).trans (N3.add hInt34 hInt35 hInt36 hInt37)
  have hInt39 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((540591399 : Int) * 1099511627776 - (2162365595 : Int) * 274877906944) * (1099511627776 : Int) = (1 : Int) * 274877906944 * 1099511627776 := rfl
  have hBridge43 : (q11EdgeS003G016082P08AtanUp - q11EdgeS003G016082P08AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (((693 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt45 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (((693 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt47 : ((4677994600279926338260069280057127100546768575391645478436829671414619166212487914577939625024179503018600000193817039782669016421344471624318111866954844835 : Int) * 1099511627776 + (1 : Int) * ((693 * 2 ^ 520 : Nat) : Int)) * (((693 * 2 ^ 520 : Nat) : Int) : Int) = (4677994602443298083629051896404573980793432825275423991303654678960014939232870529580037199767551632441599936207577103049803806087889918770064893584213936803 : Int) * ((693 * 2 ^ 520 : Nat) : Int) * 1099511627776 := rfl
  have hBridge48 : (((q11EdgeS003G016082P08AtanDown * q11EdgeS003G016082P08AtanH0) + ((q11EdgeS003G016082P08AtanDown * q11EdgeS003G016082P08AtanP6) / (13 : Rat))) + (q11EdgeS003G016082P08AtanUp - q11EdgeS003G016082P08AtanDown)) = N3.frac (4677994602443298083629051896404573980793432825275423991303654678960014939232870529580037199767551632441599936207577103049803806087889918770064893584213936803) (((693 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge38 hBridge43).trans (N3.add hInt44 hInt45 hInt46 hInt47)
  have hInt49 : (2 : Nat) * 6 + 1 = 13 := rfl
  have hBridge50 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt49
  have hBridge51 : q11EdgeS003G016082P08AtanSeries.lo = N3.frac (4677994600279926338260069280057124691204643453967524098139669689144553360639997193252666153094118358499878729052538473710449796812299130159521157279552501085) (((693 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_245505d7bcd085c8
  have hBridge52 : q11EdgeS003G016082P08AtanSeries.hi = N3.frac (4677994602443298083629051896404573980793432825275423991303654678960014939232870529580037199767551632441599936207577103049803806087889918770064893584213936803) (((693 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_1d719b4021c8d9b3
  have hInt53 : (((693 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt54 : (((693 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt55 : (4677994600279926338260069280057124691204643453967524098139669689144553360639997193252666153094118358499878729052538473710449796812299130159521157279552501085 : Int) * ((693 * 2 ^ 520 : Nat) : Int) = (4677994600279926338260069280057124691204643453967524098139669689144553360639997193252666153094118358499878729052538473710449796812299130159521157279552501085 : Int) * ((693 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge56 : ((q11EdgeS003G016082P08AtanDown * q11EdgeS003G016082P08AtanH0) - ((q11EdgeS003G016082P08AtanDown * q11EdgeS003G016082P08AtanP6) / (13 : Rat))) = q11EdgeS003G016082P08AtanSeries.lo := by simpa only [hBridge33, hBridge51] using N3.eq hInt53 hInt54 hInt55
  have hInt57 : (((693 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt58 : (((693 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt59 : (4677994602443298083629051896404573980793432825275423991303654678960014939232870529580037199767551632441599936207577103049803806087889918770064893584213936803 : Int) * ((693 * 2 ^ 520 : Nat) : Int) = (4677994602443298083629051896404573980793432825275423991303654678960014939232870529580037199767551632441599936207577103049803806087889918770064893584213936803 : Int) * ((693 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge60 : (((q11EdgeS003G016082P08AtanDown * q11EdgeS003G016082P08AtanH0) + ((q11EdgeS003G016082P08AtanDown * q11EdgeS003G016082P08AtanP6) / (13 : Rat))) + (q11EdgeS003G016082P08AtanUp - q11EdgeS003G016082P08AtanDown)) = q11EdgeS003G016082P08AtanSeries.hi := by simpa only [hBridge48, hBridge52] using N3.eq hInt57 hInt58 hInt59
  simp only [q11QIFields082, q11AtserFinish082, abs_of_nonneg hBridge11, nAtan, hBridge50]
  exact ⟨hBridge56, hBridge60⟩
private theorem root158SharedFracBridge_07f25369a01ebb60 : q11EdgeS003G016082P08AtanShifted.lo = N3.frac (280092752913787041823361395792588630180405732497826929248827229224373615823257381190370888924459473470396043970817373845983964969013899258837334327101112512663362515553257473) (((330448150634765625 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS003G016082P08AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_5c4159fb2c131901 : q11EdgeS003G016082P08AtanShifted.hi = N3.frac (280092752914818617860828535701769253150067085907151244030365097558578657817019987102361508809316655457234697076616775432487289646037733021592856708878143967646174348746913791) (((330448150634765625 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS003G016082P08AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G016082P08AtanShifted_exact : atanS q11EdgeS003G016082P08AtanReduced = q11EdgeS003G016082P08AtanShifted := by
  refine q11AtanS082_exact q11EdgeS003G016082P08AtanReduced q11EdgeS003G016082P08AtanRatio q11EdgeS003G016082P08AtanIndex q11EdgeS003G016082P08AtanSeries q11EdgeS003G016082P08AtanShifted
    q11EdgeS003G016082P08AtanIndex_exact q11EdgeS003G016082P08AtanRatio_exact q11EdgeS003G016082P08AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt4 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge5 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt4
  have hBridge6 : (atTab 1).lo = N3.frac (244978663126864154172) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge7 : (atTab 1).hi = N3.frac (244978663126864154174) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge8 : q11EdgeS003G016082P08AtanSeries.lo = N3.frac (4677994600279926338260069280057124691204643453967524098139669689144553360639997193252666153094118358499878729052538473710449796812299130159521157279552501085) (((693 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_245505d7bcd085c8
  have hBridge9 : q11EdgeS003G016082P08AtanSeries.hi = N3.frac (4677994602443298083629051896404573980793432825275423991303654678960014939232870529580037199767551632441599936207577103049803806087889918770064893584213936803) (((693 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_1d719b4021c8d9b3
  have hInt10 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (((693 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt12 : (((330448150634765625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 330448150634765625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 330448150634765624)
  have hInt13 : ((244978663126864154172 : Int) * ((693 * 2 ^ 520 : Nat) : Int) + (4677994600279926338260069280057124691204643453967524098139669689144553360639997193252666153094118358499878729052538473710449796812299130159521157279552501085 : Int) * 1000000000000000000000) * (((330448150634765625 * 2 ^ 520 : Nat) : Int) : Int) = (280092752913787041823361395792588630180405732497826929248827229224373615823257381190370888924459473470396043970817373845983964969013899258837334327101112512663362515553257473 : Int) * 1000000000000000000000 * ((693 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge14 : ((atTab 1).lo + q11EdgeS003G016082P08AtanSeries.lo) = N3.frac (280092752913787041823361395792588630180405732497826929248827229224373615823257381190370888924459473470396043970817373845983964969013899258837334327101112512663362515553257473) (((330448150634765625 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge6 hBridge8).trans (N3.add hInt10 hInt11 hInt12 hInt13)
  have hInt15 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (((693 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt17 : (((330448150634765625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 330448150634765625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 330448150634765624)
  have hInt18 : ((244978663126864154174 : Int) * ((693 * 2 ^ 520 : Nat) : Int) + (4677994602443298083629051896404573980793432825275423991303654678960014939232870529580037199767551632441599936207577103049803806087889918770064893584213936803 : Int) * 1000000000000000000000) * (((330448150634765625 * 2 ^ 520 : Nat) : Int) : Int) = (280092752914818617860828535701769253150067085907151244030365097558578657817019987102361508809316655457234697076616775432487289646037733021592856708878143967646174348746913791 : Int) * 1000000000000000000000 * ((693 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge19 : ((atTab 1).hi + q11EdgeS003G016082P08AtanSeries.hi) = N3.frac (280092752914818617860828535701769253150067085907151244030365097558578657817019987102361508809316655457234697076616775432487289646037733021592856708878143967646174348746913791) (((330448150634765625 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge7 hBridge9).trans (N3.add hInt15 hInt16 hInt17 hInt18)
  have hBridge20 : q11EdgeS003G016082P08AtanShifted.lo = N3.frac (280092752913787041823361395792588630180405732497826929248827229224373615823257381190370888924459473470396043970817373845983964969013899258837334327101112512663362515553257473) (((330448150634765625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_07f25369a01ebb60
  have hBridge21 : q11EdgeS003G016082P08AtanShifted.hi = N3.frac (280092752914818617860828535701769253150067085907151244030365097558578657817019987102361508809316655457234697076616775432487289646037733021592856708878143967646174348746913791) (((330448150634765625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_5c4159fb2c131901
  have hInt22 : (((330448150634765625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 330448150634765625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 330448150634765624)
  have hInt23 : (((330448150634765625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 330448150634765625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 330448150634765624)
  have hInt24 : (280092752913787041823361395792588630180405732497826929248827229224373615823257381190370888924459473470396043970817373845983964969013899258837334327101112512663362515553257473 : Int) * ((330448150634765625 * 2 ^ 520 : Nat) : Int) = (280092752913787041823361395792588630180405732497826929248827229224373615823257381190370888924459473470396043970817373845983964969013899258837334327101112512663362515553257473 : Int) * ((330448150634765625 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge25 : ((atTab 1).lo + q11EdgeS003G016082P08AtanSeries.lo) = q11EdgeS003G016082P08AtanShifted.lo := by simpa only [hBridge14, hBridge20] using N3.eq hInt22 hInt23 hInt24
  have hInt26 : (((330448150634765625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 330448150634765625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 330448150634765624)
  have hInt27 : (((330448150634765625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 330448150634765625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 330448150634765624)
  have hInt28 : (280092752914818617860828535701769253150067085907151244030365097558578657817019987102361508809316655457234697076616775432487289646037733021592856708878143967646174348746913791 : Int) * ((330448150634765625 * 2 ^ 520 : Nat) : Int) = (280092752914818617860828535701769253150067085907151244030365097558578657817019987102361508809316655457234697076616775432487289646037733021592856708878143967646174348746913791 : Int) * ((330448150634765625 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge29 : ((atTab 1).hi + q11EdgeS003G016082P08AtanSeries.hi) = q11EdgeS003G016082P08AtanShifted.hi := by simpa only [hBridge19, hBridge21] using N3.eq hInt26 hInt27 hInt28
  simp only [q11QIFields082, q11EdgeS003G016082P08AtanIndex, add]
  exact ⟨hBridge25, hBridge29⟩
private theorem root158SharedFracBridge_e11e88e196c0c30d : q11EdgeS003G016082P08AtanPositive.lo = N3.frac (1501551322351373453675553666441722935844504669010689260422541235262391892504880140021377410244520833118663520307833462599068803850864735855876664212553774812621896399879702529) (((330448150634765625 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS003G016082P08AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_94f5b6c105fae201 : q11EdgeS003G016082P08AtanPositive.hi = N3.frac (1501551322352405029718691955579083624603963873569767390735294435941366544246422548228594581931649113771837438848587493137836039708139567441655655491296552711069599907121952767) (((330448150634765625 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS003G016082P08AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G016082P08AtanPositive_exact : atanP q11EdgeS003G016082P08AtanMagnitude = q11EdgeS003G016082P08AtanPositive := by
  refine q11AtanP082_exact q11EdgeS003G016082P08AtanMagnitude q11EdgeS003G016082P08AtanReduced q11EdgeS003G016082P08AtanShifted q11EdgeS003G016082P08AtanPositive
    q11EdgeS003G016082P08AtanReduced_exact q11EdgeS003G016082P08AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G016082P08AtanMagnitude = N3.frac (12662481230119818377) (3192092543750000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (3192092543750000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 3192092543749999999 rfl
  have hInt7 : (1 : Int) * 3192092543750000000 < (12662481230119818377 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 9470388686369818376 rfl
  have hBridge8 : (1 : Rat) < q11EdgeS003G016082P08AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS003G016082P08AtanShifted.lo = N3.frac (280092752913787041823361395792588630180405732497826929248827229224373615823257381190370888924459473470396043970817373845983964969013899258837334327101112512663362515553257473) (((330448150634765625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_07f25369a01ebb60
  have hBridge24 : q11EdgeS003G016082P08AtanShifted.hi = N3.frac (280092752914818617860828535701769253150067085907151244030365097558578657817019987102361508809316655457234697076616775432487289646037733021592856708878143967646174348746913791) (((330448150634765625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_5c4159fb2c131901
  have hInt25 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (((330448150634765625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 330448150634765625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 330448150634765624)
  have hInt32 : (((330448150634765625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 330448150634765625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 330448150634765624)
  have hInt33 : ((157079632679489661923 : Int) * ((330448150634765625 * 2 ^ 520 : Nat) : Int) - (280092752914818617860828535701769253150067085907151244030365097558578657817019987102361508809316655457234697076616775432487289646037733021592856708878143967646174348746913791 : Int) * 100000000000000000000) * (((330448150634765625 * 2 ^ 520 : Nat) : Int) : Int) = (1501551322351373453675553666441722935844504669010689260422541235262391892504880140021377410244520833118663520307833462599068803850864735855876664212553774812621896399879702529 : Int) * 100000000000000000000 * ((330448150634765625 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS003G016082P08AtanShifted.hi) = N3.frac (1501551322351373453675553666441722935844504669010689260422541235262391892504880140021377410244520833118663520307833462599068803850864735855876664212553774812621896399879702529) (((330448150634765625 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (((330448150634765625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 330448150634765625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 330448150634765624)
  have hInt42 : (((330448150634765625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 330448150634765625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 330448150634765624)
  have hInt43 : ((314159265358979323847 : Int) * ((330448150634765625 * 2 ^ 520 : Nat) : Int) - (280092752913787041823361395792588630180405732497826929248827229224373615823257381190370888924459473470396043970817373845983964969013899258837334327101112512663362515553257473 : Int) * 200000000000000000000) * (((330448150634765625 * 2 ^ 520 : Nat) : Int) : Int) = (1501551322352405029718691955579083624603963873569767390735294435941366544246422548228594581931649113771837438848587493137836039708139567441655655491296552711069599907121952767 : Int) * 200000000000000000000 * ((330448150634765625 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS003G016082P08AtanShifted.lo) = N3.frac (1501551322352405029718691955579083624603963873569767390735294435941366544246422548228594581931649113771837438848587493137836039708139567441655655491296552711069599907121952767) (((330448150634765625 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS003G016082P08AtanPositive.lo = N3.frac (1501551322351373453675553666441722935844504669010689260422541235262391892504880140021377410244520833118663520307833462599068803850864735855876664212553774812621896399879702529) (((330448150634765625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_e11e88e196c0c30d
  have hBridge46 : q11EdgeS003G016082P08AtanPositive.hi = N3.frac (1501551322352405029718691955579083624603963873569767390735294435941366544246422548228594581931649113771837438848587493137836039708139567441655655491296552711069599907121952767) (((330448150634765625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_94f5b6c105fae201
  have hInt47 : (((330448150634765625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 330448150634765625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 330448150634765624)
  have hInt48 : (((330448150634765625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 330448150634765625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 330448150634765624)
  have hInt49 : (1501551322351373453675553666441722935844504669010689260422541235262391892504880140021377410244520833118663520307833462599068803850864735855876664212553774812621896399879702529 : Int) * ((330448150634765625 * 2 ^ 520 : Nat) : Int) = (1501551322351373453675553666441722935844504669010689260422541235262391892504880140021377410244520833118663520307833462599068803850864735855876664212553774812621896399879702529 : Int) * ((330448150634765625 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS003G016082P08AtanShifted.hi) = q11EdgeS003G016082P08AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((330448150634765625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 330448150634765625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 330448150634765624)
  have hInt52 : (((330448150634765625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 330448150634765625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 330448150634765624)
  have hInt53 : (1501551322352405029718691955579083624603963873569767390735294435941366544246422548228594581931649113771837438848587493137836039708139567441655655491296552711069599907121952767 : Int) * ((330448150634765625 * 2 ^ 520 : Nat) : Int) = (1501551322352405029718691955579083624603963873569767390735294435941366544246422548228594581931649113771837438848587493137836039708139567441655655491296552711069599907121952767 : Int) * ((330448150634765625 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS003G016082P08AtanShifted.lo) = q11EdgeS003G016082P08AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS003G016082P08AtanValue_exact : atanI q11EdgeS003G016082P08AtanArgument = q11EdgeS003G016082P08AtanValue := by
  refine q11AtanI082_exact q11EdgeS003G016082P08AtanArgument q11EdgeS003G016082P08AtanMagnitude q11EdgeS003G016082P08AtanPositive q11EdgeS003G016082P08AtanValue
    q11EdgeS003G016082P08AtanMagnitude_exact q11EdgeS003G016082P08AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G016082P08AtanArgument = N3.frac (12662481230119818377) (3192092543750000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (3192092543750000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 3192092543749999999 rfl
  have hInt7 : (0 : Int) * 3192092543750000000 ≤ (12662481230119818377 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 12662481230119818377 rfl
  have hBridge8 : (0 : Rat) ≤ q11EdgeS003G016082P08AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS003G016082P08AtanPositive.lo = N3.frac (1501551322351373453675553666441722935844504669010689260422541235262391892504880140021377410244520833118663520307833462599068803850864735855876664212553774812621896399879702529) (((330448150634765625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_e11e88e196c0c30d
  have hBridge10 : q11EdgeS003G016082P08AtanPositive.hi = N3.frac (1501551322352405029718691955579083624603963873569767390735294435941366544246422548228594581931649113771837438848587493137836039708139567441655655491296552711069599907121952767) (((330448150634765625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_94f5b6c105fae201
  have hInt11 : 0 < ((330448150634765625 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 330448150634765625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 330448150634765624)
  have hInt12 : (1455589574705 : Int) * ((330448150634765625 * 2 ^ 520 : Nat) : Int) ≤ (1501551322351373453675553666441722935844504669010689260422541235262391892504880140021377410244520833118663520307833462599068803850864735855876664212553774812621896399879702529 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 721725053928125368773408125835093948689715474984938966274402304978024609871136693809399888064133423007499792902166390252276746905623918380304294949491981051765938243453845504 rfl
  have hInt13 : (1501551322351373453675553666441722935844504669010689260422541235262391892504880140021377410244520833118663520307833462599068803850864735855876664212553774812621896399879702529 : Int) * 1099511627776 < ((1455589574705 : Int)+1) * ((330448150634765625 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 412504791707887789186162104115669157553350993968982983281558154067285750583083039457653198926792367445282443148033174352417032487525370312674039860226802948234061756546154495 rfl
  have hBridge14 : (rdn q11EdgeS003G016082P08AtanPositive.lo) = N3.frac (1455589574705) 1099511627776 := root129_rdn_cert (1455589574705 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((330448150634765625 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 330448150634765625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 330448150634765624)
  have hInt16 : ((1455589574707 : Int)-1) * ((330448150634765625 * 2 ^ 520 : Nat) : Int) < (1501551322352405029718691955579083624603963873569767390735294435941366544246422548228594581931649113771837438848587493137836039708139567441655655491296552711069599907121952767 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 721725062657817695705027650229826964664804424168936667411849600918720738269331313395622848968631308127608268964744595455947855788592703561105434066044103908716702187957256191 rfl
  have hInt17 : (1501551322352405029718691955579083624603963873569767390735294435941366544246422548228594581931649113771837438848587493137836039708139567441655655491296552711069599907121952767 : Int) * 1099511627776 ≤ (1455589574707 : Int) * ((330448150634765625 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 412504782978195462254542579720936141578262044784985282144110858126589622184888419871430238022294482325173967085454969148745923604556585131872900743674680091283297812042743808 rfl
  have hBridge18 : (rup q11EdgeS003G016082P08AtanPositive.hi) = N3.frac (1455589574707) 1099511627776 := root129_rup_cert (1455589574707 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS003G016082P08AtanValue.lo = N3.frac (1455589574705) (1099511627776) := rfl
  have hBridge20 : q11EdgeS003G016082P08AtanValue.hi = N3.frac (1455589574707) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1455589574705 : Int) * 1099511627776 = (1455589574705 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn q11EdgeS003G016082P08AtanPositive.lo) = q11EdgeS003G016082P08AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1455589574707 : Int) * 1099511627776 = (1455589574707 : Int) * 1099511627776 := rfl
  have hBridge28 : (rup q11EdgeS003G016082P08AtanPositive.hi) = q11EdgeS003G016082P08AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS003G016082P08 : EV := ⟨⟨((-644487333757 : Rat) / 1099511627776), ((-322243666867 : Rat) / 549755813888)⟩, ⟨((77829425061 : Rat) / 549755813888), ((311317700283 : Rat) / 2199023255552)⟩, ⟨((1455589574705 : Rat) / 1099511627776), ((1455589574707 : Rat) / 1099511627776)⟩⟩
theorem q11EdgeS003G016082P08AtU_exact : edge q11EdgeS003G016082P08U q11EdgeS003G016082Y = q11EdgeS003G016082P08 := by
  refine q11Edge082_exact q11EdgeS003G016082P08U q11EdgeS003G016082Y q11EdgeS003G016082P08LogArgument q11EdgeS003G016082P08AtanArgument q11EdgeS003G016082P08LogValue q11EdgeS003G016082P08AtanValue q11EdgeS003G016082P08
    q11EdgeS003G016082P08LogArgument_exact q11EdgeS003G016082P08AtanArgument_exact q11EdgeS003G016082P08LogValue_exact q11EdgeS003G016082P08AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G016082P08U = N3.frac (88637368610838728639) (79343669753721805000) := rfl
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
  have hInt18 : (0 : Int) * 79343669753721805000 ≤ (88637368610838728639 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 88637368610838728639 rfl
  have hBridge19 : (0 : Rat) ≤ q11EdgeS003G016082P08U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt21 : 0 < (15868733950744361 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 15868733950744360 rfl
  have hInt22 : (0 : Int) * 15868733950744361 ≤ (4468929561250000 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 4468929561250000 rfl
  have hBridge23 : (0 : Rat) ≤ q11EdgeS003G016082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS003G016082P08LogValue.lo = N3.frac (77829425061) (274877906944) := rfl
  have hBridge25 : q11EdgeS003G016082P08LogValue.hi = N3.frac (311317700283) (1099511627776) := rfl
  have hInt26 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) * (77829425061 : Int) * (549755813888 : Int) = (77829425061 : Int) * 2 * 274877906944 := rfl
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS003G016082P08LogValue.lo) = N3.frac (77829425061) (549755813888) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1 : Int) * (311317700283 : Int) * (2199023255552 : Int) = (311317700283 : Int) * 2 * 1099511627776 := rfl
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS003G016082P08LogValue.hi) = N3.frac (311317700283) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS003G016082P08AtanValue.lo = N3.frac (1455589574705) (1099511627776) := rfl
  have hBridge37 : q11EdgeS003G016082P08AtanValue.hi = N3.frac (1455589574707) (1099511627776) := rfl
  have hInt38 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : ((77829425061 : Int) * 1 - (1 : Int) * 549755813888) * (549755813888 : Int) = (-471926388827 : Int) * 549755813888 * 1 := rfl
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G016082P08LogValue.lo) - (1 : Rat)) = N3.frac (-471926388827) (549755813888) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (79343669753721805000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt44 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (43619643742318019424907427840000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (88637368610838728639 : Int) * (-471926388827 : Int) * (43619643742318019424907427840000 : Int) = (-41830313283640802698279054516453 : Int) * 79343669753721805000 * 549755813888 := rfl
  have hBridge47 : (q11EdgeS003G016082P08U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G016082P08LogValue.lo) - (1 : Rat))) = N3.frac (-41830313283640802698279054516453) (43619643742318019424907427840000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (15868733950744361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt50 : (1090491093557950485622685696 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (4468929561250000 : Int) * (1455589574705 : Int) * (1090491093557950485622685696 : Int) = (406557954965405609261328125 : Int) * 15868733950744361 * 1099511627776 := rfl
  have hBridge52 : (q11EdgeS003G016082Y * q11EdgeS003G016082P08AtanValue.lo) = N3.frac (406557954965405609261328125) (1090491093557950485622685696) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (43619643742318019424907427840000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (1090491093557950485622685696 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt55 : (43619643742318019424907427840000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt56 : ((-41830313283640802698279054516453 : Int) * 1090491093557950485622685696 + (406557954965405609261328125 : Int) * 43619643742318019424907427840000) * (43619643742318019424907427840000 : Int) = (-25567995085024578327825929516453 : Int) * 43619643742318019424907427840000 * 1090491093557950485622685696 := rfl
  have hBridge57 : ((q11EdgeS003G016082P08U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G016082P08LogValue.lo) - (1 : Rat))) + (q11EdgeS003G016082Y * q11EdgeS003G016082P08AtanValue.lo)) = N3.frac (-25567995085024578327825929516453) (43619643742318019424907427840000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt59 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt60 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt61 : ((311317700283 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (-1887705555269 : Int) * 2199023255552 * 1 := rfl
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G016082P08LogValue.hi) - (1 : Rat)) = N3.frac (-1887705555269) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (79343669753721805000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt64 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt65 : (174478574969272077699629711360000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt66 : (88637368610838728639 : Int) * (-1887705555269 : Int) * (174478574969272077699629711360000 : Int) = (-167321253131106353417293507648891 : Int) * 79343669753721805000 * 2199023255552 := rfl
  have hBridge67 : (q11EdgeS003G016082P08U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G016082P08LogValue.hi) - (1 : Rat))) = N3.frac (-167321253131106353417293507648891) (174478574969272077699629711360000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (15868733950744361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : (1090491093557950485622685696 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt71 : (4468929561250000 : Int) * (1455589574707 : Int) * (1090491093557950485622685696 : Int) = (406557954965964225456484375 : Int) * 15868733950744361 * 1099511627776 := rfl
  have hBridge72 : (q11EdgeS003G016082Y * q11EdgeS003G016082P08AtanValue.hi) = N3.frac (406557954965964225456484375) (1090491093557950485622685696) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (174478574969272077699629711360000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (1090491093557950485622685696 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (174478574969272077699629711360000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : ((-167321253131106353417293507648891 : Int) * 1090491093557950485622685696 + (406557954965964225456484375 : Int) * 174478574969272077699629711360000) * (174478574969272077699629711360000 : Int) = (-102271980336552077344256007648891 : Int) * 174478574969272077699629711360000 * 1090491093557950485622685696 := rfl
  have hBridge77 : ((q11EdgeS003G016082P08U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G016082P08LogValue.hi) - (1 : Rat))) + (q11EdgeS003G016082Y * q11EdgeS003G016082P08AtanValue.hi)) = N3.frac (-102271980336552077344256007648891) (174478574969272077699629711360000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (43619643742318019424907427840000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt79 : (-644487333757 : Int) * 43619643742318019424907427840000 ≤ (-25567995085024578327825929516453 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 12608251739622727330990991081472 rfl
  have hInt80 : (-25567995085024578327825929516453 : Int) * 1099511627776 < ((-644487333757 : Int)+1) * 43619643742318019424907427840000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 31011392002695292093916436758527 rfl
  have hBridge81 : (rdn ((q11EdgeS003G016082P08U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G016082P08LogValue.lo) - (1 : Rat))) + (q11EdgeS003G016082Y * q11EdgeS003G016082P08AtanValue.lo))) = N3.frac (-644487333757) 1099511627776 := root129_rdn_cert (-644487333757 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (174478574969272077699629711360000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt83 : ((-644487333734 : Int)-1) * 174478574969272077699629711360000 < (-102271980336552077344256007648891 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 111032038240930777494790638403583 rfl
  have hInt84 : (-102271980336552077344256007648891 : Int) * 1099511627776 ≤ (-644487333734 : Int) * 174478574969272077699629711360000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 63446536728341300204839072956416 rfl
  have hBridge85 : (rup ((q11EdgeS003G016082P08U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G016082P08LogValue.hi) - (1 : Rat))) + (q11EdgeS003G016082Y * q11EdgeS003G016082P08AtanValue.hi))) = N3.frac (-644487333734) 1099511627776 := root129_rup_cert (-644487333734 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS003G016082P08.g.lo = N3.frac (-644487333757) (1099511627776) := rfl
  have hInt87 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (-644487333757 : Int) * 1099511627776 = (-644487333757 : Int) * 1099511627776 := rfl
  have hBridge90 : (rdn ((q11EdgeS003G016082P08U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G016082P08LogValue.lo) - (1 : Rat))) + (q11EdgeS003G016082Y * q11EdgeS003G016082P08AtanValue.lo))) = q11EdgeS003G016082P08.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS003G016082P08.g.hi = N3.frac (-322243666867) (549755813888) := rfl
  have hInt92 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (-644487333734 : Int) * 549755813888 = (-322243666867 : Int) * 1099511627776 := rfl
  have hBridge95 : (rup ((q11EdgeS003G016082P08U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G016082P08LogValue.hi) - (1 : Rat))) + (q11EdgeS003G016082Y * q11EdgeS003G016082P08AtanValue.hi))) = q11EdgeS003G016082P08.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS003G016082P08.l.lo = N3.frac (77829425061) (549755813888) := rfl
  have hInt97 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (77829425061 : Int) * 549755813888 = (77829425061 : Int) * 549755813888 := rfl
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS003G016082P08LogValue.lo) = q11EdgeS003G016082P08.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS003G016082P08.l.hi = N3.frac (311317700283) (2199023255552) := rfl
  have hInt102 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (311317700283 : Int) * 2199023255552 = (311317700283 : Int) * 2199023255552 := rfl
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS003G016082P08LogValue.hi) = q11EdgeS003G016082P08.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS003G016082P08.a.lo = N3.frac (1455589574705) (1099511627776) := rfl
  have hInt107 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (1455589574705 : Int) * 1099511627776 = (1455589574705 : Int) * 1099511627776 := rfl
  have hBridge110 : q11EdgeS003G016082P08AtanValue.lo = q11EdgeS003G016082P08.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS003G016082P08.a.hi = N3.frac (1455589574707) (1099511627776) := rfl
  have hInt112 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt113 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt114 : (1455589574707 : Int) * 1099511627776 = (1455589574707 : Int) * 1099511627776 := rfl
  have hBridge115 : q11EdgeS003G016082P08AtanValue.hi = q11EdgeS003G016082P08.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS003G016082P08_exact : edge (q11EdgeS003G016082X - pinnedEdge 8) q11EdgeS003G016082Y = q11EdgeS003G016082P08 := by
  rw [q11EdgeS003G016082P08U_exact]
  exact q11EdgeS003G016082P08AtU_exact

end Li2Lean.P0.Q11Data
end
