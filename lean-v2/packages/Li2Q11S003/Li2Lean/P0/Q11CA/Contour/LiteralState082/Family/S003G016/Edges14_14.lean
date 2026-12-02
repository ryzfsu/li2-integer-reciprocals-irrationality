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
def q11EdgeS003G016082E0U : Rat := ((187816955802990984889 : Rat) / 79343669753721805000)
def q11EdgeS003G016082E0LogArgument : Rat := ((35774492172688021930939570303006226342321 : Rat) / 6295417929987668396101649332458025000000)
def q11EdgeS003G016082E0AtanArgument : Rat := ((187816955802990984889 : Rat) / 22344647806250000000)
theorem q11EdgeS003G016082E0U_exact : q11EdgeS003G016082X = q11EdgeS003G016082E0U := by
  have hBridge1 : q11EdgeS003G016082X = N3.frac (187816955802990984889) (79343669753721805000) := rfl
  have hBridge2 : q11EdgeS003G016082E0U = N3.frac (187816955802990984889) (79343669753721805000) := rfl
  have hInt3 : (79343669753721805000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (79343669753721805000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (187816955802990984889 : Int) * 79343669753721805000 = (187816955802990984889 : Int) * 79343669753721805000 := rfl
  have hBridge6 : q11EdgeS003G016082X = q11EdgeS003G016082E0U := by simpa only [hBridge1, hBridge2] using N3.eq hInt3 hInt4 hInt5
  exact hBridge6
theorem q11EdgeS003G016082E0LogArgument_exact : q11EdgeS003G016082E0U ^ 2 + q11EdgeS003G016082Y ^ 2 = q11EdgeS003G016082E0LogArgument := by
  have hBridge1 : q11EdgeS003G016082E0U = N3.frac (187816955802990984889) (79343669753721805000) := rfl
  have hInt2 : (79343669753721805000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (79343669753721805000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (6295417929987668396101649332458025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (187816955802990984889 : Int) * (187816955802990984889 : Int) * (6295417929987668396101649332458025000000 : Int) = (35275208887102668993400507803006226342321 : Int) * 79343669753721805000 * 79343669753721805000 := rfl
  have hBridge6 : (q11EdgeS003G016082E0U * q11EdgeS003G016082E0U) = N3.frac (35275208887102668993400507803006226342321) (6295417929987668396101649332458025000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G016082E0U ^ 2) = (q11EdgeS003G016082E0U * q11EdgeS003G016082E0U) := pow_two q11EdgeS003G016082E0U
  have hBridge8 : (q11EdgeS003G016082E0U ^ 2) = N3.frac (35275208887102668993400507803006226342321) (6295417929987668396101649332458025000000) := hBridge7.trans hBridge6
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
  have hInt20 : ((35275208887102668993400507803006226342321 : Int) * 251816717199506735844065973298321 + (19971331423414117501562500000000 : Int) * 6295417929987668396101649332458025000000) * (6295417929987668396101649332458025000000 : Int) = (35774492172688021930939570303006226342321 : Int) * 6295417929987668396101649332458025000000 * 251816717199506735844065973298321 := rfl
  have hBridge21 : ((q11EdgeS003G016082E0U ^ 2) + (q11EdgeS003G016082Y ^ 2)) = N3.frac (35774492172688021930939570303006226342321) (6295417929987668396101649332458025000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS003G016082E0LogArgument = N3.frac (35774492172688021930939570303006226342321) (6295417929987668396101649332458025000000) := rfl
  have hInt23 : (6295417929987668396101649332458025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (6295417929987668396101649332458025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (35774492172688021930939570303006226342321 : Int) * 6295417929987668396101649332458025000000 = (35774492172688021930939570303006226342321 : Int) * 6295417929987668396101649332458025000000 := rfl
  have hBridge26 : ((q11EdgeS003G016082E0U ^ 2) + (q11EdgeS003G016082Y ^ 2)) = q11EdgeS003G016082E0LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS003G016082E0AtanArgument_exact : q11EdgeS003G016082E0U / q11EdgeS003G016082Y = q11EdgeS003G016082E0AtanArgument := by
  have hBridge1 : q11EdgeS003G016082E0U = N3.frac (187816955802990984889) (79343669753721805000) := rfl
  have hBridge2 : q11EdgeS003G016082Y = N3.frac (4468929561250000) (15868733950744361) := rfl
  have hInt3 : (79343669753721805000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (15868733950744361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (22344647806250000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4468929561250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (187816955802990984889 : Int) * 15868733950744361 * (22344647806250000000 : Int) = (187816955802990984889 : Int) * 79343669753721805000 * (4468929561250000 : Int) := rfl
  have hBridge8 : (q11EdgeS003G016082E0U / q11EdgeS003G016082Y) = N3.frac (187816955802990984889) (22344647806250000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS003G016082E0AtanArgument = N3.frac (187816955802990984889) (22344647806250000000) := rfl
  have hInt10 : (22344647806250000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (22344647806250000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (187816955802990984889 : Int) * 22344647806250000000 = (187816955802990984889 : Int) * 22344647806250000000 := rfl
  have hBridge13 : (q11EdgeS003G016082E0U / q11EdgeS003G016082Y) = q11EdgeS003G016082E0AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS003G016082E0LogK : Int := 3
def q11EdgeS003G016082E0LogDown : Rat := ((781013877059 : Rat) / 1099511627776)
def q11EdgeS003G016082E0LogUp : Rat := ((195253469265 : Rat) / 274877906944)
def q11EdgeS003G016082E0LogY : Rat := ((-318497750717 : Rat) / 1880525504835)
theorem q11EdgeS003G016082E0LogK_exact : logRed q11EdgeS003G016082E0LogArgument = q11EdgeS003G016082E0LogK := by
  have hBridge1 : q11EdgeS003G016082E0LogArgument = N3.frac (35774492172688021930939570303006226342321) (6295417929987668396101649332458025000000) := rfl
  have hInt2 : (6295417929987668396101649332458025000000 : Nat) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.natNe0 _ rfl
  have hInt3 : (2346923380827565669080112089514372032081 : Int) * 35774492172688021930939570303006226342321 + (-13336682814556002059795522388143309442428 : Int) * 6295417929987668396101649332458025000000 = 1 := rfl
  have hBridge4 : q11EdgeS003G016082E0LogArgument.num = (35774492172688021930939570303006226342321 : Int) ∧ q11EdgeS003G016082E0LogArgument.den = (6295417929987668396101649332458025000000 : Nat) := N3.canonical hInt2 (2346923380827565669080112089514372032081) (-13336682814556002059795522388143309442428) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 134 ≤ 35774492172688021930939570303006226342321 := Nat.le_of_ble_eq_true rfl
  have hInt6 : (35774492172688021930939570303006226342321 : Nat) < 2 ^ (134 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge7 : Nat.log2 35774492172688021930939570303006226342321 = 134 := N3.log2 hInt5 hInt6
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
  have hInt21 : (35774492172688021930939570303006226342321 : Int) * 1 * (25181671719950673584406597329832100000000 : Int) = (35774492172688021930939570303006226342321 : Int) * 6295417929987668396101649332458025000000 * (4 : Int) := rfl
  have hBridge22 : (q11EdgeS003G016082E0LogArgument / pow2z (2 : Int)) = N3.frac (35774492172688021930939570303006226342321) (25181671719950673584406597329832100000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt40 : 0 < (25181671719950673584406597329832100000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 25181671719950673584406597329832099999999 rfl
  have hInt41 : (4 : Int) * 25181671719950673584406597329832100000000 < (35774492172688021930939570303006226342321 : Int) * 3 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 6596789638261371455192321589690279026962 rfl
  have hBridge42 : ((4 : Rat) / (3 : Rat)) < (q11EdgeS003G016082E0LogArgument / pow2z (2 : Int)) := by simpa only [hBridge30, hBridge22] using N3.lt hInt39 hInt40 hInt41
  have hInt43 : (134 : Int) - 132 = 2 := rfl
  have he : (Nat.log2 q11EdgeS003G016082E0LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS003G016082E0LogArgument.den : Int) = 2 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 35774492172688021930939570303006226342321 : Int) - (Nat.log2 6295417929987668396101649332458025000000 : Int)) = 2
    rw [hBridge7, hBridge10]
    exact hInt43
  exact root129_logRed_upper q11EdgeS003G016082E0LogArgument (2) he hBridge42
theorem q11EdgeS003G016082E0LogDown_exact : rdn (q11EdgeS003G016082E0LogArgument / pow2z q11EdgeS003G016082E0LogK) = q11EdgeS003G016082E0LogDown := by
  have hBridge1 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt2 : 0 ≤ (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3 rfl
  have hInt3 : ((2 : Int) ^ 3) = 8 := rfl
  have hBridge4 : pow2z (3 : Int) = (8 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (3 : Int) = (8 : Rat) := hBridge4
  have hBridge6 : pow2z (3 : Int) = N3.frac (8) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS003G016082E0LogK = pow2z (3 : Int) := by simp only [q11EdgeS003G016082E0LogK]
  have hBridge8 : pow2z q11EdgeS003G016082E0LogK = N3.frac (8) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G016082E0LogArgument = N3.frac (35774492172688021930939570303006226342321) (6295417929987668396101649332458025000000) := rfl
  have hInt10 : (6295417929987668396101649332458025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (50363343439901347168813194659664200000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (35774492172688021930939570303006226342321 : Int) * 1 * (50363343439901347168813194659664200000000 : Int) = (35774492172688021930939570303006226342321 : Int) * 6295417929987668396101649332458025000000 * (8 : Int) := rfl
  have hBridge15 : (q11EdgeS003G016082E0LogArgument / pow2z q11EdgeS003G016082E0LogK) = N3.frac (35774492172688021930939570303006226342321) (50363343439901347168813194659664200000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (50363343439901347168813194659664200000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : (781013877059 : Int) * 50363343439901347168813194659664200000000 ≤ (35774492172688021930939570303006226342321 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 672969913007468088354626884865507908096 rfl
  have hInt18 : (35774492172688021930939570303006226342321 : Int) * 1099511627776 < ((781013877059 : Int)+1) * 50363343439901347168813194659664200000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 49690373526893879080458567774798692091903 rfl
  have hBridge19 : (rdn (q11EdgeS003G016082E0LogArgument / pow2z q11EdgeS003G016082E0LogK)) = N3.frac (781013877059) 1099511627776 := root129_rdn_cert (781013877059 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS003G016082E0LogDown = N3.frac (781013877059) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (781013877059 : Int) * 1099511627776 = (781013877059 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn (q11EdgeS003G016082E0LogArgument / pow2z q11EdgeS003G016082E0LogK)) = q11EdgeS003G016082E0LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS003G016082E0LogUp_exact : rup (q11EdgeS003G016082E0LogArgument / pow2z q11EdgeS003G016082E0LogK) = q11EdgeS003G016082E0LogUp := by
  have hBridge1 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt2 : 0 ≤ (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3 rfl
  have hInt3 : ((2 : Int) ^ 3) = 8 := rfl
  have hBridge4 : pow2z (3 : Int) = (8 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (3 : Int) = (8 : Rat) := hBridge4
  have hBridge6 : pow2z (3 : Int) = N3.frac (8) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS003G016082E0LogK = pow2z (3 : Int) := by simp only [q11EdgeS003G016082E0LogK]
  have hBridge8 : pow2z q11EdgeS003G016082E0LogK = N3.frac (8) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G016082E0LogArgument = N3.frac (35774492172688021930939570303006226342321) (6295417929987668396101649332458025000000) := rfl
  have hInt10 : (6295417929987668396101649332458025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (50363343439901347168813194659664200000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (35774492172688021930939570303006226342321 : Int) * 1 * (50363343439901347168813194659664200000000 : Int) = (35774492172688021930939570303006226342321 : Int) * 6295417929987668396101649332458025000000 * (8 : Int) := rfl
  have hBridge15 : (q11EdgeS003G016082E0LogArgument / pow2z q11EdgeS003G016082E0LogK) = N3.frac (35774492172688021930939570303006226342321) (50363343439901347168813194659664200000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (50363343439901347168813194659664200000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : ((781013877060 : Int)-1) * 50363343439901347168813194659664200000000 < (35774492172688021930939570303006226342321 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 672969913007468088354626884865507908095 rfl
  have hInt18 : (35774492172688021930939570303006226342321 : Int) * 1099511627776 ≤ (781013877060 : Int) * 50363343439901347168813194659664200000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 49690373526893879080458567774798692091904 rfl
  have hBridge19 : (rup (q11EdgeS003G016082E0LogArgument / pow2z q11EdgeS003G016082E0LogK)) = N3.frac (781013877060) 1099511627776 := root129_rup_cert (781013877060 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS003G016082E0LogUp = N3.frac (195253469265) (274877906944) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (781013877060 : Int) * 274877906944 = (195253469265 : Int) * 1099511627776 := rfl
  have hBridge24 : (rup (q11EdgeS003G016082E0LogArgument / pow2z q11EdgeS003G016082E0LogK)) = q11EdgeS003G016082E0LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS003G016082E0LogY_exact : logCoordinate q11EdgeS003G016082E0LogDown = q11EdgeS003G016082E0LogY := by
  have hBridge1 : q11EdgeS003G016082E0LogDown = N3.frac (781013877059) (1099511627776) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((781013877059 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (-318497750717 : Int) * 1099511627776 * 1 := rfl
  have hBridge7 : (q11EdgeS003G016082E0LogDown - (1 : Rat)) = N3.frac (-318497750717) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : ((781013877059 : Int) * 1 + (1 : Int) * 1099511627776) * (1099511627776 : Int) = (1880525504835 : Int) * 1099511627776 * 1 := rfl
  have hBridge13 : (q11EdgeS003G016082E0LogDown + (1 : Rat)) = N3.frac (1880525504835) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1880525504835 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1880525504835 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (-318497750717 : Int) * 1099511627776 * (1880525504835 : Int) = (-318497750717 : Int) * 1099511627776 * (1880525504835 : Int) := rfl
  have hBridge19 : ((q11EdgeS003G016082E0LogDown - (1 : Rat)) / (q11EdgeS003G016082E0LogDown + (1 : Rat))) = N3.frac (-318497750717) (1880525504835) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS003G016082E0LogDown = ((q11EdgeS003G016082E0LogDown - (1 : Rat)) / (q11EdgeS003G016082E0LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS003G016082E0LogDown = N3.frac (-318497750717) (1880525504835) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS003G016082E0LogY = N3.frac (-318497750717) (1880525504835) := rfl
  have hInt23 : (1880525504835 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1880525504835 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (-318497750717 : Int) * 1880525504835 = (-318497750717 : Int) * 1880525504835 := rfl
  have hBridge26 : logCoordinate q11EdgeS003G016082E0LogDown = q11EdgeS003G016082E0LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS003G016082E0LogH0 : Rat := ((43001947229841410401252229738327552005112756802418341926780946717927716611342908401335666141920315702234168707344026664931068 : Rat) / 42587584161158215145839961119352024667624372411323474562981337941702153849149527831228309645233780590141847851519068095703125)
def q11EdgeS003G016082E0LogH1 : Rat := ((4084776523616597900056726628387214733873028225641971242720531816113789103826581123165548938811379887 : Rat) / 12042718891229790289375921953738512030045816841478888047179027174381598712287075272851097879905078125)
def q11EdgeS003G016082E0LogH2 : Rat := ((695350206607669410877354116615966813598789371343215894818138066594724810208 : Rat) / 3405384013903612377538061853958242314800565160483884258142481922810431453125)
def q11EdgeS003G016082E0LogH3 : Rat := ((140706711748456282113128592106053057693664557836647 : Rat) / 962958646373090027867484260348863020816438199948125)
def q11EdgeS003G016082E0LogH4 : Rat := ((4423678363621149128697364 : Rat) / 38900137917684247692149475)
def q11EdgeS003G016082E0LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS003G016082E0LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS003G016082E0LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS003G016082E0LogP1 : Rat := ((101440817211788274014089 : Rat) / 3536376174334931608377225)
def q11EdgeS003G016082E0LogP2 : Rat := ((10290239396595440138872388351292845984970499921 : Rat) / 12505956446403766595681613770764454815797898700625)
def q11EdgeS003G016082E0LogP3 : Rat := ((1043850293695580507158537459237165894265167832070772483267975727386969 : Rat) / 44225766414332628279715089012444705387020326759530964391460804192343265625)
def q11EdgeS003G016082E0LogP4 : Rat := ((105889026839244887966323272217150631700335595188656786282714987386366982807616204624661006241 : Rat) / 156398946639347925836050934464136519870724894045180364249078274991968814445286691855209063375390625)
def q11EdgeS003G016082E0LogP5 : Rat := ((10741469416333983329692522004670258667208156018209809708907354644433830072257147496264025273793415950841466950929449 : Rat) / 553085508586470326569350144407169151527589252095110059259497895346781218820123738067900125262776371300543478591156728515625)
def q11EdgeS003G016082E0LogP6 : Rat := ((1089623435648349681888888090491310532011098420336025010467758110698601300008254373908591955767463115378139093856040786416629127352671006961 : Rat) / 1955918414935111900598851003843661178571410813640752303225743877013839381291443223850952248810371627787746088277192637044739848092056831289306640625)
theorem q11EdgeS003G016082E0LogH6_exact : hsum (q11EdgeS003G016082E0LogY ^ 2) 6 0 = q11EdgeS003G016082E0LogH6 := by
  have hBridge1 : q11EdgeS003G016082E0LogY = N3.frac (-318497750717) (1880525504835) := rfl
  have hInt2 : (1880525504835 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1880525504835 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3536376174334931608377225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-318497750717 : Int) * (-318497750717 : Int) * (3536376174334931608377225 : Int) = (101440817211788274014089 : Int) * 1880525504835 * 1880525504835 := rfl
  have hBridge6 : (q11EdgeS003G016082E0LogY * q11EdgeS003G016082E0LogY) = N3.frac (101440817211788274014089) (3536376174334931608377225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G016082E0LogY ^ 2) = (q11EdgeS003G016082E0LogY * q11EdgeS003G016082E0LogY) := pow_two q11EdgeS003G016082E0LogY
  have hBridge8 : (q11EdgeS003G016082E0LogY ^ 2) = N3.frac (101440817211788274014089) (3536376174334931608377225) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G016082E0LogH6 = N3.frac (0) (1) := rfl
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge14 : (0 : Rat) = q11EdgeS003G016082E0LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS003G016082E0LogH5_exact : hsum (q11EdgeS003G016082E0LogY ^ 2) 5 1 = q11EdgeS003G016082E0LogH5 := by
  have hBridge1 : q11EdgeS003G016082E0LogY = N3.frac (-318497750717) (1880525504835) := rfl
  have hInt2 : (1880525504835 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1880525504835 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3536376174334931608377225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-318497750717 : Int) * (-318497750717 : Int) * (3536376174334931608377225 : Int) = (101440817211788274014089 : Int) * 1880525504835 * 1880525504835 := rfl
  have hBridge6 : (q11EdgeS003G016082E0LogY * q11EdgeS003G016082E0LogY) = N3.frac (101440817211788274014089) (3536376174334931608377225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G016082E0LogY ^ 2) = (q11EdgeS003G016082E0LogY * q11EdgeS003G016082E0LogY) := pow_two q11EdgeS003G016082E0LogY
  have hBridge8 : (q11EdgeS003G016082E0LogY ^ 2) = N3.frac (101440817211788274014089) (3536376174334931608377225) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G016082E0LogH5 = N3.frac (1) (11) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G016082E0LogH6 = N3.frac (0) (1) := rfl
  have hInt19 : (3536376174334931608377225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (101440817211788274014089 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 3536376174334931608377225 * 1 := rfl
  have hBridge23 : ((q11EdgeS003G016082E0LogY ^ 2) * q11EdgeS003G016082E0LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS003G016082E0LogY ^ 2) * q11EdgeS003G016082E0LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS003G016082E0LogY ^ 2) * q11EdgeS003G016082E0LogH6)) = q11EdgeS003G016082E0LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G016082E0LogY ^ 2) 5 0 q11EdgeS003G016082E0LogH6 q11EdgeS003G016082E0LogH5 q11EdgeS003G016082E0LogH6_exact hBridge32
theorem q11EdgeS003G016082E0LogH4_exact : hsum (q11EdgeS003G016082E0LogY ^ 2) 4 2 = q11EdgeS003G016082E0LogH4 := by
  have hBridge1 : q11EdgeS003G016082E0LogY = N3.frac (-318497750717) (1880525504835) := rfl
  have hInt2 : (1880525504835 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1880525504835 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3536376174334931608377225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-318497750717 : Int) * (-318497750717 : Int) * (3536376174334931608377225 : Int) = (101440817211788274014089 : Int) * 1880525504835 * 1880525504835 := rfl
  have hBridge6 : (q11EdgeS003G016082E0LogY * q11EdgeS003G016082E0LogY) = N3.frac (101440817211788274014089) (3536376174334931608377225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G016082E0LogY ^ 2) = (q11EdgeS003G016082E0LogY * q11EdgeS003G016082E0LogY) := pow_two q11EdgeS003G016082E0LogY
  have hBridge8 : (q11EdgeS003G016082E0LogY ^ 2) = N3.frac (101440817211788274014089) (3536376174334931608377225) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G016082E0LogH4 = N3.frac (4423678363621149128697364) (38900137917684247692149475) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G016082E0LogH5 = N3.frac (1) (11) := rfl
  have hInt19 : (3536376174334931608377225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (38900137917684247692149475 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (101440817211788274014089 : Int) * (1 : Int) * (38900137917684247692149475 : Int) = (101440817211788274014089 : Int) * 3536376174334931608377225 * 11 := rfl
  have hBridge23 : ((q11EdgeS003G016082E0LogY ^ 2) * q11EdgeS003G016082E0LogH5) = N3.frac (101440817211788274014089) (38900137917684247692149475) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (38900137917684247692149475 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (38900137917684247692149475 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 38900137917684247692149475 + (101440817211788274014089 : Int) * 9) * (38900137917684247692149475 : Int) = (4423678363621149128697364 : Int) * 9 * 38900137917684247692149475 := rfl
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS003G016082E0LogY ^ 2) * q11EdgeS003G016082E0LogH5)) = N3.frac (4423678363621149128697364) (38900137917684247692149475) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (38900137917684247692149475 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (38900137917684247692149475 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (4423678363621149128697364 : Int) * 38900137917684247692149475 = (4423678363621149128697364 : Int) * 38900137917684247692149475 := rfl
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS003G016082E0LogY ^ 2) * q11EdgeS003G016082E0LogH5)) = q11EdgeS003G016082E0LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G016082E0LogY ^ 2) 4 1 q11EdgeS003G016082E0LogH5 q11EdgeS003G016082E0LogH4 q11EdgeS003G016082E0LogH5_exact hBridge32
theorem q11EdgeS003G016082E0LogH3_exact : hsum (q11EdgeS003G016082E0LogY ^ 2) 3 3 = q11EdgeS003G016082E0LogH3 := by
  have hBridge1 : q11EdgeS003G016082E0LogY = N3.frac (-318497750717) (1880525504835) := rfl
  have hInt2 : (1880525504835 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1880525504835 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3536376174334931608377225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-318497750717 : Int) * (-318497750717 : Int) * (3536376174334931608377225 : Int) = (101440817211788274014089 : Int) * 1880525504835 * 1880525504835 := rfl
  have hBridge6 : (q11EdgeS003G016082E0LogY * q11EdgeS003G016082E0LogY) = N3.frac (101440817211788274014089) (3536376174334931608377225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G016082E0LogY ^ 2) = (q11EdgeS003G016082E0LogY * q11EdgeS003G016082E0LogY) := pow_two q11EdgeS003G016082E0LogY
  have hBridge8 : (q11EdgeS003G016082E0LogY ^ 2) = N3.frac (101440817211788274014089) (3536376174334931608377225) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G016082E0LogH3 = N3.frac (140706711748456282113128592106053057693664557836647) (962958646373090027867484260348863020816438199948125) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G016082E0LogH4 = N3.frac (4423678363621149128697364) (38900137917684247692149475) := rfl
  have hInt19 : (3536376174334931608377225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (38900137917684247692149475 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (137565520910441432552497751478409002973776885706875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (101440817211788274014089 : Int) * (4423678363621149128697364 : Int) * (137565520910441432552497751478409002973776885706875 : Int) = (448741548287835651518691518234864959983953161396 : Int) * 3536376174334931608377225 * 38900137917684247692149475 := rfl
  have hBridge23 : ((q11EdgeS003G016082E0LogY ^ 2) * q11EdgeS003G016082E0LogH4) = N3.frac (448741548287835651518691518234864959983953161396) (137565520910441432552497751478409002973776885706875) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (137565520910441432552497751478409002973776885706875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (962958646373090027867484260348863020816438199948125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 137565520910441432552497751478409002973776885706875 + (448741548287835651518691518234864959983953161396 : Int) * 7) * (962958646373090027867484260348863020816438199948125 : Int) = (140706711748456282113128592106053057693664557836647 : Int) * 7 * 137565520910441432552497751478409002973776885706875 := rfl
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS003G016082E0LogY ^ 2) * q11EdgeS003G016082E0LogH4)) = N3.frac (140706711748456282113128592106053057693664557836647) (962958646373090027867484260348863020816438199948125) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (962958646373090027867484260348863020816438199948125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (962958646373090027867484260348863020816438199948125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (140706711748456282113128592106053057693664557836647 : Int) * 962958646373090027867484260348863020816438199948125 = (140706711748456282113128592106053057693664557836647 : Int) * 962958646373090027867484260348863020816438199948125 := rfl
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS003G016082E0LogY ^ 2) * q11EdgeS003G016082E0LogH4)) = q11EdgeS003G016082E0LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G016082E0LogY ^ 2) 3 2 q11EdgeS003G016082E0LogH4 q11EdgeS003G016082E0LogH3 q11EdgeS003G016082E0LogH4_exact hBridge32
theorem q11EdgeS003G016082E0LogH2_exact : hsum (q11EdgeS003G016082E0LogY ^ 2) 2 4 = q11EdgeS003G016082E0LogH2 := by
  have hBridge1 : q11EdgeS003G016082E0LogY = N3.frac (-318497750717) (1880525504835) := rfl
  have hInt2 : (1880525504835 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1880525504835 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3536376174334931608377225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-318497750717 : Int) * (-318497750717 : Int) * (3536376174334931608377225 : Int) = (101440817211788274014089 : Int) * 1880525504835 * 1880525504835 := rfl
  have hBridge6 : (q11EdgeS003G016082E0LogY * q11EdgeS003G016082E0LogY) = N3.frac (101440817211788274014089) (3536376174334931608377225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G016082E0LogY ^ 2) = (q11EdgeS003G016082E0LogY * q11EdgeS003G016082E0LogY) := pow_two q11EdgeS003G016082E0LogY
  have hBridge8 : (q11EdgeS003G016082E0LogY ^ 2) = N3.frac (101440817211788274014089) (3536376174334931608377225) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G016082E0LogH2 = N3.frac (695350206607669410877354116615966813598789371343215894818138066594724810208) (3405384013903612377538061853958242314800565160483884258142481922810431453125) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G016082E0LogH3 = N3.frac (140706711748456282113128592106053057693664557836647) (962958646373090027867484260348863020816438199948125) := rfl
  have hInt19 : (3536376174334931608377225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (962958646373090027867484260348863020816438199948125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (3405384013903612377538061853958242314800565160483884258142481922810431453125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (101440817211788274014089 : Int) * (140706711748456282113128592106053057693664557836647 : Int) * (3405384013903612377538061853958242314800565160483884258142481922810431453125 : Int) = (14273403826946935369741745824318350638676339246439043189641682032638519583 : Int) * 3536376174334931608377225 * 962958646373090027867484260348863020816438199948125 := rfl
  have hBridge23 : ((q11EdgeS003G016082E0LogY ^ 2) * q11EdgeS003G016082E0LogH3) = N3.frac (14273403826946935369741745824318350638676339246439043189641682032638519583) (3405384013903612377538061853958242314800565160483884258142481922810431453125) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (3405384013903612377538061853958242314800565160483884258142481922810431453125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (3405384013903612377538061853958242314800565160483884258142481922810431453125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 3405384013903612377538061853958242314800565160483884258142481922810431453125 + (14273403826946935369741745824318350638676339246439043189641682032638519583 : Int) * 5) * (3405384013903612377538061853958242314800565160483884258142481922810431453125 : Int) = (695350206607669410877354116615966813598789371343215894818138066594724810208 : Int) * 5 * 3405384013903612377538061853958242314800565160483884258142481922810431453125 := rfl
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS003G016082E0LogY ^ 2) * q11EdgeS003G016082E0LogH3)) = N3.frac (695350206607669410877354116615966813598789371343215894818138066594724810208) (3405384013903612377538061853958242314800565160483884258142481922810431453125) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (3405384013903612377538061853958242314800565160483884258142481922810431453125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (3405384013903612377538061853958242314800565160483884258142481922810431453125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (695350206607669410877354116615966813598789371343215894818138066594724810208 : Int) * 3405384013903612377538061853958242314800565160483884258142481922810431453125 = (695350206607669410877354116615966813598789371343215894818138066594724810208 : Int) * 3405384013903612377538061853958242314800565160483884258142481922810431453125 := rfl
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS003G016082E0LogY ^ 2) * q11EdgeS003G016082E0LogH3)) = q11EdgeS003G016082E0LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G016082E0LogY ^ 2) 2 3 q11EdgeS003G016082E0LogH3 q11EdgeS003G016082E0LogH2 q11EdgeS003G016082E0LogH3_exact hBridge32
theorem q11EdgeS003G016082E0LogH1_exact : hsum (q11EdgeS003G016082E0LogY ^ 2) 1 5 = q11EdgeS003G016082E0LogH1 := by
  have hBridge1 : q11EdgeS003G016082E0LogY = N3.frac (-318497750717) (1880525504835) := rfl
  have hInt2 : (1880525504835 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1880525504835 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3536376174334931608377225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-318497750717 : Int) * (-318497750717 : Int) * (3536376174334931608377225 : Int) = (101440817211788274014089 : Int) * 1880525504835 * 1880525504835 := rfl
  have hBridge6 : (q11EdgeS003G016082E0LogY * q11EdgeS003G016082E0LogY) = N3.frac (101440817211788274014089) (3536376174334931608377225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G016082E0LogY ^ 2) = (q11EdgeS003G016082E0LogY * q11EdgeS003G016082E0LogY) := pow_two q11EdgeS003G016082E0LogY
  have hBridge8 : (q11EdgeS003G016082E0LogY ^ 2) = N3.frac (101440817211788274014089) (3536376174334931608377225) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G016082E0LogH1 = N3.frac (4084776523616597900056726628387214733873028225641971242720531816113789103826581123165548938811379887) (12042718891229790289375921953738512030045816841478888047179027174381598712287075272851097879905078125) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G016082E0LogH2 = N3.frac (695350206607669410877354116615966813598789371343215894818138066594724810208) (3405384013903612377538061853958242314800565160483884258142481922810431453125) := rfl
  have hInt19 : (3536376174334931608377225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (3405384013903612377538061853958242314800565160483884258142481922810431453125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (12042718891229790289375921953738512030045816841478888047179027174381598712287075272851097879905078125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (101440817211788274014089 : Int) * (695350206607669410877354116615966813598789371343215894818138066594724810208 : Int) * (12042718891229790289375921953738512030045816841478888047179027174381598712287075272851097879905078125 : Int) = (70536893206667803598085977141044057191089278482341893660856091319922866397556032215182978843020512 : Int) * 3536376174334931608377225 * 3405384013903612377538061853958242314800565160483884258142481922810431453125 := rfl
  have hBridge23 : ((q11EdgeS003G016082E0LogY ^ 2) * q11EdgeS003G016082E0LogH2) = N3.frac (70536893206667803598085977141044057191089278482341893660856091319922866397556032215182978843020512) (12042718891229790289375921953738512030045816841478888047179027174381598712287075272851097879905078125) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (12042718891229790289375921953738512030045816841478888047179027174381598712287075272851097879905078125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (12042718891229790289375921953738512030045816841478888047179027174381598712287075272851097879905078125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 12042718891229790289375921953738512030045816841478888047179027174381598712287075272851097879905078125 + (70536893206667803598085977141044057191089278482341893660856091319922866397556032215182978843020512 : Int) * 3) * (12042718891229790289375921953738512030045816841478888047179027174381598712287075272851097879905078125 : Int) = (4084776523616597900056726628387214733873028225641971242720531816113789103826581123165548938811379887 : Int) * 3 * 12042718891229790289375921953738512030045816841478888047179027174381598712287075272851097879905078125 := rfl
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS003G016082E0LogY ^ 2) * q11EdgeS003G016082E0LogH2)) = N3.frac (4084776523616597900056726628387214733873028225641971242720531816113789103826581123165548938811379887) (12042718891229790289375921953738512030045816841478888047179027174381598712287075272851097879905078125) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (12042718891229790289375921953738512030045816841478888047179027174381598712287075272851097879905078125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (12042718891229790289375921953738512030045816841478888047179027174381598712287075272851097879905078125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (4084776523616597900056726628387214733873028225641971242720531816113789103826581123165548938811379887 : Int) * 12042718891229790289375921953738512030045816841478888047179027174381598712287075272851097879905078125 = (4084776523616597900056726628387214733873028225641971242720531816113789103826581123165548938811379887 : Int) * 12042718891229790289375921953738512030045816841478888047179027174381598712287075272851097879905078125 := rfl
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS003G016082E0LogY ^ 2) * q11EdgeS003G016082E0LogH2)) = q11EdgeS003G016082E0LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G016082E0LogY ^ 2) 1 4 q11EdgeS003G016082E0LogH2 q11EdgeS003G016082E0LogH1 q11EdgeS003G016082E0LogH2_exact hBridge32
theorem q11EdgeS003G016082E0LogH0_exact : hsum (q11EdgeS003G016082E0LogY ^ 2) 0 6 = q11EdgeS003G016082E0LogH0 := by
  have hBridge1 : q11EdgeS003G016082E0LogY = N3.frac (-318497750717) (1880525504835) := rfl
  have hInt2 : (1880525504835 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1880525504835 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3536376174334931608377225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-318497750717 : Int) * (-318497750717 : Int) * (3536376174334931608377225 : Int) = (101440817211788274014089 : Int) * 1880525504835 * 1880525504835 := rfl
  have hBridge6 : (q11EdgeS003G016082E0LogY * q11EdgeS003G016082E0LogY) = N3.frac (101440817211788274014089) (3536376174334931608377225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G016082E0LogY ^ 2) = (q11EdgeS003G016082E0LogY * q11EdgeS003G016082E0LogY) := pow_two q11EdgeS003G016082E0LogY
  have hBridge8 : (q11EdgeS003G016082E0LogY ^ 2) = N3.frac (101440817211788274014089) (3536376174334931608377225) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G016082E0LogH0 = N3.frac (43001947229841410401252229738327552005112756802418341926780946717927716611342908401335666141920315702234168707344026664931068) (42587584161158215145839961119352024667624372411323474562981337941702153849149527831228309645233780590141847851519068095703125) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G016082E0LogH1 = N3.frac (4084776523616597900056726628387214733873028225641971242720531816113789103826581123165548938811379887) (12042718891229790289375921953738512030045816841478888047179027174381598712287075272851097879905078125) := rfl
  have hInt19 : (3536376174334931608377225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (12042718891229790289375921953738512030045816841478888047179027174381598712287075272851097879905078125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (42587584161158215145839961119352024667624372411323474562981337941702153849149527831228309645233780590141847851519068095703125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (101440817211788274014089 : Int) * (4084776523616597900056726628387214733873028225641971242720531816113789103826581123165548938811379887 : Int) * (42587584161158215145839961119352024667624372411323474562981337941702153849149527831228309645233780590141847851519068095703125 : Int) = (414363068683195255412268618975527337488384391094867363799608776225562762193380570107356496686535112092320855824958569227943 : Int) * 3536376174334931608377225 * 12042718891229790289375921953738512030045816841478888047179027174381598712287075272851097879905078125 := rfl
  have hBridge23 : ((q11EdgeS003G016082E0LogY ^ 2) * q11EdgeS003G016082E0LogH1) = N3.frac (414363068683195255412268618975527337488384391094867363799608776225562762193380570107356496686535112092320855824958569227943) (42587584161158215145839961119352024667624372411323474562981337941702153849149527831228309645233780590141847851519068095703125) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (42587584161158215145839961119352024667624372411323474562981337941702153849149527831228309645233780590141847851519068095703125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (42587584161158215145839961119352024667624372411323474562981337941702153849149527831228309645233780590141847851519068095703125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 42587584161158215145839961119352024667624372411323474562981337941702153849149527831228309645233780590141847851519068095703125 + (414363068683195255412268618975527337488384391094867363799608776225562762193380570107356496686535112092320855824958569227943 : Int) * 1) * (42587584161158215145839961119352024667624372411323474562981337941702153849149527831228309645233780590141847851519068095703125 : Int) = (43001947229841410401252229738327552005112756802418341926780946717927716611342908401335666141920315702234168707344026664931068 : Int) * 1 * 42587584161158215145839961119352024667624372411323474562981337941702153849149527831228309645233780590141847851519068095703125 := rfl
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS003G016082E0LogY ^ 2) * q11EdgeS003G016082E0LogH1)) = N3.frac (43001947229841410401252229738327552005112756802418341926780946717927716611342908401335666141920315702234168707344026664931068) (42587584161158215145839961119352024667624372411323474562981337941702153849149527831228309645233780590141847851519068095703125) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (42587584161158215145839961119352024667624372411323474562981337941702153849149527831228309645233780590141847851519068095703125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (42587584161158215145839961119352024667624372411323474562981337941702153849149527831228309645233780590141847851519068095703125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (43001947229841410401252229738327552005112756802418341926780946717927716611342908401335666141920315702234168707344026664931068 : Int) * 42587584161158215145839961119352024667624372411323474562981337941702153849149527831228309645233780590141847851519068095703125 = (43001947229841410401252229738327552005112756802418341926780946717927716611342908401335666141920315702234168707344026664931068 : Int) * 42587584161158215145839961119352024667624372411323474562981337941702153849149527831228309645233780590141847851519068095703125 := rfl
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS003G016082E0LogY ^ 2) * q11EdgeS003G016082E0LogH1)) = q11EdgeS003G016082E0LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G016082E0LogY ^ 2) 0 5 q11EdgeS003G016082E0LogH1 q11EdgeS003G016082E0LogH0 q11EdgeS003G016082E0LogH1_exact hBridge32
theorem q11EdgeS003G016082E0LogP0_exact : (q11EdgeS003G016082E0LogY ^ 2) ^ (0 : Nat) = q11EdgeS003G016082E0LogP0 := by
  have hBridge1 : q11EdgeS003G016082E0LogP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS003G016082E0LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS003G016082E0LogP1_exact : (q11EdgeS003G016082E0LogY ^ 2) ^ (1 : Nat) = q11EdgeS003G016082E0LogP1 := by
  have hBridge1 : q11EdgeS003G016082E0LogP1 = N3.frac (101440817211788274014089) (3536376174334931608377225) := rfl
  have hBridge2 : q11EdgeS003G016082E0LogP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS003G016082E0LogY = N3.frac (-318497750717) (1880525504835) := rfl
  have hInt4 : (1880525504835 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1880525504835 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3536376174334931608377225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-318497750717 : Int) * (-318497750717 : Int) * (3536376174334931608377225 : Int) = (101440817211788274014089 : Int) * 1880525504835 * 1880525504835 := rfl
  have hBridge8 : (q11EdgeS003G016082E0LogY * q11EdgeS003G016082E0LogY) = N3.frac (101440817211788274014089) (3536376174334931608377225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G016082E0LogY ^ 2) = (q11EdgeS003G016082E0LogY * q11EdgeS003G016082E0LogY) := pow_two q11EdgeS003G016082E0LogY
  have hBridge10 : (q11EdgeS003G016082E0LogY ^ 2) = N3.frac (101440817211788274014089) (3536376174334931608377225) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3536376174334931608377225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (3536376174334931608377225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) * (101440817211788274014089 : Int) * (3536376174334931608377225 : Int) = (101440817211788274014089 : Int) * 1 * 3536376174334931608377225 := rfl
  have hBridge15 : (q11EdgeS003G016082E0LogP0 * (q11EdgeS003G016082E0LogY ^ 2)) = N3.frac (101440817211788274014089) (3536376174334931608377225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (3536376174334931608377225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (3536376174334931608377225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (101440817211788274014089 : Int) * 3536376174334931608377225 = (101440817211788274014089 : Int) * 3536376174334931608377225 := rfl
  have hBridge19 : (q11EdgeS003G016082E0LogP0 * (q11EdgeS003G016082E0LogY ^ 2)) = q11EdgeS003G016082E0LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G016082E0LogY ^ 2) 0 q11EdgeS003G016082E0LogP0 q11EdgeS003G016082E0LogP1 q11EdgeS003G016082E0LogP0_exact hBridge19
theorem q11EdgeS003G016082E0LogP2_exact : (q11EdgeS003G016082E0LogY ^ 2) ^ (2 : Nat) = q11EdgeS003G016082E0LogP2 := by
  have hBridge1 : q11EdgeS003G016082E0LogP2 = N3.frac (10290239396595440138872388351292845984970499921) (12505956446403766595681613770764454815797898700625) := rfl
  have hBridge2 : q11EdgeS003G016082E0LogP1 = N3.frac (101440817211788274014089) (3536376174334931608377225) := rfl
  have hBridge3 : q11EdgeS003G016082E0LogY = N3.frac (-318497750717) (1880525504835) := rfl
  have hInt4 : (1880525504835 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1880525504835 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3536376174334931608377225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-318497750717 : Int) * (-318497750717 : Int) * (3536376174334931608377225 : Int) = (101440817211788274014089 : Int) * 1880525504835 * 1880525504835 := rfl
  have hBridge8 : (q11EdgeS003G016082E0LogY * q11EdgeS003G016082E0LogY) = N3.frac (101440817211788274014089) (3536376174334931608377225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G016082E0LogY ^ 2) = (q11EdgeS003G016082E0LogY * q11EdgeS003G016082E0LogY) := pow_two q11EdgeS003G016082E0LogY
  have hBridge10 : (q11EdgeS003G016082E0LogY ^ 2) = N3.frac (101440817211788274014089) (3536376174334931608377225) := hBridge9.trans hBridge8
  have hInt11 : (3536376174334931608377225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3536376174334931608377225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (12505956446403766595681613770764454815797898700625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (101440817211788274014089 : Int) * (101440817211788274014089 : Int) * (12505956446403766595681613770764454815797898700625 : Int) = (10290239396595440138872388351292845984970499921 : Int) * 3536376174334931608377225 * 3536376174334931608377225 := rfl
  have hBridge15 : (q11EdgeS003G016082E0LogP1 * (q11EdgeS003G016082E0LogY ^ 2)) = N3.frac (10290239396595440138872388351292845984970499921) (12505956446403766595681613770764454815797898700625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (12505956446403766595681613770764454815797898700625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (12505956446403766595681613770764454815797898700625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (10290239396595440138872388351292845984970499921 : Int) * 12505956446403766595681613770764454815797898700625 = (10290239396595440138872388351292845984970499921 : Int) * 12505956446403766595681613770764454815797898700625 := rfl
  have hBridge19 : (q11EdgeS003G016082E0LogP1 * (q11EdgeS003G016082E0LogY ^ 2)) = q11EdgeS003G016082E0LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G016082E0LogY ^ 2) 1 q11EdgeS003G016082E0LogP1 q11EdgeS003G016082E0LogP2 q11EdgeS003G016082E0LogP1_exact hBridge19
theorem q11EdgeS003G016082E0LogP3_exact : (q11EdgeS003G016082E0LogY ^ 2) ^ (3 : Nat) = q11EdgeS003G016082E0LogP3 := by
  have hBridge1 : q11EdgeS003G016082E0LogP3 = N3.frac (1043850293695580507158537459237165894265167832070772483267975727386969) (44225766414332628279715089012444705387020326759530964391460804192343265625) := rfl
  have hBridge2 : q11EdgeS003G016082E0LogP2 = N3.frac (10290239396595440138872388351292845984970499921) (12505956446403766595681613770764454815797898700625) := rfl
  have hBridge3 : q11EdgeS003G016082E0LogY = N3.frac (-318497750717) (1880525504835) := rfl
  have hInt4 : (1880525504835 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1880525504835 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3536376174334931608377225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-318497750717 : Int) * (-318497750717 : Int) * (3536376174334931608377225 : Int) = (101440817211788274014089 : Int) * 1880525504835 * 1880525504835 := rfl
  have hBridge8 : (q11EdgeS003G016082E0LogY * q11EdgeS003G016082E0LogY) = N3.frac (101440817211788274014089) (3536376174334931608377225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G016082E0LogY ^ 2) = (q11EdgeS003G016082E0LogY * q11EdgeS003G016082E0LogY) := pow_two q11EdgeS003G016082E0LogY
  have hBridge10 : (q11EdgeS003G016082E0LogY ^ 2) = N3.frac (101440817211788274014089) (3536376174334931608377225) := hBridge9.trans hBridge8
  have hInt11 : (12505956446403766595681613770764454815797898700625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3536376174334931608377225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (44225766414332628279715089012444705387020326759530964391460804192343265625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (10290239396595440138872388351292845984970499921 : Int) * (101440817211788274014089 : Int) * (44225766414332628279715089012444705387020326759530964391460804192343265625 : Int) = (1043850293695580507158537459237165894265167832070772483267975727386969 : Int) * 12505956446403766595681613770764454815797898700625 * 3536376174334931608377225 := rfl
  have hBridge15 : (q11EdgeS003G016082E0LogP2 * (q11EdgeS003G016082E0LogY ^ 2)) = N3.frac (1043850293695580507158537459237165894265167832070772483267975727386969) (44225766414332628279715089012444705387020326759530964391460804192343265625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (44225766414332628279715089012444705387020326759530964391460804192343265625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (44225766414332628279715089012444705387020326759530964391460804192343265625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1043850293695580507158537459237165894265167832070772483267975727386969 : Int) * 44225766414332628279715089012444705387020326759530964391460804192343265625 = (1043850293695580507158537459237165894265167832070772483267975727386969 : Int) * 44225766414332628279715089012444705387020326759530964391460804192343265625 := rfl
  have hBridge19 : (q11EdgeS003G016082E0LogP2 * (q11EdgeS003G016082E0LogY ^ 2)) = q11EdgeS003G016082E0LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G016082E0LogY ^ 2) 2 q11EdgeS003G016082E0LogP2 q11EdgeS003G016082E0LogP3 q11EdgeS003G016082E0LogP2_exact hBridge19
theorem q11EdgeS003G016082E0LogP4_exact : (q11EdgeS003G016082E0LogY ^ 2) ^ (4 : Nat) = q11EdgeS003G016082E0LogP4 := by
  have hBridge1 : q11EdgeS003G016082E0LogP4 = N3.frac (105889026839244887966323272217150631700335595188656786282714987386366982807616204624661006241) (156398946639347925836050934464136519870724894045180364249078274991968814445286691855209063375390625) := rfl
  have hBridge2 : q11EdgeS003G016082E0LogP3 = N3.frac (1043850293695580507158537459237165894265167832070772483267975727386969) (44225766414332628279715089012444705387020326759530964391460804192343265625) := rfl
  have hBridge3 : q11EdgeS003G016082E0LogY = N3.frac (-318497750717) (1880525504835) := rfl
  have hInt4 : (1880525504835 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1880525504835 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3536376174334931608377225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-318497750717 : Int) * (-318497750717 : Int) * (3536376174334931608377225 : Int) = (101440817211788274014089 : Int) * 1880525504835 * 1880525504835 := rfl
  have hBridge8 : (q11EdgeS003G016082E0LogY * q11EdgeS003G016082E0LogY) = N3.frac (101440817211788274014089) (3536376174334931608377225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G016082E0LogY ^ 2) = (q11EdgeS003G016082E0LogY * q11EdgeS003G016082E0LogY) := pow_two q11EdgeS003G016082E0LogY
  have hBridge10 : (q11EdgeS003G016082E0LogY ^ 2) = N3.frac (101440817211788274014089) (3536376174334931608377225) := hBridge9.trans hBridge8
  have hInt11 : (44225766414332628279715089012444705387020326759530964391460804192343265625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3536376174334931608377225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (156398946639347925836050934464136519870724894045180364249078274991968814445286691855209063375390625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1043850293695580507158537459237165894265167832070772483267975727386969 : Int) * (101440817211788274014089 : Int) * (156398946639347925836050934464136519870724894045180364249078274991968814445286691855209063375390625 : Int) = (105889026839244887966323272217150631700335595188656786282714987386366982807616204624661006241 : Int) * 44225766414332628279715089012444705387020326759530964391460804192343265625 * 3536376174334931608377225 := rfl
  have hBridge15 : (q11EdgeS003G016082E0LogP3 * (q11EdgeS003G016082E0LogY ^ 2)) = N3.frac (105889026839244887966323272217150631700335595188656786282714987386366982807616204624661006241) (156398946639347925836050934464136519870724894045180364249078274991968814445286691855209063375390625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (156398946639347925836050934464136519870724894045180364249078274991968814445286691855209063375390625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (156398946639347925836050934464136519870724894045180364249078274991968814445286691855209063375390625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (105889026839244887966323272217150631700335595188656786282714987386366982807616204624661006241 : Int) * 156398946639347925836050934464136519870724894045180364249078274991968814445286691855209063375390625 = (105889026839244887966323272217150631700335595188656786282714987386366982807616204624661006241 : Int) * 156398946639347925836050934464136519870724894045180364249078274991968814445286691855209063375390625 := rfl
  have hBridge19 : (q11EdgeS003G016082E0LogP3 * (q11EdgeS003G016082E0LogY ^ 2)) = q11EdgeS003G016082E0LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G016082E0LogY ^ 2) 3 q11EdgeS003G016082E0LogP3 q11EdgeS003G016082E0LogP4 q11EdgeS003G016082E0LogP3_exact hBridge19
theorem q11EdgeS003G016082E0LogP5_exact : (q11EdgeS003G016082E0LogY ^ 2) ^ (5 : Nat) = q11EdgeS003G016082E0LogP5 := by
  have hBridge1 : q11EdgeS003G016082E0LogP5 = N3.frac (10741469416333983329692522004670258667208156018209809708907354644433830072257147496264025273793415950841466950929449) (553085508586470326569350144407169151527589252095110059259497895346781218820123738067900125262776371300543478591156728515625) := rfl
  have hBridge2 : q11EdgeS003G016082E0LogP4 = N3.frac (105889026839244887966323272217150631700335595188656786282714987386366982807616204624661006241) (156398946639347925836050934464136519870724894045180364249078274991968814445286691855209063375390625) := rfl
  have hBridge3 : q11EdgeS003G016082E0LogY = N3.frac (-318497750717) (1880525504835) := rfl
  have hInt4 : (1880525504835 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1880525504835 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3536376174334931608377225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-318497750717 : Int) * (-318497750717 : Int) * (3536376174334931608377225 : Int) = (101440817211788274014089 : Int) * 1880525504835 * 1880525504835 := rfl
  have hBridge8 : (q11EdgeS003G016082E0LogY * q11EdgeS003G016082E0LogY) = N3.frac (101440817211788274014089) (3536376174334931608377225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G016082E0LogY ^ 2) = (q11EdgeS003G016082E0LogY * q11EdgeS003G016082E0LogY) := pow_two q11EdgeS003G016082E0LogY
  have hBridge10 : (q11EdgeS003G016082E0LogY ^ 2) = N3.frac (101440817211788274014089) (3536376174334931608377225) := hBridge9.trans hBridge8
  have hInt11 : (156398946639347925836050934464136519870724894045180364249078274991968814445286691855209063375390625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3536376174334931608377225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (553085508586470326569350144407169151527589252095110059259497895346781218820123738067900125262776371300543478591156728515625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (105889026839244887966323272217150631700335595188656786282714987386366982807616204624661006241 : Int) * (101440817211788274014089 : Int) * (553085508586470326569350144407169151527589252095110059259497895346781218820123738067900125262776371300543478591156728515625 : Int) = (10741469416333983329692522004670258667208156018209809708907354644433830072257147496264025273793415950841466950929449 : Int) * 156398946639347925836050934464136519870724894045180364249078274991968814445286691855209063375390625 * 3536376174334931608377225 := rfl
  have hBridge15 : (q11EdgeS003G016082E0LogP4 * (q11EdgeS003G016082E0LogY ^ 2)) = N3.frac (10741469416333983329692522004670258667208156018209809708907354644433830072257147496264025273793415950841466950929449) (553085508586470326569350144407169151527589252095110059259497895346781218820123738067900125262776371300543478591156728515625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (553085508586470326569350144407169151527589252095110059259497895346781218820123738067900125262776371300543478591156728515625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (553085508586470326569350144407169151527589252095110059259497895346781218820123738067900125262776371300543478591156728515625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (10741469416333983329692522004670258667208156018209809708907354644433830072257147496264025273793415950841466950929449 : Int) * 553085508586470326569350144407169151527589252095110059259497895346781218820123738067900125262776371300543478591156728515625 = (10741469416333983329692522004670258667208156018209809708907354644433830072257147496264025273793415950841466950929449 : Int) * 553085508586470326569350144407169151527589252095110059259497895346781218820123738067900125262776371300543478591156728515625 := rfl
  have hBridge19 : (q11EdgeS003G016082E0LogP4 * (q11EdgeS003G016082E0LogY ^ 2)) = q11EdgeS003G016082E0LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G016082E0LogY ^ 2) 4 q11EdgeS003G016082E0LogP4 q11EdgeS003G016082E0LogP5 q11EdgeS003G016082E0LogP4_exact hBridge19
theorem q11EdgeS003G016082E0LogP6_exact : (q11EdgeS003G016082E0LogY ^ 2) ^ (6 : Nat) = q11EdgeS003G016082E0LogP6 := by
  have hBridge1 : q11EdgeS003G016082E0LogP6 = N3.frac (1089623435648349681888888090491310532011098420336025010467758110698601300008254373908591955767463115378139093856040786416629127352671006961) (1955918414935111900598851003843661178571410813640752303225743877013839381291443223850952248810371627787746088277192637044739848092056831289306640625) := rfl
  have hBridge2 : q11EdgeS003G016082E0LogP5 = N3.frac (10741469416333983329692522004670258667208156018209809708907354644433830072257147496264025273793415950841466950929449) (553085508586470326569350144407169151527589252095110059259497895346781218820123738067900125262776371300543478591156728515625) := rfl
  have hBridge3 : q11EdgeS003G016082E0LogY = N3.frac (-318497750717) (1880525504835) := rfl
  have hInt4 : (1880525504835 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1880525504835 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3536376174334931608377225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-318497750717 : Int) * (-318497750717 : Int) * (3536376174334931608377225 : Int) = (101440817211788274014089 : Int) * 1880525504835 * 1880525504835 := rfl
  have hBridge8 : (q11EdgeS003G016082E0LogY * q11EdgeS003G016082E0LogY) = N3.frac (101440817211788274014089) (3536376174334931608377225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G016082E0LogY ^ 2) = (q11EdgeS003G016082E0LogY * q11EdgeS003G016082E0LogY) := pow_two q11EdgeS003G016082E0LogY
  have hBridge10 : (q11EdgeS003G016082E0LogY ^ 2) = N3.frac (101440817211788274014089) (3536376174334931608377225) := hBridge9.trans hBridge8
  have hInt11 : (553085508586470326569350144407169151527589252095110059259497895346781218820123738067900125262776371300543478591156728515625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3536376174334931608377225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1955918414935111900598851003843661178571410813640752303225743877013839381291443223850952248810371627787746088277192637044739848092056831289306640625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (10741469416333983329692522004670258667208156018209809708907354644433830072257147496264025273793415950841466950929449 : Int) * (101440817211788274014089 : Int) * (1955918414935111900598851003843661178571410813640752303225743877013839381291443223850952248810371627787746088277192637044739848092056831289306640625 : Int) = (1089623435648349681888888090491310532011098420336025010467758110698601300008254373908591955767463115378139093856040786416629127352671006961 : Int) * 553085508586470326569350144407169151527589252095110059259497895346781218820123738067900125262776371300543478591156728515625 * 3536376174334931608377225 := rfl
  have hBridge15 : (q11EdgeS003G016082E0LogP5 * (q11EdgeS003G016082E0LogY ^ 2)) = N3.frac (1089623435648349681888888090491310532011098420336025010467758110698601300008254373908591955767463115378139093856040786416629127352671006961) (1955918414935111900598851003843661178571410813640752303225743877013839381291443223850952248810371627787746088277192637044739848092056831289306640625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1955918414935111900598851003843661178571410813640752303225743877013839381291443223850952248810371627787746088277192637044739848092056831289306640625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1955918414935111900598851003843661178571410813640752303225743877013839381291443223850952248810371627787746088277192637044739848092056831289306640625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1089623435648349681888888090491310532011098420336025010467758110698601300008254373908591955767463115378139093856040786416629127352671006961 : Int) * 1955918414935111900598851003843661178571410813640752303225743877013839381291443223850952248810371627787746088277192637044739848092056831289306640625 = (1089623435648349681888888090491310532011098420336025010467758110698601300008254373908591955767463115378139093856040786416629127352671006961 : Int) * 1955918414935111900598851003843661178571410813640752303225743877013839381291443223850952248810371627787746088277192637044739848092056831289306640625 := rfl
  have hBridge19 : (q11EdgeS003G016082E0LogP5 * (q11EdgeS003G016082E0LogY ^ 2)) = q11EdgeS003G016082E0LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G016082E0LogY ^ 2) 5 q11EdgeS003G016082E0LogP5 q11EdgeS003G016082E0LogP6 q11EdgeS003G016082E0LogP5_exact hBridge19
def q11EdgeS003G016082E0LogPositive : QI := ⟨((955152938585 : Rat) / 549755813888), ((59697058675 : Rat) / 34359738368)⟩
theorem q11EdgeS003G016082E0LogPositive_exact : logPos q11EdgeS003G016082E0LogArgument q11EdgeS003G016082E0LogK = q11EdgeS003G016082E0LogPositive := by
  refine q11LogPos082_exact q11EdgeS003G016082E0LogArgument q11EdgeS003G016082E0LogK q11EdgeS003G016082E0LogDown q11EdgeS003G016082E0LogUp q11EdgeS003G016082E0LogY q11EdgeS003G016082E0LogH0 q11EdgeS003G016082E0LogP6 q11EdgeS003G016082E0LogPositive
    q11EdgeS003G016082E0LogDown_exact q11EdgeS003G016082E0LogUp_exact q11EdgeS003G016082E0LogY_exact q11EdgeS003G016082E0LogH0_exact q11EdgeS003G016082E0LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G016082E0LogDown = N3.frac (781013877059) (1099511627776) := rfl
  have hBridge5 : q11EdgeS003G016082E0LogUp = N3.frac (195253469265) (274877906944) := rfl
  have hBridge6 : q11EdgeS003G016082E0LogY = N3.frac (-318497750717) (1880525504835) := rfl
  have hBridge7 : q11EdgeS003G016082E0LogH0 = N3.frac (43001947229841410401252229738327552005112756802418341926780946717927716611342908401335666141920315702234168707344026664931068) (42587584161158215145839961119352024667624372411323474562981337941702153849149527831228309645233780590141847851519068095703125) := rfl
  have hBridge8 : q11EdgeS003G016082E0LogP6 = N3.frac (1089623435648349681888888090491310532011098420336025010467758110698601300008254373908591955767463115378139093856040786416629127352671006961) (1955918414935111900598851003843661178571410813640752303225743877013839381291443223850952248810371627787746088277192637044739848092056831289306640625) := rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt11 : (0 : Int) * 1099511627776 < (781013877059 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 781013877058 rfl
  have hBridge12 : (0 : Rat) < q11EdgeS003G016082E0LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (1880525504835 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1880525504834 rfl
  have hInt14 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt15 : (-318497750717 : Int) * 1 < (0 : Int) * 1880525504835 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 318497750716 rfl
  have hBridge16 : q11EdgeS003G016082E0LogY < (0 : Rat) := by simpa only [hBridge6, hBridge1] using N3.lt hInt13 hInt14 hInt15
  have hBridge17 : (-q11EdgeS003G016082E0LogY) = N3.frac (318497750717) (1880525504835) := (congrArg (fun a : Rat => -a) hBridge6).trans (N3.neg (-318497750717) (1880525504835))
  have hInt18 : (1880525504835 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (42587584161158215145839961119352024667624372411323474562981337941702153849149527831228309645233780590141847851519068095703125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (80087038204365102535438236034086237876163696008954123273036761535503182666378754260222499673746954995872122655237655652300861234912109375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (-318497750717 : Int) * (43001947229841410401252229738327552005112756802418341926780946717927716611342908401335666141920315702234168707344026664931068 : Int) * (80087038204365102535438236034086237876163696008954123273036761535503182666378754260222499673746954995872122655237655652300861234912109375 : Int) = (-13696023469155618233421723611838262799017256325533283089744347434031801200104513614614371984710473854208119064911379931886216181852575756 : Int) * 1880525504835 * 42587584161158215145839961119352024667624372411323474562981337941702153849149527831228309645233780590141847851519068095703125 := rfl
  have hBridge22 : (q11EdgeS003G016082E0LogY * q11EdgeS003G016082E0LogH0) = N3.frac (-13696023469155618233421723611838262799017256325533283089744347434031801200104513614614371984710473854208119064911379931886216181852575756) (80087038204365102535438236034086237876163696008954123273036761535503182666378754260222499673746954995872122655237655652300861234912109375) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (80087038204365102535438236034086237876163696008954123273036761535503182666378754260222499673746954995872122655237655652300861234912109375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (80087038204365102535438236034086237876163696008954123273036761535503182666378754260222499673746954995872122655237655652300861234912109375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (2 : Int) * (-13696023469155618233421723611838262799017256325533283089744347434031801200104513614614371984710473854208119064911379931886216181852575756 : Int) * (80087038204365102535438236034086237876163696008954123273036761535503182666378754260222499673746954995872122655237655652300861234912109375 : Int) = (-27392046938311236466843447223676525598034512651066566179488694868063602400209027229228743969420947708416238129822759863772432363705151512 : Int) * 1 * 80087038204365102535438236034086237876163696008954123273036761535503182666378754260222499673746954995872122655237655652300861234912109375 := rfl
  have hBridge27 : ((2 : Rat) * (q11EdgeS003G016082E0LogY * q11EdgeS003G016082E0LogH0)) = N3.frac (-27392046938311236466843447223676525598034512651066566179488694868063602400209027229228743969420947708416238129822759863772432363705151512) (80087038204365102535438236034086237876163696008954123273036761535503182666378754260222499673746954995872122655237655652300861234912109375) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge22).trans (N3.mul hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (1880525504835 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1955918414935111900598851003843661178571410813640752303225743877013839381291443223850952248810371627787746088277192637044739848092056831289306640625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (3678154464661924310640870622824047463247693404419953829352781003289860454784695322798051890489602633529511926884264159195104325314556384213833794298446044921875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (318497750717 : Int) * (1089623435648349681888888090491310532011098420336025010467758110698601300008254373908591955767463115378139093856040786416629127352671006961 : Int) * (3678154464661924310640870622824047463247693404419953829352781003289860454784695322798051890489602633529511926884264159195104325314556384213833794298446044921875 : Int) = (347042613382529168254693328737611559879107473357535777158637338307138007570601131623463629672496957741198754306313544676708183507012256519177949741037 : Int) * 1880525504835 * 1955918414935111900598851003843661178571410813640752303225743877013839381291443223850952248810371627787746088277192637044739848092056831289306640625 := rfl
  have hBridge32 : ((-q11EdgeS003G016082E0LogY) * q11EdgeS003G016082E0LogP6) = N3.frac (347042613382529168254693328737611559879107473357535777158637338307138007570601131623463629672496957741198754306313544676708183507012256519177949741037) (3678154464661924310640870622824047463247693404419953829352781003289860454784695322798051890489602633529511926884264159195104325314556384213833794298446044921875) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge8).trans (N3.mul hInt28 hInt29 hInt30 hInt31)
  have hInt33 : (1880525504835 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1880525504835 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (3536376174334931608377225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (-318497750717 : Int) * (-318497750717 : Int) * (3536376174334931608377225 : Int) = (101440817211788274014089 : Int) * 1880525504835 * 1880525504835 := rfl
  have hBridge37 : (q11EdgeS003G016082E0LogY * q11EdgeS003G016082E0LogY) = N3.frac (101440817211788274014089) (3536376174334931608377225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt33 hInt34 hInt35 hInt36)
  have hBridge38 : (q11EdgeS003G016082E0LogY ^ 2) = (q11EdgeS003G016082E0LogY * q11EdgeS003G016082E0LogY) := pow_two q11EdgeS003G016082E0LogY
  have hBridge39 : (q11EdgeS003G016082E0LogY ^ 2) = N3.frac (101440817211788274014089) (3536376174334931608377225) := hBridge38.trans hBridge37
  have hInt40 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (3536376174334931608377225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : (3536376174334931608377225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt43 : ((1 : Int) * 3536376174334931608377225 - (101440817211788274014089 : Int) * 1) * (3536376174334931608377225 : Int) = (3434935357123143334363136 : Int) * 1 * 3536376174334931608377225 := rfl
  have hBridge44 : ((1 : Rat) - (q11EdgeS003G016082E0LogY ^ 2)) = N3.frac (3434935357123143334363136) (3536376174334931608377225) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge39).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (3678154464661924310640870622824047463247693404419953829352781003289860454784695322798051890489602633529511926884264159195104325314556384213833794298446044921875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (3536376174334931608377225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (3572646742538255420255331444520004143877564716844391212405119759297062292931119699742311896927051920585561209236129458554325237262999239300403009945600000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt48 : (3434935357123143334363136 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (347042613382529168254693328737611559879107473357535777158637338307138007570601131623463629672496957741198754306313544676708183507012256519177949741037 : Int) * 3536376174334931608377225 * (3572646742538255420255331444520004143877564716844391212405119759297062292931119699742311896927051920585561209236129458554325237262999239300403009945600000000000 : Int) = (347042613382529168254693328737611559879107473357535777158637338307138007570601131623463629672496957741198754306313544676708183507012256519177949741037 : Int) * 3678154464661924310640870622824047463247693404419953829352781003289860454784695322798051890489602633529511926884264159195104325314556384213833794298446044921875 * (3434935357123143334363136 : Int) := rfl
  have hBridge50 : (((-q11EdgeS003G016082E0LogY) * q11EdgeS003G016082E0LogP6) / ((1 : Rat) - (q11EdgeS003G016082E0LogY ^ 2))) = N3.frac (347042613382529168254693328737611559879107473357535777158637338307138007570601131623463629672496957741198754306313544676708183507012256519177949741037) (3572646742538255420255331444520004143877564716844391212405119759297062292931119699742311896927051920585561209236129458554325237262999239300403009945600000000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge32 hBridge44).trans (N3.div hInt45 hInt48 hInt46 hInt47 hInt49)
  have hInt51 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt52 : (3572646742538255420255331444520004143877564716844391212405119759297062292931119699742311896927051920585561209236129458554325237262999239300403009945600000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt53 : (1786323371269127710127665722260002071938782358422195606202559879648531146465559849871155948463525960292780604618064729277162618631499619650201504972800000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (2 : Int) * (347042613382529168254693328737611559879107473357535777158637338307138007570601131623463629672496957741198754306313544676708183507012256519177949741037 : Int) * (1786323371269127710127665722260002071938782358422195606202559879648531146465559849871155948463525960292780604618064729277162618631499619650201504972800000000000 : Int) = (347042613382529168254693328737611559879107473357535777158637338307138007570601131623463629672496957741198754306313544676708183507012256519177949741037 : Int) * 1 * 3572646742538255420255331444520004143877564716844391212405119759297062292931119699742311896927051920585561209236129458554325237262999239300403009945600000000000 := rfl
  have hBridge55 : ((2 : Rat) * (((-q11EdgeS003G016082E0LogY) * q11EdgeS003G016082E0LogP6) / ((1 : Rat) - (q11EdgeS003G016082E0LogY ^ 2)))) = N3.frac (347042613382529168254693328737611559879107473357535777158637338307138007570601131623463629672496957741198754306313544676708183507012256519177949741037) (1786323371269127710127665722260002071938782358422195606202559879648531146465559849871155948463525960292780604618064729277162618631499619650201504972800000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge50).trans (N3.mul hInt51 hInt52 hInt53 hInt54)
  have hInt56 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge57 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt56
  have hBridge58 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge60 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hBridge61 : (q11EdgeS003G016082E0LogK : Rat) = (3 : Rat) := by simp only [q11EdgeS003G016082E0LogK, Int.cast_ofNat]
  have hBridge62 : (q11EdgeS003G016082E0LogK : Rat) = N3.frac (3) (1) := hBridge61.trans hBridge60
  have hInt63 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt64 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt65 : (0 : Int) * 1 ≤ (3 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3 rfl
  have hBridge66 : (0 : Rat) ≤ (q11EdgeS003G016082E0LogK : Rat) := by simpa only [hBridge1, hBridge62] using N3.le hInt63 hInt64 hInt65
  have hInt67 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt68 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : ((195253469265 : Int) * 1099511627776 - (781013877059 : Int) * 274877906944) * (1099511627776 : Int) = (1 : Int) * 274877906944 * 1099511627776 := rfl
  have hBridge71 : (q11EdgeS003G016082E0LogUp - q11EdgeS003G016082E0LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt67 hInt68 hInt69 hInt70)
  have hInt72 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt73 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (781013877059 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (781013877059 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : (1 : Int) * 1099511627776 * (781013877059 : Int) = (1 : Int) * 1099511627776 * (781013877059 : Int) := rfl
  have hBridge77 : ((q11EdgeS003G016082E0LogUp - q11EdgeS003G016082E0LogDown) / q11EdgeS003G016082E0LogDown) = N3.frac (1) (781013877059) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge71 hBridge4).trans (N3.div hInt72 hInt75 hInt73 hInt74 hInt76)
  have hInt78 : (80087038204365102535438236034086237876163696008954123273036761535503182666378754260222499673746954995872122655237655652300861234912109375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt79 : (1786323371269127710127665722260002071938782358422195606202559879648531146465559849871155948463525960292780604618064729277162618631499619650201504972800000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt80 : (27509379917544566735966052122804031907857248319701812335519422146587379655569621688015801606338299788508821311118196830868304326925094142613103176581120000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt81 : ((-27392046938311236466843447223676525598034512651066566179488694868063602400209027229228743969420947708416238129822759863772432363705151512 : Int) * 1786323371269127710127665722260002071938782358422195606202559879648531146465559849871155948463525960292780604618064729277162618631499619650201504972800000000000 - (347042613382529168254693328737611559879107473357535777158637338307138007570601131623463629672496957741198754306313544676708183507012256519177949741037 : Int) * 80087038204365102535438236034086237876163696008954123273036761535503182666378754260222499673746954995872122655237655652300861234912109375) * (27509379917544566735966052122804031907857248319701812335519422146587379655569621688015801606338299788508821311118196830868304326925094142613103176581120000000000 : Int) = (-9408991058582657446627298330877282964599673058349021536205201226785785698608415380934741700238425416259169303753804285265245573641260957613771623694265916758133 : Int) * 80087038204365102535438236034086237876163696008954123273036761535503182666378754260222499673746954995872122655237655652300861234912109375 * 1786323371269127710127665722260002071938782358422195606202559879648531146465559849871155948463525960292780604618064729277162618631499619650201504972800000000000 := rfl
  have hBridge82 : (((2 : Rat) * (q11EdgeS003G016082E0LogY * q11EdgeS003G016082E0LogH0)) - ((2 : Rat) * (((-q11EdgeS003G016082E0LogY) * q11EdgeS003G016082E0LogP6) / ((1 : Rat) - (q11EdgeS003G016082E0LogY ^ 2))))) = N3.frac (-9408991058582657446627298330877282964599673058349021536205201226785785698608415380934741700238425416259169303753804285265245573641260957613771623694265916758133) (27509379917544566735966052122804031907857248319701812335519422146587379655569621688015801606338299788508821311118196830868304326925094142613103176581120000000000) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge27 hBridge55).trans (N3.sub hInt78 hInt79 hInt80 hInt81)
  have hInt83 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt84 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt85 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt86 : (3 : Int) * (693147180559945309417 : Int) * (1000000000000000000000 : Int) = (2079441541679835928251 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge87 : ((q11EdgeS003G016082E0LogK : Rat) * L2.lo) = N3.frac (2079441541679835928251) (1000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge58).trans (N3.mul hInt83 hInt84 hInt85 hInt86)
  have hInt88 : (27509379917544566735966052122804031907857248319701812335519422146587379655569621688015801606338299788508821311118196830868304326925094142613103176581120000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt90 : (1343231441286355797654592388808790620500842203110440055445284284501336897244610433985146562809487294360782290581943204632241422213139362432280428544000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt91 : ((-9408991058582657446627298330877282964599673058349021536205201226785785698608415380934741700238425416259169303753804285265245573641260957613771623694265916758133 : Int) * 1000000000000000000000 + (2079441541679835928251 : Int) * 27509379917544566735966052122804031907857248319701812335519422146587379655569621688015801606338299788508821311118196830868304326925094142613103176581120000000000) * (1343231441286355797654592388808790620500842203110440055445284284501336897244610433985146562809487294360782290581943204632241422213139362432280428544000000000000000000000 : Int) = (2333747867568971395255889530598620735303637767218502474564609697157629470546176084707313693692631253451095854364524945556776745765991441420955789140454850603244603505919 : Int) * 27509379917544566735966052122804031907857248319701812335519422146587379655569621688015801606338299788508821311118196830868304326925094142613103176581120000000000 * 1000000000000000000000 := rfl
  have hBridge92 : ((((2 : Rat) * (q11EdgeS003G016082E0LogY * q11EdgeS003G016082E0LogH0)) - ((2 : Rat) * (((-q11EdgeS003G016082E0LogY) * q11EdgeS003G016082E0LogP6) / ((1 : Rat) - (q11EdgeS003G016082E0LogY ^ 2))))) + ((q11EdgeS003G016082E0LogK : Rat) * L2.lo)) = N3.frac (2333747867568971395255889530598620735303637767218502474564609697157629470546176084707313693692631253451095854364524945556776745765991441420955789140454850603244603505919) (1343231441286355797654592388808790620500842203110440055445284284501336897244610433985146562809487294360782290581943204632241422213139362432280428544000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge82 hBridge87).trans (N3.add hInt88 hInt89 hInt90 hInt91)
  have hInt93 : (80087038204365102535438236034086237876163696008954123273036761535503182666378754260222499673746954995872122655237655652300861234912109375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (1786323371269127710127665722260002071938782358422195606202559879648531146465559849871155948463525960292780604618064729277162618631499619650201504972800000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt95 : (45848966529240944559943420204673386513095413866169687225865703577645632759282702813359669343897166314181368851863661384780507211541823571021838627635200000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt96 : ((-27392046938311236466843447223676525598034512651066566179488694868063602400209027229228743969420947708416238129822759863772432363705151512 : Int) * 1786323371269127710127665722260002071938782358422195606202559879648531146465559849871155948463525960292780604618064729277162618631499619650201504972800000000000 + (347042613382529168254693328737611559879107473357535777158637338307138007570601131623463629672496957741198754306313544676708183507012256519177949741037 : Int) * 80087038204365102535438236034086237876163696008954123273036761535503182666378754260222499673746954995872122655237655652300861234912109375) * (45848966529240944559943420204673386513095413866169687225865703577645632759282702813359669343897166314181368851863661384780507211541823571021838627635200000000000 : Int) = (-15681651746489574924075666581054547399135395023454185594655165483832926131247607912933711410392909370577105008874804421051313995997748175996323538172641774556989 : Int) * 80087038204365102535438236034086237876163696008954123273036761535503182666378754260222499673746954995872122655237655652300861234912109375 * 1786323371269127710127665722260002071938782358422195606202559879648531146465559849871155948463525960292780604618064729277162618631499619650201504972800000000000 := rfl
  have hBridge97 : (((2 : Rat) * (q11EdgeS003G016082E0LogY * q11EdgeS003G016082E0LogH0)) + ((2 : Rat) * (((-q11EdgeS003G016082E0LogY) * q11EdgeS003G016082E0LogP6) / ((1 : Rat) - (q11EdgeS003G016082E0LogY ^ 2))))) = N3.frac (-15681651746489574924075666581054547399135395023454185594655165483832926131247607912933711410392909370577105008874804421051313995997748175996323538172641774556989) (45848966529240944559943420204673386513095413866169687225865703577645632759282702813359669343897166314181368851863661384780507211541823571021838627635200000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge27 hBridge55).trans (N3.add hInt93 hInt94 hInt95 hInt96)
  have hInt98 : (45848966529240944559943420204673386513095413866169687225865703577645632759282702813359669343897166314181368851863661384780507211541823571021838627635200000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (781013877059 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt100 : (45848966529240944559943420204673386513095413866169687225865703577645632759282702813359669343897166314181368851863661384780507211541823571021838627635200000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt101 : ((-15681651746489574924075666581054547399135395023454185594655165483832926131247607912933711410392909370577105008874804421051313995997748175996323538172641774556989 : Int) * 781013877059 + (1 : Int) * 45848966529240944559943420204673386513095413866169687225865703577645632759282702813359669343897166314181368851863661384780507211541823571021838627635200000000000) * (45848966529240944559943420204673386513095413866169687225865703577645632759282702813359669343897166314181368851863661384780507211541823571021838627635200000000000 : Int) = (-15681651746430870504249106465029648172717162851435531800982471095332097054869882146541218895696909147040957579927714572423713541318820517985600264239841774556989 : Int) * 45848966529240944559943420204673386513095413866169687225865703577645632759282702813359669343897166314181368851863661384780507211541823571021838627635200000000000 * 781013877059 := rfl
  have hBridge102 : ((((2 : Rat) * (q11EdgeS003G016082E0LogY * q11EdgeS003G016082E0LogH0)) + ((2 : Rat) * (((-q11EdgeS003G016082E0LogY) * q11EdgeS003G016082E0LogP6) / ((1 : Rat) - (q11EdgeS003G016082E0LogY ^ 2))))) + ((q11EdgeS003G016082E0LogUp - q11EdgeS003G016082E0LogDown) / q11EdgeS003G016082E0LogDown)) = N3.frac (-15681651746430870504249106465029648172717162851435531800982471095332097054869882146541218895696909147040957579927714572423713541318820517985600264239841774556989) (45848966529240944559943420204673386513095413866169687225865703577645632759282702813359669343897166314181368851863661384780507211541823571021838627635200000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge97 hBridge77).trans (N3.add hInt98 hInt99 hInt100 hInt101)
  have hInt103 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt105 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt106 : (3 : Int) * (693147180559945309418 : Int) * (500000000000000000000 : Int) = (1039720770839917964127 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge107 : ((q11EdgeS003G016082E0LogK : Rat) * L2.hi) = N3.frac (1039720770839917964127) (500000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge59).trans (N3.mul hInt103 hInt104 hInt105 hInt106)
  have hInt108 : (45848966529240944559943420204673386513095413866169687225865703577645632759282702813359669343897166314181368851863661384780507211541823571021838627635200000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt110 : (447743813762118599218197462936263540166947401036813351815094761500445632414870144661715520936495764786927430193981068210747140737713120810760142848000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt111 : ((-15681651746430870504249106465029648172717162851435531800982471095332097054869882146541218895696909147040957579927714572423713541318820517985600264239841774556989 : Int) * 500000000000000000000 + (1039720770839917964127 : Int) * 45848966529240944559943420204673386513095413866169687225865703577645632759282702813359669343897166314181368851863661384780507211541823571021838627635200000000000) * (447743813762118599218197462936263540166947401036813351815094761500445632414870144661715520936495764786927430193981068210747140737713120810760142848000000000000000000000 : Int) = (777915956030870268863948245089060553714123941674658939297241160682517650707661630440357372210483021871371830371120789814116726335788215455992691076296410722757623524267 : Int) * 45848966529240944559943420204673386513095413866169687225865703577645632759282702813359669343897166314181368851863661384780507211541823571021838627635200000000000 * 500000000000000000000 := rfl
  have hBridge112 : (((((2 : Rat) * (q11EdgeS003G016082E0LogY * q11EdgeS003G016082E0LogH0)) + ((2 : Rat) * (((-q11EdgeS003G016082E0LogY) * q11EdgeS003G016082E0LogP6) / ((1 : Rat) - (q11EdgeS003G016082E0LogY ^ 2))))) + ((q11EdgeS003G016082E0LogUp - q11EdgeS003G016082E0LogDown) / q11EdgeS003G016082E0LogDown)) + ((q11EdgeS003G016082E0LogK : Rat) * L2.hi)) = N3.frac (777915956030870268863948245089060553714123941674658939297241160682517650707661630440357372210483021871371830371120789814116726335788215455992691076296410722757623524267) (447743813762118599218197462936263540166947401036813351815094761500445632414870144661715520936495764786927430193981068210747140737713120810760142848000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge102 hBridge107).trans (N3.add hInt108 hInt109 hInt110 hInt111)
  have hInt113 : 0 < (1343231441286355797654592388808790620500842203110440055445284284501336897244610433985146562809487294360782290581943204632241422213139362432280428544000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt114 : (1910305877170 : Int) * 1343231441286355797654592388808790620500842203110440055445284284501336897244610433985146562809487294360782290581943204632241422213139362432280428544000000000000000000000 ≤ (2333747867568971395255889530598620735303637767218502474564609697157629470546176084707313693692631253451095854364524945556776745765991441420955789140454850603244603505919 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 673353556513839857143586671438841512041335171510814959557362089143423519931156465451928246701412385803413669974621040909853288587641382382710739328369547880716140806144 rfl
  have hInt115 : (2333747867568971395255889530598620735303637767218502474564609697157629470546176084707313693692631253451095854364524945556776745765991441420955789140454850603244603505919 : Int) * 1099511627776 < ((1910305877170 : Int)+1) * 1343231441286355797654592388808790620500842203110440055445284284501336897244610433985146562809487294360782290581943204632241422213139362432280428544000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 669877884772515940511005717369949108459507031599625095887922195357913377313453968533218316108074908557368620607322163722388133625497980049569689215630452119283859193855 rfl
  have hBridge116 : (rdn ((((2 : Rat) * (q11EdgeS003G016082E0LogY * q11EdgeS003G016082E0LogH0)) - ((2 : Rat) * (((-q11EdgeS003G016082E0LogY) * q11EdgeS003G016082E0LogP6) / ((1 : Rat) - (q11EdgeS003G016082E0LogY ^ 2))))) + ((q11EdgeS003G016082E0LogK : Rat) * L2.lo))) = N3.frac (1910305877170) 1099511627776 := root129_rdn_cert (1910305877170 : Int) hInt113 hBridge92 hInt114 hInt115
  have hInt117 : 0 < (447743813762118599218197462936263540166947401036813351815094761500445632414870144661715520936495764786927430193981068210747140737713120810760142848000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt118 : ((1910305877600 : Int)-1) * 447743813762118599218197462936263540166947401036813351815094761500445632414870144661715520936495764786927430193981068210747140737713120810760142848000000000000000000000 < (777915956030870268863948245089060553714123941674658939297241160682517650707661630440357372210483021871371830371120789814116726335788215455992691076296410722757623524267 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 58228923443245514757370004281255762015601210843864144606161415557364244472932802838094369965365126064758474111444866693801213320460773718132701293495288680199007240191 rfl
  have hInt119 : (777915956030870268863948245089060553714123941674658939297241160682517650707661630440357372210483021871371830371120789814116726335788215455992691076296410722757623524267 : Int) * 1099511627776 ≤ (1910305877600 : Int) * 447743813762118599218197462936263540166947401036813351815094761500445632414870144661715520936495764786927430193981068210747140737713120810760142848000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 389514890318873084460827458655007778151346190192949207208933345943081387941937341823621150971130638722168956082536201516945927417252347092627441554504711319800992759808 rfl
  have hBridge120 : (rup (((((2 : Rat) * (q11EdgeS003G016082E0LogY * q11EdgeS003G016082E0LogH0)) + ((2 : Rat) * (((-q11EdgeS003G016082E0LogY) * q11EdgeS003G016082E0LogP6) / ((1 : Rat) - (q11EdgeS003G016082E0LogY ^ 2))))) + ((q11EdgeS003G016082E0LogUp - q11EdgeS003G016082E0LogDown) / q11EdgeS003G016082E0LogDown)) + ((q11EdgeS003G016082E0LogK : Rat) * L2.hi))) = N3.frac (1910305877600) 1099511627776 := root129_rup_cert (1910305877600 : Int) hInt117 hBridge112 hInt118 hInt119
  have hBridge121 : q11EdgeS003G016082E0LogPositive.lo = N3.frac (955152938585) (549755813888) := rfl
  have hBridge122 : q11EdgeS003G016082E0LogPositive.hi = N3.frac (59697058675) (34359738368) := rfl
  have hInt123 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt124 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt125 : (1910305877170 : Int) * 549755813888 = (955152938585 : Int) * 1099511627776 := rfl
  have hBridge126 : (rdn ((((2 : Rat) * (q11EdgeS003G016082E0LogY * q11EdgeS003G016082E0LogH0)) - ((2 : Rat) * (((-q11EdgeS003G016082E0LogY) * q11EdgeS003G016082E0LogP6) / ((1 : Rat) - (q11EdgeS003G016082E0LogY ^ 2))))) + ((q11EdgeS003G016082E0LogK : Rat) * L2.lo))) = q11EdgeS003G016082E0LogPositive.lo := by simpa only [hBridge116, hBridge121] using N3.eq hInt123 hInt124 hInt125
  have hInt127 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt128 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt129 : (1910305877600 : Int) * 34359738368 = (59697058675 : Int) * 1099511627776 := rfl
  have hBridge130 : (rup (((((2 : Rat) * (q11EdgeS003G016082E0LogY * q11EdgeS003G016082E0LogH0)) + ((2 : Rat) * (((-q11EdgeS003G016082E0LogY) * q11EdgeS003G016082E0LogP6) / ((1 : Rat) - (q11EdgeS003G016082E0LogY ^ 2))))) + ((q11EdgeS003G016082E0LogUp - q11EdgeS003G016082E0LogDown) / q11EdgeS003G016082E0LogDown)) + ((q11EdgeS003G016082E0LogK : Rat) * L2.hi))) = q11EdgeS003G016082E0LogPositive.hi := by simpa only [hBridge120, hBridge122] using N3.eq hInt127 hInt128 hInt129
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge66, abs_of_neg hBridge16]
  exact ⟨hBridge126, hBridge130⟩
def q11EdgeS003G016082E0LogValue : QI := ⟨((955152938585 : Rat) / 549755813888), ((59697058675 : Rat) / 34359738368)⟩
theorem q11EdgeS003G016082E0LogValue_exact : logI q11EdgeS003G016082E0LogArgument = q11EdgeS003G016082E0LogValue := by
  refine q11LogI082_exact q11EdgeS003G016082E0LogArgument q11EdgeS003G016082E0LogK q11EdgeS003G016082E0LogPositive q11EdgeS003G016082E0LogValue q11EdgeS003G016082E0LogK_exact q11EdgeS003G016082E0LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G016082E0LogArgument = N3.frac (35774492172688021930939570303006226342321) (6295417929987668396101649332458025000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (6295417929987668396101649332458025000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 6295417929987668396101649332458024999999 rfl
  have hInt7 : (0 : Int) * 6295417929987668396101649332458025000000 < (35774492172688021930939570303006226342321 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 35774492172688021930939570303006226342320 rfl
  have hBridge8 : (0 : Rat) < q11EdgeS003G016082E0LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS003G016082E0LogPositive.lo = N3.frac (955152938585) (549755813888) := rfl
  have hBridge10 : q11EdgeS003G016082E0LogPositive.hi = N3.frac (59697058675) (34359738368) := rfl
  have hBridge11 : q11EdgeS003G016082E0LogValue.lo = N3.frac (955152938585) (549755813888) := rfl
  have hBridge12 : q11EdgeS003G016082E0LogValue.hi = N3.frac (59697058675) (34359738368) := rfl
  have hInt13 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (955152938585 : Int) * 549755813888 = (955152938585 : Int) * 549755813888 := rfl
  have hBridge16 : q11EdgeS003G016082E0LogPositive.lo = q11EdgeS003G016082E0LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (59697058675 : Int) * 34359738368 = (59697058675 : Int) * 34359738368 := rfl
  have hBridge20 : q11EdgeS003G016082E0LogPositive.hi = q11EdgeS003G016082E0LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS003G016082E0AtanMagnitude : Rat := ((187816955802990984889 : Rat) / 22344647806250000000)
def q11EdgeS003G016082E0AtanReduced : Rat := ((22344647806250000000 : Rat) / 187816955802990984889)
def q11EdgeS003G016082E0AtanRatio : Rat := ((22344647806250000000 : Rat) / 187816955802990984889)
def q11EdgeS003G016082E0AtanDown : Rat := ((130809276385 : Rat) / 1099511627776)
def q11EdgeS003G016082E0AtanUp : Rat := ((65404638193 : Rat) / 549755813888)
def q11EdgeS003G016082E0AtanIndex : Nat := 0
theorem q11EdgeS003G016082E0AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS003G016082E0AtanArgument = q11EdgeS003G016082E0AtanMagnitude := by
  have hBridge1 : q11EdgeS003G016082E0AtanArgument = N3.frac (187816955802990984889) (22344647806250000000) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (22344647806250000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 22344647806249999999 rfl
  have hInt5 : (0 : Int) * 22344647806250000000 ≤ (187816955802990984889 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 187816955802990984889 rfl
  have hBridge6 : (0 : Rat) ≤ q11EdgeS003G016082E0AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS003G016082E0AtanMagnitude = N3.frac (187816955802990984889) (22344647806250000000) := rfl
  have hInt8 : (22344647806250000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (22344647806250000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (187816955802990984889 : Int) * 22344647806250000000 = (187816955802990984889 : Int) * 22344647806250000000 := rfl
  have hBridge11 : q11EdgeS003G016082E0AtanArgument = q11EdgeS003G016082E0AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS003G016082E0AtanReduced_exact : q11AtanPArg082 q11EdgeS003G016082E0AtanMagnitude = q11EdgeS003G016082E0AtanReduced := by
  have hBridge1 : q11EdgeS003G016082E0AtanMagnitude = N3.frac (187816955802990984889) (22344647806250000000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (22344647806250000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 22344647806249999999 rfl
  have hInt5 : (1 : Int) * 22344647806250000000 < (187816955802990984889 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 165472307996740984888 rfl
  have hBridge6 : (1 : Rat) < q11EdgeS003G016082E0AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (22344647806250000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (187816955802990984889 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (187816955802990984889 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) * 22344647806250000000 * (187816955802990984889 : Int) = (22344647806250000000 : Int) * 1 * (187816955802990984889 : Int) := rfl
  have hBridge12 : ((1 : Rat) / q11EdgeS003G016082E0AtanMagnitude) = N3.frac (22344647806250000000) (187816955802990984889) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS003G016082E0AtanReduced = N3.frac (22344647806250000000) (187816955802990984889) := rfl
  have hInt14 : (187816955802990984889 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (187816955802990984889 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (22344647806250000000 : Int) * 187816955802990984889 = (22344647806250000000 : Int) * 187816955802990984889 := rfl
  have hBridge17 : ((1 : Rat) / q11EdgeS003G016082E0AtanMagnitude) = q11EdgeS003G016082E0AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS003G016082E0AtanIndex_exact : atIdx q11EdgeS003G016082E0AtanReduced = q11EdgeS003G016082E0AtanIndex := by
  have hBridge1 : q11EdgeS003G016082E0AtanReduced = N3.frac (22344647806250000000) (187816955802990984889) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (187816955802990984889 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 187816955802990984888 rfl
  have hInt11 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt12 : (22344647806250000000 : Int) * 8 < (1 : Int) * 187816955802990984889 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 9059773352990984888 rfl
  have hBridge13 : q11EdgeS003G016082E0AtanReduced < ((1 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge9] using N3.lt hInt10 hInt11 hInt12
  simp only [atIdx, if_pos hBridge13, q11EdgeS003G016082E0AtanIndex]
theorem q11EdgeS003G016082E0AtanRatio_exact : (q11EdgeS003G016082E0AtanReduced - (q11EdgeS003G016082E0AtanIndex : Rat) / 4) / (1 + q11EdgeS003G016082E0AtanReduced * ((q11EdgeS003G016082E0AtanIndex : Rat) / 4)) = q11EdgeS003G016082E0AtanRatio := by
  have hBridge1 : q11EdgeS003G016082E0AtanReduced = N3.frac (22344647806250000000) (187816955802990984889) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge3 : (q11EdgeS003G016082E0AtanIndex : Rat) = (0 : Rat) := by simp only [q11EdgeS003G016082E0AtanIndex, Nat.cast_zero]
  have hBridge4 : (q11EdgeS003G016082E0AtanIndex : Rat) = N3.frac (0) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (0 : Int) * 1 * (1 : Int) = (0 : Int) * 1 * (4 : Int) := rfl
  have hBridge11 : ((q11EdgeS003G016082E0AtanIndex : Rat) / (4 : Rat)) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (187816955802990984889 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (187816955802990984889 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : ((22344647806250000000 : Int) * 1 - (0 : Int) * 187816955802990984889) * (187816955802990984889 : Int) = (22344647806250000000 : Int) * 187816955802990984889 * 1 := rfl
  have hBridge16 : (q11EdgeS003G016082E0AtanReduced - ((q11EdgeS003G016082E0AtanIndex : Rat) / (4 : Rat))) = N3.frac (22344647806250000000) (187816955802990984889) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (187816955802990984889 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (22344647806250000000 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 187816955802990984889 * 1 := rfl
  have hBridge22 : (q11EdgeS003G016082E0AtanReduced * ((q11EdgeS003G016082E0AtanIndex : Rat) / (4 : Rat))) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : ((1 : Int) * 1 + (0 : Int) * 1) * (1 : Int) = (1 : Int) * 1 * 1 := rfl
  have hBridge27 : ((1 : Rat) + (q11EdgeS003G016082E0AtanReduced * ((q11EdgeS003G016082E0AtanIndex : Rat) / (4 : Rat)))) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (187816955802990984889 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (187816955802990984889 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (22344647806250000000 : Int) * 1 * (187816955802990984889 : Int) = (22344647806250000000 : Int) * 187816955802990984889 * (1 : Int) := rfl
  have hBridge33 : ((q11EdgeS003G016082E0AtanReduced - ((q11EdgeS003G016082E0AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS003G016082E0AtanReduced * ((q11EdgeS003G016082E0AtanIndex : Rat) / (4 : Rat))))) = N3.frac (22344647806250000000) (187816955802990984889) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS003G016082E0AtanRatio = N3.frac (22344647806250000000) (187816955802990984889) := rfl
  have hInt35 : (187816955802990984889 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (187816955802990984889 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (22344647806250000000 : Int) * 187816955802990984889 = (22344647806250000000 : Int) * 187816955802990984889 := rfl
  have hBridge38 : ((q11EdgeS003G016082E0AtanReduced - ((q11EdgeS003G016082E0AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS003G016082E0AtanReduced * ((q11EdgeS003G016082E0AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS003G016082E0AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS003G016082E0AtanDown_exact : rdn q11EdgeS003G016082E0AtanRatio = q11EdgeS003G016082E0AtanDown := by
  have hBridge1 : q11EdgeS003G016082E0AtanRatio = N3.frac (22344647806250000000) (187816955802990984889) := rfl
  have hInt2 : 0 < (187816955802990984889 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : (130809276385 : Int) * 187816955802990984889 ≤ (22344647806250000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 108587614391440453735 rfl
  have hInt4 : (22344647806250000000 : Int) * 1099511627776 < ((130809276385 : Int)+1) * 187816955802990984889 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 79229341411550531153 rfl
  have hBridge5 : (rdn q11EdgeS003G016082E0AtanRatio) = N3.frac (130809276385) 1099511627776 := root129_rdn_cert (130809276385 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS003G016082E0AtanDown = N3.frac (130809276385) (1099511627776) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (130809276385 : Int) * 1099511627776 = (130809276385 : Int) * 1099511627776 := rfl
  have hBridge10 : (rdn q11EdgeS003G016082E0AtanRatio) = q11EdgeS003G016082E0AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS003G016082E0AtanUp_exact : rup q11EdgeS003G016082E0AtanRatio = q11EdgeS003G016082E0AtanUp := by
  have hBridge1 : q11EdgeS003G016082E0AtanRatio = N3.frac (22344647806250000000) (187816955802990984889) := rfl
  have hInt2 : 0 < (187816955802990984889 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : ((130809276386 : Int)-1) * 187816955802990984889 < (22344647806250000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 108587614391440453734 rfl
  have hInt4 : (22344647806250000000 : Int) * 1099511627776 ≤ (130809276386 : Int) * 187816955802990984889 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 79229341411550531154 rfl
  have hBridge5 : (rup q11EdgeS003G016082E0AtanRatio) = N3.frac (130809276386) 1099511627776 := root129_rup_cert (130809276386 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS003G016082E0AtanUp = N3.frac (65404638193) (549755813888) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (130809276386 : Int) * 549755813888 = (65404638193 : Int) * 1099511627776 := rfl
  have hBridge10 : (rup q11EdgeS003G016082E0AtanRatio) = q11EdgeS003G016082E0AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS003G016082E0AtanH0 : Rat := ((1781127325173303940905501022566217683063335667729026648612534422345330400448885713249771729451805128169620048436221800190593 : Rat) / (693 * 2 ^ 400))
def q11EdgeS003G016082E0AtanH1 : Rat := ((489264663884964299708230809267708455292326923055295382128837997119320481861974568710215626591179071 : Rat) / (693 * 2 ^ 320))
def q11EdgeS003G016082E0AtanH2 : Rat := ((1212180825448624856284697134858865406905644320418740139548529277569789445893 : Rat) / (3465 * 2 ^ 240))
def q11EdgeS003G016082E0AtanH3 : Rat := ((143114284973973667990862937346089846081309485508799 : Rat) / (693 * 2 ^ 160))
def q11EdgeS003G016082E0AtanH4 : Rat := ((13144184414665615053753911 : Rat) / (99 * 2 ^ 80))
def q11EdgeS003G016082E0AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS003G016082E0AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS003G016082E0AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS003G016082E0AtanP1 : Rat := ((17111066788367318668225 : Rat) / (1 * 2 ^ 80))
def q11EdgeS003G016082E0AtanP2 : Rat := ((292788606635967065473089299826626587624650625 : Rat) / (1 * 2 ^ 160))
def q11EdgeS003G016082E0AtanP3 : Rat := ((5009925403021039181339376645896100902770745321101605433755913890625 : Rat) / (1 * 2 ^ 240))
def q11EdgeS003G016082E0AtanP4 : Rat := ((85725168175831057528007201585960732757419540637234046694858843970297947812522153312890625 : Rat) / (1 * 2 ^ 320))
def q11EdgeS003G016082E0AtanP5 : Rat := ((1466849078100665807374111823566134587282389366593592330237700413287822286800937981713393135047262756100087890625 : Rat) / (1 * 2 ^ 400))
def q11EdgeS003G016082E0AtanP6 : Rat := ((25099352543835521867101375892071054397360318594815651699674903326864616330021155642141987143018199526224976437156741341289824462890625 : Rat) / (1 * 2 ^ 480))
theorem q11EdgeS003G016082E0AtanH6_exact : hsum (-q11EdgeS003G016082E0AtanDown ^ 2) 6 0 = q11EdgeS003G016082E0AtanH6 := by
  have hBridge1 : q11EdgeS003G016082E0AtanDown = N3.frac (130809276385) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (130809276385 : Int) * (130809276385 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (17111066788367318668225 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS003G016082E0AtanDown * q11EdgeS003G016082E0AtanDown) = N3.frac (17111066788367318668225) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G016082E0AtanDown ^ 2) = (q11EdgeS003G016082E0AtanDown * q11EdgeS003G016082E0AtanDown) := pow_two q11EdgeS003G016082E0AtanDown
  have hBridge8 : (q11EdgeS003G016082E0AtanDown ^ 2) = N3.frac (17111066788367318668225) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G016082E0AtanDown ^ 2)) = N3.frac (-17111066788367318668225) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (17111066788367318668225) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G016082E0AtanH6 = N3.frac (0) (1) := rfl
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge15 : (0 : Rat) = q11EdgeS003G016082E0AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS003G016082E0AtanH5_exact : hsum (-q11EdgeS003G016082E0AtanDown ^ 2) 5 1 = q11EdgeS003G016082E0AtanH5 := by
  have hBridge1 : q11EdgeS003G016082E0AtanDown = N3.frac (130809276385) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (130809276385 : Int) * (130809276385 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (17111066788367318668225 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS003G016082E0AtanDown * q11EdgeS003G016082E0AtanDown) = N3.frac (17111066788367318668225) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G016082E0AtanDown ^ 2) = (q11EdgeS003G016082E0AtanDown * q11EdgeS003G016082E0AtanDown) := pow_two q11EdgeS003G016082E0AtanDown
  have hBridge8 : (q11EdgeS003G016082E0AtanDown ^ 2) = N3.frac (17111066788367318668225) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G016082E0AtanDown ^ 2)) = N3.frac (-17111066788367318668225) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (17111066788367318668225) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G016082E0AtanH5 = N3.frac (1) (11) := rfl
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G016082E0AtanH6 = N3.frac (0) (1) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (-17111066788367318668225 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS003G016082E0AtanDown ^ 2)) * q11EdgeS003G016082E0AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS003G016082E0AtanDown ^ 2)) * q11EdgeS003G016082E0AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS003G016082E0AtanDown ^ 2)) * q11EdgeS003G016082E0AtanH6)) = q11EdgeS003G016082E0AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G016082E0AtanDown ^ 2) 5 0 q11EdgeS003G016082E0AtanH6 q11EdgeS003G016082E0AtanH5 q11EdgeS003G016082E0AtanH6_exact hBridge33
private theorem root158SharedFracBridge_7e2ed64849c261b5 : q11EdgeS003G016082E0AtanH4 = N3.frac (13144184414665615053753911) (((99 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS003G016082E0AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G016082E0AtanH4_exact : hsum (-q11EdgeS003G016082E0AtanDown ^ 2) 4 2 = q11EdgeS003G016082E0AtanH4 := by
  have hBridge1 : q11EdgeS003G016082E0AtanDown = N3.frac (130809276385) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (130809276385 : Int) * (130809276385 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (17111066788367318668225 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS003G016082E0AtanDown * q11EdgeS003G016082E0AtanDown) = N3.frac (17111066788367318668225) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G016082E0AtanDown ^ 2) = (q11EdgeS003G016082E0AtanDown * q11EdgeS003G016082E0AtanDown) := pow_two q11EdgeS003G016082E0AtanDown
  have hBridge8 : (q11EdgeS003G016082E0AtanDown ^ 2) = N3.frac (17111066788367318668225) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G016082E0AtanDown ^ 2)) = N3.frac (-17111066788367318668225) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (17111066788367318668225) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G016082E0AtanH4 = N3.frac (13144184414665615053753911) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_7e2ed64849c261b5
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G016082E0AtanH5 = N3.frac (1) (11) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-17111066788367318668225 : Int) * (1 : Int) * (((11 * 2 ^ 80 : Nat) : Int) : Int) = (-17111066788367318668225 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS003G016082E0AtanDown ^ 2)) * q11EdgeS003G016082E0AtanH5) = N3.frac (-17111066788367318668225) (((11 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 80 : Nat) : Int) + (-17111066788367318668225 : Int) * 9) * (((99 * 2 ^ 80 : Nat) : Int) : Int) = (13144184414665615053753911 : Int) * 9 * ((11 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS003G016082E0AtanDown ^ 2)) * q11EdgeS003G016082E0AtanH5)) = N3.frac (13144184414665615053753911) (((99 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (13144184414665615053753911 : Int) * ((99 * 2 ^ 80 : Nat) : Int) = (13144184414665615053753911 : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS003G016082E0AtanDown ^ 2)) * q11EdgeS003G016082E0AtanH5)) = q11EdgeS003G016082E0AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G016082E0AtanDown ^ 2) 4 1 q11EdgeS003G016082E0AtanH5 q11EdgeS003G016082E0AtanH4 q11EdgeS003G016082E0AtanH5_exact hBridge33
private theorem root158SharedFracBridge_e470e7dabe07266d : q11EdgeS003G016082E0AtanH3 = N3.frac (143114284973973667990862937346089846081309485508799) (((693 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS003G016082E0AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G016082E0AtanH3_exact : hsum (-q11EdgeS003G016082E0AtanDown ^ 2) 3 3 = q11EdgeS003G016082E0AtanH3 := by
  have hBridge1 : q11EdgeS003G016082E0AtanDown = N3.frac (130809276385) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (130809276385 : Int) * (130809276385 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (17111066788367318668225 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS003G016082E0AtanDown * q11EdgeS003G016082E0AtanDown) = N3.frac (17111066788367318668225) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G016082E0AtanDown ^ 2) = (q11EdgeS003G016082E0AtanDown * q11EdgeS003G016082E0AtanDown) := pow_two q11EdgeS003G016082E0AtanDown
  have hBridge8 : (q11EdgeS003G016082E0AtanDown ^ 2) = N3.frac (17111066788367318668225) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G016082E0AtanDown ^ 2)) = N3.frac (-17111066788367318668225) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (17111066788367318668225) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G016082E0AtanH3 = N3.frac (143114284973973667990862937346089846081309485508799) (((693 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_e470e7dabe07266d
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G016082E0AtanH4 = N3.frac (13144184414665615053753911) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_7e2ed64849c261b5
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((99 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt23 : (-17111066788367318668225 : Int) * (13144184414665615053753911 : Int) * (((99 * 2 ^ 160 : Nat) : Int) : Int) = (-224911017397960130185980156117453266375405177975 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS003G016082E0AtanDown ^ 2)) * q11EdgeS003G016082E0AtanH4) = N3.frac (-224911017397960130185980156117453266375405177975) (((99 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((99 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt27 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt28 : ((1 : Int) * ((99 * 2 ^ 160 : Nat) : Int) + (-224911017397960130185980156117453266375405177975 : Int) * 7) * (((693 * 2 ^ 160 : Nat) : Int) : Int) = (143114284973973667990862937346089846081309485508799 : Int) * 7 * ((99 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS003G016082E0AtanDown ^ 2)) * q11EdgeS003G016082E0AtanH4)) = N3.frac (143114284973973667990862937346089846081309485508799) (((693 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt31 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt32 : (143114284973973667990862937346089846081309485508799 : Int) * ((693 * 2 ^ 160 : Nat) : Int) = (143114284973973667990862937346089846081309485508799 : Int) * ((693 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS003G016082E0AtanDown ^ 2)) * q11EdgeS003G016082E0AtanH4)) = q11EdgeS003G016082E0AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G016082E0AtanDown ^ 2) 3 2 q11EdgeS003G016082E0AtanH4 q11EdgeS003G016082E0AtanH3 q11EdgeS003G016082E0AtanH4_exact hBridge33
private theorem root158SharedFracBridge_7ae4da39bd306be4 : q11EdgeS003G016082E0AtanH2 = N3.frac (1212180825448624856284697134858865406905644320418740139548529277569789445893) (((3465 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS003G016082E0AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G016082E0AtanH2_exact : hsum (-q11EdgeS003G016082E0AtanDown ^ 2) 2 4 = q11EdgeS003G016082E0AtanH2 := by
  have hBridge1 : q11EdgeS003G016082E0AtanDown = N3.frac (130809276385) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (130809276385 : Int) * (130809276385 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (17111066788367318668225 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS003G016082E0AtanDown * q11EdgeS003G016082E0AtanDown) = N3.frac (17111066788367318668225) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G016082E0AtanDown ^ 2) = (q11EdgeS003G016082E0AtanDown * q11EdgeS003G016082E0AtanDown) := pow_two q11EdgeS003G016082E0AtanDown
  have hBridge8 : (q11EdgeS003G016082E0AtanDown ^ 2) = N3.frac (17111066788367318668225) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G016082E0AtanDown ^ 2)) = N3.frac (-17111066788367318668225) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (17111066788367318668225) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G016082E0AtanH2 = N3.frac (1212180825448624856284697134858865406905644320418740139548529277569789445893) (((3465 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_7ae4da39bd306be4
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G016082E0AtanH3 = N3.frac (143114284973973667990862937346089846081309485508799) (((693 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_e470e7dabe07266d
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt22 : (((693 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt23 : (-17111066788367318668225 : Int) * (143114284973973667990862937346089846081309485508799 : Int) * (((693 * 2 ^ 240 : Nat) : Int) : Int) = (-2448838088559096823305606631195424912560404023212759685948763985199211775 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((693 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS003G016082E0AtanDown ^ 2)) * q11EdgeS003G016082E0AtanH3) = N3.frac (-2448838088559096823305606631195424912560404023212759685948763985199211775) (((693 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((693 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt27 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((693 * 2 ^ 240 : Nat) : Int) + (-2448838088559096823305606631195424912560404023212759685948763985199211775 : Int) * 5) * (((3465 * 2 ^ 240 : Nat) : Int) : Int) = (1212180825448624856284697134858865406905644320418740139548529277569789445893 : Int) * 5 * ((693 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS003G016082E0AtanDown ^ 2)) * q11EdgeS003G016082E0AtanH3)) = N3.frac (1212180825448624856284697134858865406905644320418740139548529277569789445893) (((3465 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (1212180825448624856284697134858865406905644320418740139548529277569789445893 : Int) * ((3465 * 2 ^ 240 : Nat) : Int) = (1212180825448624856284697134858865406905644320418740139548529277569789445893 : Int) * ((3465 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS003G016082E0AtanDown ^ 2)) * q11EdgeS003G016082E0AtanH3)) = q11EdgeS003G016082E0AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G016082E0AtanDown ^ 2) 2 3 q11EdgeS003G016082E0AtanH3 q11EdgeS003G016082E0AtanH2 q11EdgeS003G016082E0AtanH3_exact hBridge33
private theorem root158SharedFracBridge_450b704c1efc461b : q11EdgeS003G016082E0AtanH1 = N3.frac (489264663884964299708230809267708455292326923055295382128837997119320481861974568710215626591179071) (((693 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS003G016082E0AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G016082E0AtanH1_exact : hsum (-q11EdgeS003G016082E0AtanDown ^ 2) 1 5 = q11EdgeS003G016082E0AtanH1 := by
  have hBridge1 : q11EdgeS003G016082E0AtanDown = N3.frac (130809276385) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (130809276385 : Int) * (130809276385 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (17111066788367318668225 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS003G016082E0AtanDown * q11EdgeS003G016082E0AtanDown) = N3.frac (17111066788367318668225) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G016082E0AtanDown ^ 2) = (q11EdgeS003G016082E0AtanDown * q11EdgeS003G016082E0AtanDown) := pow_two q11EdgeS003G016082E0AtanDown
  have hBridge8 : (q11EdgeS003G016082E0AtanDown ^ 2) = N3.frac (17111066788367318668225) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G016082E0AtanDown ^ 2)) = N3.frac (-17111066788367318668225) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (17111066788367318668225) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G016082E0AtanH1 = N3.frac (489264663884964299708230809267708455292326923055295382128837997119320481861974568710215626591179071) (((693 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_450b704c1efc461b
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G016082E0AtanH2 = N3.frac (1212180825448624856284697134858865406905644320418740139548529277569789445893) (((3465 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_7ae4da39bd306be4
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((693 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt23 : (-17111066788367318668225 : Int) * (1212180825448624856284697134858865406905644320418740139548529277569789445893 : Int) * (((693 * 2 ^ 320 : Nat) : Int) : Int) = (-4148341412765929325019204857458083180897821609091407728928614287612274793353398345088615491169985 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((3465 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS003G016082E0AtanDown ^ 2)) * q11EdgeS003G016082E0AtanH2) = N3.frac (-4148341412765929325019204857458083180897821609091407728928614287612274793353398345088615491169985) (((693 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((693 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt27 : (((693 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt28 : ((1 : Int) * ((693 * 2 ^ 320 : Nat) : Int) + (-4148341412765929325019204857458083180897821609091407728928614287612274793353398345088615491169985 : Int) * 3) * (((693 * 2 ^ 320 : Nat) : Int) : Int) = (489264663884964299708230809267708455292326923055295382128837997119320481861974568710215626591179071 : Int) * 3 * ((693 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS003G016082E0AtanDown ^ 2)) * q11EdgeS003G016082E0AtanH2)) = N3.frac (489264663884964299708230809267708455292326923055295382128837997119320481861974568710215626591179071) (((693 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((693 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt31 : (((693 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt32 : (489264663884964299708230809267708455292326923055295382128837997119320481861974568710215626591179071 : Int) * ((693 * 2 ^ 320 : Nat) : Int) = (489264663884964299708230809267708455292326923055295382128837997119320481861974568710215626591179071 : Int) * ((693 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS003G016082E0AtanDown ^ 2)) * q11EdgeS003G016082E0AtanH2)) = q11EdgeS003G016082E0AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G016082E0AtanDown ^ 2) 1 4 q11EdgeS003G016082E0AtanH2 q11EdgeS003G016082E0AtanH1 q11EdgeS003G016082E0AtanH2_exact hBridge33
private theorem root158SharedFracBridge_6d01aa6ba4e51ce9 : q11EdgeS003G016082E0AtanH0 = N3.frac (1781127325173303940905501022566217683063335667729026648612534422345330400448885713249771729451805128169620048436221800190593) (((693 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS003G016082E0AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G016082E0AtanH0_exact : hsum (-q11EdgeS003G016082E0AtanDown ^ 2) 0 6 = q11EdgeS003G016082E0AtanH0 := by
  have hBridge1 : q11EdgeS003G016082E0AtanDown = N3.frac (130809276385) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (130809276385 : Int) * (130809276385 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (17111066788367318668225 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS003G016082E0AtanDown * q11EdgeS003G016082E0AtanDown) = N3.frac (17111066788367318668225) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G016082E0AtanDown ^ 2) = (q11EdgeS003G016082E0AtanDown * q11EdgeS003G016082E0AtanDown) := pow_two q11EdgeS003G016082E0AtanDown
  have hBridge8 : (q11EdgeS003G016082E0AtanDown ^ 2) = N3.frac (17111066788367318668225) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G016082E0AtanDown ^ 2)) = N3.frac (-17111066788367318668225) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (17111066788367318668225) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G016082E0AtanH0 = N3.frac (1781127325173303940905501022566217683063335667729026648612534422345330400448885713249771729451805128169620048436221800190593) (((693 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_6d01aa6ba4e51ce9
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G016082E0AtanH1 = N3.frac (489264663884964299708230809267708455292326923055295382128837997119320481861974568710215626591179071) (((693 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_450b704c1efc461b
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((693 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt22 : (((693 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt23 : (-17111066788367318668225 : Int) * (489264663884964299708230809267708455292326923055295382128837997119320481861974568710215626591179071 : Int) * (((693 * 2 ^ 400 : Nat) : Int) : Int) = (-8371840340923711726050963631869545847150446701625245779112511737338401608785234628572500371330389015460849740892212718975 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((693 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS003G016082E0AtanDown ^ 2)) * q11EdgeS003G016082E0AtanH1) = N3.frac (-8371840340923711726050963631869545847150446701625245779112511737338401608785234628572500371330389015460849740892212718975) (((693 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((693 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt27 : (((693 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt28 : ((1 : Int) * ((693 * 2 ^ 400 : Nat) : Int) + (-8371840340923711726050963631869545847150446701625245779112511737338401608785234628572500371330389015460849740892212718975 : Int) * 1) * (((693 * 2 ^ 400 : Nat) : Int) : Int) = (1781127325173303940905501022566217683063335667729026648612534422345330400448885713249771729451805128169620048436221800190593 : Int) * 1 * ((693 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS003G016082E0AtanDown ^ 2)) * q11EdgeS003G016082E0AtanH1)) = N3.frac (1781127325173303940905501022566217683063335667729026648612534422345330400448885713249771729451805128169620048436221800190593) (((693 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((693 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt31 : (((693 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt32 : (1781127325173303940905501022566217683063335667729026648612534422345330400448885713249771729451805128169620048436221800190593 : Int) * ((693 * 2 ^ 400 : Nat) : Int) = (1781127325173303940905501022566217683063335667729026648612534422345330400448885713249771729451805128169620048436221800190593 : Int) * ((693 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS003G016082E0AtanDown ^ 2)) * q11EdgeS003G016082E0AtanH1)) = q11EdgeS003G016082E0AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G016082E0AtanDown ^ 2) 0 5 q11EdgeS003G016082E0AtanH1 q11EdgeS003G016082E0AtanH0 q11EdgeS003G016082E0AtanH1_exact hBridge33
theorem q11EdgeS003G016082E0AtanP0_exact : (q11EdgeS003G016082E0AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS003G016082E0AtanP0 := by
  have hBridge1 : q11EdgeS003G016082E0AtanP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS003G016082E0AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_01e1c8b91b85f560 : q11EdgeS003G016082E0AtanP1 = N3.frac (17111066788367318668225) (((1 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS003G016082E0AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G016082E0AtanP1_exact : (q11EdgeS003G016082E0AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS003G016082E0AtanP1 := by
  have hBridge1 : q11EdgeS003G016082E0AtanP1 = N3.frac (17111066788367318668225) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_01e1c8b91b85f560
  have hBridge2 : q11EdgeS003G016082E0AtanP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS003G016082E0AtanDown = N3.frac (130809276385) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (130809276385 : Int) * (130809276385 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (17111066788367318668225 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS003G016082E0AtanDown * q11EdgeS003G016082E0AtanDown) = N3.frac (17111066788367318668225) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G016082E0AtanDown ^ 2) = (q11EdgeS003G016082E0AtanDown * q11EdgeS003G016082E0AtanDown) := pow_two q11EdgeS003G016082E0AtanDown
  have hBridge10 : (q11EdgeS003G016082E0AtanDown ^ 2) = N3.frac (17111066788367318668225) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (17111066788367318668225 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (17111066788367318668225 : Int) * 1 * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G016082E0AtanP0 * (q11EdgeS003G016082E0AtanDown ^ 2)) = N3.frac (17111066788367318668225) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (17111066788367318668225 : Int) * ((1 * 2 ^ 80 : Nat) : Int) = (17111066788367318668225 : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G016082E0AtanP0 * (q11EdgeS003G016082E0AtanDown ^ 2)) = q11EdgeS003G016082E0AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G016082E0AtanDown ^ 2) 0 q11EdgeS003G016082E0AtanP0 q11EdgeS003G016082E0AtanP1 q11EdgeS003G016082E0AtanP0_exact hBridge19
private theorem root158SharedFracBridge_f0f724fe5db985d3 : q11EdgeS003G016082E0AtanP2 = N3.frac (292788606635967065473089299826626587624650625) (((1 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS003G016082E0AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G016082E0AtanP2_exact : (q11EdgeS003G016082E0AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS003G016082E0AtanP2 := by
  have hBridge1 : q11EdgeS003G016082E0AtanP2 = N3.frac (292788606635967065473089299826626587624650625) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_f0f724fe5db985d3
  have hBridge2 : q11EdgeS003G016082E0AtanP1 = N3.frac (17111066788367318668225) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_01e1c8b91b85f560
  have hBridge3 : q11EdgeS003G016082E0AtanDown = N3.frac (130809276385) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (130809276385 : Int) * (130809276385 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (17111066788367318668225 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS003G016082E0AtanDown * q11EdgeS003G016082E0AtanDown) = N3.frac (17111066788367318668225) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G016082E0AtanDown ^ 2) = (q11EdgeS003G016082E0AtanDown * q11EdgeS003G016082E0AtanDown) := pow_two q11EdgeS003G016082E0AtanDown
  have hBridge10 : (q11EdgeS003G016082E0AtanDown ^ 2) = N3.frac (17111066788367318668225) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (17111066788367318668225 : Int) * (17111066788367318668225 : Int) * (((1 * 2 ^ 160 : Nat) : Int) : Int) = (292788606635967065473089299826626587624650625 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G016082E0AtanP1 * (q11EdgeS003G016082E0AtanDown ^ 2)) = N3.frac (292788606635967065473089299826626587624650625) (((1 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (292788606635967065473089299826626587624650625 : Int) * ((1 * 2 ^ 160 : Nat) : Int) = (292788606635967065473089299826626587624650625 : Int) * ((1 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G016082E0AtanP1 * (q11EdgeS003G016082E0AtanDown ^ 2)) = q11EdgeS003G016082E0AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G016082E0AtanDown ^ 2) 1 q11EdgeS003G016082E0AtanP1 q11EdgeS003G016082E0AtanP2 q11EdgeS003G016082E0AtanP1_exact hBridge19
private theorem root158SharedFracBridge_706f58fab5eb5a01 : q11EdgeS003G016082E0AtanP3 = N3.frac (5009925403021039181339376645896100902770745321101605433755913890625) (((1 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS003G016082E0AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G016082E0AtanP3_exact : (q11EdgeS003G016082E0AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS003G016082E0AtanP3 := by
  have hBridge1 : q11EdgeS003G016082E0AtanP3 = N3.frac (5009925403021039181339376645896100902770745321101605433755913890625) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_706f58fab5eb5a01
  have hBridge2 : q11EdgeS003G016082E0AtanP2 = N3.frac (292788606635967065473089299826626587624650625) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_f0f724fe5db985d3
  have hBridge3 : q11EdgeS003G016082E0AtanDown = N3.frac (130809276385) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (130809276385 : Int) * (130809276385 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (17111066788367318668225 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS003G016082E0AtanDown * q11EdgeS003G016082E0AtanDown) = N3.frac (17111066788367318668225) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G016082E0AtanDown ^ 2) = (q11EdgeS003G016082E0AtanDown * q11EdgeS003G016082E0AtanDown) := pow_two q11EdgeS003G016082E0AtanDown
  have hBridge10 : (q11EdgeS003G016082E0AtanDown ^ 2) = N3.frac (17111066788367318668225) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (292788606635967065473089299826626587624650625 : Int) * (17111066788367318668225 : Int) * (((1 * 2 ^ 240 : Nat) : Int) : Int) = (5009925403021039181339376645896100902770745321101605433755913890625 : Int) * ((1 * 2 ^ 160 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G016082E0AtanP2 * (q11EdgeS003G016082E0AtanDown ^ 2)) = N3.frac (5009925403021039181339376645896100902770745321101605433755913890625) (((1 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (5009925403021039181339376645896100902770745321101605433755913890625 : Int) * ((1 * 2 ^ 240 : Nat) : Int) = (5009925403021039181339376645896100902770745321101605433755913890625 : Int) * ((1 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G016082E0AtanP2 * (q11EdgeS003G016082E0AtanDown ^ 2)) = q11EdgeS003G016082E0AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G016082E0AtanDown ^ 2) 2 q11EdgeS003G016082E0AtanP2 q11EdgeS003G016082E0AtanP3 q11EdgeS003G016082E0AtanP2_exact hBridge19
private theorem root158SharedFracBridge_7a869fb723441671 : q11EdgeS003G016082E0AtanP4 = N3.frac (85725168175831057528007201585960732757419540637234046694858843970297947812522153312890625) (((1 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS003G016082E0AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G016082E0AtanP4_exact : (q11EdgeS003G016082E0AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS003G016082E0AtanP4 := by
  have hBridge1 : q11EdgeS003G016082E0AtanP4 = N3.frac (85725168175831057528007201585960732757419540637234046694858843970297947812522153312890625) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_7a869fb723441671
  have hBridge2 : q11EdgeS003G016082E0AtanP3 = N3.frac (5009925403021039181339376645896100902770745321101605433755913890625) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_706f58fab5eb5a01
  have hBridge3 : q11EdgeS003G016082E0AtanDown = N3.frac (130809276385) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (130809276385 : Int) * (130809276385 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (17111066788367318668225 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS003G016082E0AtanDown * q11EdgeS003G016082E0AtanDown) = N3.frac (17111066788367318668225) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G016082E0AtanDown ^ 2) = (q11EdgeS003G016082E0AtanDown * q11EdgeS003G016082E0AtanDown) := pow_two q11EdgeS003G016082E0AtanDown
  have hBridge10 : (q11EdgeS003G016082E0AtanDown ^ 2) = N3.frac (17111066788367318668225) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (5009925403021039181339376645896100902770745321101605433755913890625 : Int) * (17111066788367318668225 : Int) * (((1 * 2 ^ 320 : Nat) : Int) : Int) = (85725168175831057528007201585960732757419540637234046694858843970297947812522153312890625 : Int) * ((1 * 2 ^ 240 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G016082E0AtanP3 * (q11EdgeS003G016082E0AtanDown ^ 2)) = N3.frac (85725168175831057528007201585960732757419540637234046694858843970297947812522153312890625) (((1 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (85725168175831057528007201585960732757419540637234046694858843970297947812522153312890625 : Int) * ((1 * 2 ^ 320 : Nat) : Int) = (85725168175831057528007201585960732757419540637234046694858843970297947812522153312890625 : Int) * ((1 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G016082E0AtanP3 * (q11EdgeS003G016082E0AtanDown ^ 2)) = q11EdgeS003G016082E0AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G016082E0AtanDown ^ 2) 3 q11EdgeS003G016082E0AtanP3 q11EdgeS003G016082E0AtanP4 q11EdgeS003G016082E0AtanP3_exact hBridge19
private theorem root158SharedFracBridge_d4bc2ecaf49e8761 : q11EdgeS003G016082E0AtanP5 = N3.frac (1466849078100665807374111823566134587282389366593592330237700413287822286800937981713393135047262756100087890625) (((1 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS003G016082E0AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G016082E0AtanP5_exact : (q11EdgeS003G016082E0AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS003G016082E0AtanP5 := by
  have hBridge1 : q11EdgeS003G016082E0AtanP5 = N3.frac (1466849078100665807374111823566134587282389366593592330237700413287822286800937981713393135047262756100087890625) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_d4bc2ecaf49e8761
  have hBridge2 : q11EdgeS003G016082E0AtanP4 = N3.frac (85725168175831057528007201585960732757419540637234046694858843970297947812522153312890625) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_7a869fb723441671
  have hBridge3 : q11EdgeS003G016082E0AtanDown = N3.frac (130809276385) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (130809276385 : Int) * (130809276385 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (17111066788367318668225 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS003G016082E0AtanDown * q11EdgeS003G016082E0AtanDown) = N3.frac (17111066788367318668225) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G016082E0AtanDown ^ 2) = (q11EdgeS003G016082E0AtanDown * q11EdgeS003G016082E0AtanDown) := pow_two q11EdgeS003G016082E0AtanDown
  have hBridge10 : (q11EdgeS003G016082E0AtanDown ^ 2) = N3.frac (17111066788367318668225) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (85725168175831057528007201585960732757419540637234046694858843970297947812522153312890625 : Int) * (17111066788367318668225 : Int) * (((1 * 2 ^ 400 : Nat) : Int) : Int) = (1466849078100665807374111823566134587282389366593592330237700413287822286800937981713393135047262756100087890625 : Int) * ((1 * 2 ^ 320 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G016082E0AtanP4 * (q11EdgeS003G016082E0AtanDown ^ 2)) = N3.frac (1466849078100665807374111823566134587282389366593592330237700413287822286800937981713393135047262756100087890625) (((1 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (1466849078100665807374111823566134587282389366593592330237700413287822286800937981713393135047262756100087890625 : Int) * ((1 * 2 ^ 400 : Nat) : Int) = (1466849078100665807374111823566134587282389366593592330237700413287822286800937981713393135047262756100087890625 : Int) * ((1 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G016082E0AtanP4 * (q11EdgeS003G016082E0AtanDown ^ 2)) = q11EdgeS003G016082E0AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G016082E0AtanDown ^ 2) 4 q11EdgeS003G016082E0AtanP4 q11EdgeS003G016082E0AtanP5 q11EdgeS003G016082E0AtanP4_exact hBridge19
private theorem root158SharedFracBridge_7f47fa52cab2394c : q11EdgeS003G016082E0AtanP6 = N3.frac (25099352543835521867101375892071054397360318594815651699674903326864616330021155642141987143018199526224976437156741341289824462890625) (((1 * 2 ^ 480 : Nat) : Int)) := by simp only [q11EdgeS003G016082E0AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G016082E0AtanP6_exact : (q11EdgeS003G016082E0AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS003G016082E0AtanP6 := by
  have hBridge1 : q11EdgeS003G016082E0AtanP6 = N3.frac (25099352543835521867101375892071054397360318594815651699674903326864616330021155642141987143018199526224976437156741341289824462890625) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_7f47fa52cab2394c
  have hBridge2 : q11EdgeS003G016082E0AtanP5 = N3.frac (1466849078100665807374111823566134587282389366593592330237700413287822286800937981713393135047262756100087890625) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_d4bc2ecaf49e8761
  have hBridge3 : q11EdgeS003G016082E0AtanDown = N3.frac (130809276385) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (130809276385 : Int) * (130809276385 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (17111066788367318668225 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS003G016082E0AtanDown * q11EdgeS003G016082E0AtanDown) = N3.frac (17111066788367318668225) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G016082E0AtanDown ^ 2) = (q11EdgeS003G016082E0AtanDown * q11EdgeS003G016082E0AtanDown) := pow_two q11EdgeS003G016082E0AtanDown
  have hBridge10 : (q11EdgeS003G016082E0AtanDown ^ 2) = N3.frac (17111066788367318668225) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1466849078100665807374111823566134587282389366593592330237700413287822286800937981713393135047262756100087890625 : Int) * (17111066788367318668225 : Int) * (((1 * 2 ^ 480 : Nat) : Int) : Int) = (25099352543835521867101375892071054397360318594815651699674903326864616330021155642141987143018199526224976437156741341289824462890625 : Int) * ((1 * 2 ^ 400 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G016082E0AtanP5 * (q11EdgeS003G016082E0AtanDown ^ 2)) = N3.frac (25099352543835521867101375892071054397360318594815651699674903326864616330021155642141987143018199526224976437156741341289824462890625) (((1 * 2 ^ 480 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (25099352543835521867101375892071054397360318594815651699674903326864616330021155642141987143018199526224976437156741341289824462890625 : Int) * ((1 * 2 ^ 480 : Nat) : Int) = (25099352543835521867101375892071054397360318594815651699674903326864616330021155642141987143018199526224976437156741341289824462890625 : Int) * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G016082E0AtanP5 * (q11EdgeS003G016082E0AtanDown ^ 2)) = q11EdgeS003G016082E0AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G016082E0AtanDown ^ 2) 5 q11EdgeS003G016082E0AtanP5 q11EdgeS003G016082E0AtanP6 q11EdgeS003G016082E0AtanP5_exact hBridge19
def q11EdgeS003G016082E0AtanSeries : QI := ⟨((3661647346727514810895384308048968165854550204105804624978238614011171599731011342388098794514597346380832102858019877140213761174159667153485265553427514532715 : Rat) / (9009 * 2 ^ 520)), ((3661647346760189197792752793242026579211138101454119373929395580149332788629566053959011203291969198005882501306485458014549507623511486423508363718879324134549 : Rat) / (9009 * 2 ^ 520))⟩
def q11EdgeS003G016082E0AtanShifted : QI := ⟨((3661647346727514810895384308048968165854550204105804624978238614011171599731011342388098794514597346380832102858019877140213761174159667153485265553427514532715 : Rat) / (9009 * 2 ^ 520)), ((3661647346760189197792752793242026579211138101454119373929395580149332788629566053959011203291969198005882501306485458014549507623511486423508363718879324134549 : Rat) / (9009 * 2 ^ 520))⟩
def q11EdgeS003G016082E0AtanPositive : QI := ⟨((4283072692657871137608901816427531197122129038157353236274536409549407922888106287595027158464312072843466260689598479712872649387006435100907337750779815979561680449114749307 : Rat) / (859165191650390625 * 2 ^ 520)), ((4283072692660987209982480926620149573917160371899077768181342194030994263313754167656216696001452495670136025013334974834715215173622421628842764285449256030841005796269999749 : Rat) / (859165191650390625 * 2 ^ 520))⟩
def q11EdgeS003G016082E0AtanValue : QI := ⟨((1596911516759 : Rat) / 1099511627776), ((798455758381 : Rat) / 549755813888)⟩
private theorem root158SharedFracBridge_2a1e5666f577f0b8 : q11EdgeS003G016082E0AtanSeries.lo = N3.frac (3661647346727514810895384308048968165854550204105804624978238614011171599731011342388098794514597346380832102858019877140213761174159667153485265553427514532715) (((9009 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS003G016082E0AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_ef9e381fe850c889 : q11EdgeS003G016082E0AtanSeries.hi = N3.frac (3661647346760189197792752793242026579211138101454119373929395580149332788629566053959011203291969198005882501306485458014549507623511486423508363718879324134549) (((9009 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS003G016082E0AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G016082E0AtanSeries_exact : atser q11EdgeS003G016082E0AtanRatio = q11EdgeS003G016082E0AtanSeries := by
  refine q11Atser082_exact q11EdgeS003G016082E0AtanRatio q11EdgeS003G016082E0AtanDown q11EdgeS003G016082E0AtanUp q11EdgeS003G016082E0AtanH0 q11EdgeS003G016082E0AtanP6 q11EdgeS003G016082E0AtanSeries
    q11EdgeS003G016082E0AtanDown_exact q11EdgeS003G016082E0AtanUp_exact q11EdgeS003G016082E0AtanH0_exact q11EdgeS003G016082E0AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G016082E0AtanDown = N3.frac (130809276385) (1099511627776) := rfl
  have hBridge5 : q11EdgeS003G016082E0AtanUp = N3.frac (65404638193) (549755813888) := rfl
  have hBridge6 : q11EdgeS003G016082E0AtanH0 = N3.frac (1781127325173303940905501022566217683063335667729026648612534422345330400448885713249771729451805128169620048436221800190593) (((693 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_6d01aa6ba4e51ce9
  have hBridge7 : q11EdgeS003G016082E0AtanP6 = N3.frac (25099352543835521867101375892071054397360318594815651699674903326864616330021155642141987143018199526224976437156741341289824462890625) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_7f47fa52cab2394c
  have hInt8 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt9 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt10 : (0 : Int) * 1099511627776 ≤ (130809276385 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 130809276385 rfl
  have hBridge11 : (0 : Rat) ≤ q11EdgeS003G016082E0AtanDown := by simpa only [hBridge1, hBridge4] using N3.le hInt8 hInt9 hInt10
  have hInt12 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((693 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt14 : (((693 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt15 : (130809276385 : Int) * (1781127325173303940905501022566217683063335667729026648612534422345330400448885713249771729451805128169620048436221800190593 : Int) * (((693 * 2 ^ 440 : Nat) : Int) : Int) = (232987976555470483229517390427764490867906208819994772165387292027896644266461019329767246696020621547900178076330824506293525414046305 : Int) * 1099511627776 * ((693 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS003G016082E0AtanDown * q11EdgeS003G016082E0AtanH0) = N3.frac (232987976555470483229517390427764490867906208819994772165387292027896644266461019329767246696020621547900178076330824506293525414046305) (((693 * 2 ^ 440 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hInt17 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt19 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (130809276385 : Int) * (25099352543835521867101375892071054397360318594815651699674903326864616330021155642141987143018199526224976437156741341289824462890625 : Int) * (((1 * 2 ^ 520 : Nat) : Int) : Int) = (3283228143991133607894375117879698484722675529500895411306669443931989592990721721290053349604184184911038998458148761678736260554393941650390625 : Int) * 1099511627776 * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge21 : (q11EdgeS003G016082E0AtanDown * q11EdgeS003G016082E0AtanP6) = N3.frac (3283228143991133607894375117879698484722675529500895411306669443931989592990721721290053349604184184911038998458148761678736260554393941650390625) (((1 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt23 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt26 : (13 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (3283228143991133607894375117879698484722675529500895411306669443931989592990721721290053349604184184911038998458148761678736260554393941650390625 : Int) * 1 * (((13 * 2 ^ 520 : Nat) : Int) : Int) = (3283228143991133607894375117879698484722675529500895411306669443931989592990721721290053349604184184911038998458148761678736260554393941650390625 : Int) * ((1 * 2 ^ 520 : Nat) : Int) * (13 : Int) := rfl
  have hBridge28 : ((q11EdgeS003G016082E0AtanDown * q11EdgeS003G016082E0AtanP6) / (13 : Rat)) = N3.frac (3283228143991133607894375117879698484722675529500895411306669443931989592990721721290053349604184184911038998458148761678736260554393941650390625) (((13 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge21 hBridge22).trans (N3.div hInt23 hInt26 hInt24 hInt25 hInt27)
  have hInt29 : (((693 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt30 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt31 : (((9009 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt32 : ((232987976555470483229517390427764490867906208819994772165387292027896644266461019329767246696020621547900178076330824506293525414046305 : Int) * ((13 * 2 ^ 520 : Nat) : Int) - (3283228143991133607894375117879698484722675529500895411306669443931989592990721721290053349604184184911038998458148761678736260554393941650390625 : Int) * ((693 * 2 ^ 440 : Nat) : Int)) * (((9009 * 2 ^ 520 : Nat) : Int) : Int) = (3661647346727514810895384308048968165854550204105804624978238614011171599731011342388098794514597346380832102858019877140213761174159667153485265553427514532715 : Int) * ((693 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge33 : ((q11EdgeS003G016082E0AtanDown * q11EdgeS003G016082E0AtanH0) - ((q11EdgeS003G016082E0AtanDown * q11EdgeS003G016082E0AtanP6) / (13 : Rat))) = N3.frac (3661647346727514810895384308048968165854550204105804624978238614011171599731011342388098794514597346380832102858019877140213761174159667153485265553427514532715) (((9009 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge28).trans (N3.sub hInt29 hInt30 hInt31 hInt32)
  have hInt34 : (((693 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt35 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt36 : (((9009 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt37 : ((232987976555470483229517390427764490867906208819994772165387292027896644266461019329767246696020621547900178076330824506293525414046305 : Int) * ((13 * 2 ^ 520 : Nat) : Int) + (3283228143991133607894375117879698484722675529500895411306669443931989592990721721290053349604184184911038998458148761678736260554393941650390625 : Int) * ((693 * 2 ^ 440 : Nat) : Int)) * (((9009 * 2 ^ 520 : Nat) : Int) : Int) = (3661647346732065365102956019229509769767931466205630253262126855051242643580301079963983934820305360323383502138306577192076755357846395610613655556554955938965 : Int) * ((693 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge38 : ((q11EdgeS003G016082E0AtanDown * q11EdgeS003G016082E0AtanH0) + ((q11EdgeS003G016082E0AtanDown * q11EdgeS003G016082E0AtanP6) / (13 : Rat))) = N3.frac (3661647346732065365102956019229509769767931466205630253262126855051242643580301079963983934820305360323383502138306577192076755357846395610613655556554955938965) (((9009 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge28).trans (N3.add hInt34 hInt35 hInt36 hInt37)
  have hInt39 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((65404638193 : Int) * 1099511627776 - (130809276385 : Int) * 549755813888) * (1099511627776 : Int) = (1 : Int) * 549755813888 * 1099511627776 := rfl
  have hBridge43 : (q11EdgeS003G016082E0AtanUp - q11EdgeS003G016082E0AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (((9009 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt45 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (((9009 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt47 : ((3661647346732065365102956019229509769767931466205630253262126855051242643580301079963983934820305360323383502138306577192076755357846395610613655556554955938965 : Int) * 1099511627776 + (1 : Int) * ((9009 * 2 ^ 520 : Nat) : Int)) * (((9009 * 2 ^ 520 : Nat) : Int) : Int) = (3661647346760189197792752793242026579211138101454119373929395580149332788629566053959011203291969198005882501306485458014549507623511486423508363718879324134549 : Int) * ((9009 * 2 ^ 520 : Nat) : Int) * 1099511627776 := rfl
  have hBridge48 : (((q11EdgeS003G016082E0AtanDown * q11EdgeS003G016082E0AtanH0) + ((q11EdgeS003G016082E0AtanDown * q11EdgeS003G016082E0AtanP6) / (13 : Rat))) + (q11EdgeS003G016082E0AtanUp - q11EdgeS003G016082E0AtanDown)) = N3.frac (3661647346760189197792752793242026579211138101454119373929395580149332788629566053959011203291969198005882501306485458014549507623511486423508363718879324134549) (((9009 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge38 hBridge43).trans (N3.add hInt44 hInt45 hInt46 hInt47)
  have hInt49 : (2 : Nat) * 6 + 1 = 13 := rfl
  have hBridge50 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt49
  have hBridge51 : q11EdgeS003G016082E0AtanSeries.lo = N3.frac (3661647346727514810895384308048968165854550204105804624978238614011171599731011342388098794514597346380832102858019877140213761174159667153485265553427514532715) (((9009 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_2a1e5666f577f0b8
  have hBridge52 : q11EdgeS003G016082E0AtanSeries.hi = N3.frac (3661647346760189197792752793242026579211138101454119373929395580149332788629566053959011203291969198005882501306485458014549507623511486423508363718879324134549) (((9009 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_ef9e381fe850c889
  have hInt53 : (((9009 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt54 : (((9009 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt55 : (3661647346727514810895384308048968165854550204105804624978238614011171599731011342388098794514597346380832102858019877140213761174159667153485265553427514532715 : Int) * ((9009 * 2 ^ 520 : Nat) : Int) = (3661647346727514810895384308048968165854550204105804624978238614011171599731011342388098794514597346380832102858019877140213761174159667153485265553427514532715 : Int) * ((9009 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge56 : ((q11EdgeS003G016082E0AtanDown * q11EdgeS003G016082E0AtanH0) - ((q11EdgeS003G016082E0AtanDown * q11EdgeS003G016082E0AtanP6) / (13 : Rat))) = q11EdgeS003G016082E0AtanSeries.lo := by simpa only [hBridge33, hBridge51] using N3.eq hInt53 hInt54 hInt55
  have hInt57 : (((9009 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt58 : (((9009 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt59 : (3661647346760189197792752793242026579211138101454119373929395580149332788629566053959011203291969198005882501306485458014549507623511486423508363718879324134549 : Int) * ((9009 * 2 ^ 520 : Nat) : Int) = (3661647346760189197792752793242026579211138101454119373929395580149332788629566053959011203291969198005882501306485458014549507623511486423508363718879324134549 : Int) * ((9009 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge60 : (((q11EdgeS003G016082E0AtanDown * q11EdgeS003G016082E0AtanH0) + ((q11EdgeS003G016082E0AtanDown * q11EdgeS003G016082E0AtanP6) / (13 : Rat))) + (q11EdgeS003G016082E0AtanUp - q11EdgeS003G016082E0AtanDown)) = q11EdgeS003G016082E0AtanSeries.hi := by simpa only [hBridge48, hBridge52] using N3.eq hInt57 hInt58 hInt59
  simp only [q11QIFields082, q11AtserFinish082, abs_of_nonneg hBridge11, nAtan, hBridge50]
  exact ⟨hBridge56, hBridge60⟩
private theorem root158SharedFracBridge_fef80d441d11f9cb : q11EdgeS003G016082E0AtanShifted.lo = N3.frac (3661647346727514810895384308048968165854550204105804624978238614011171599731011342388098794514597346380832102858019877140213761174159667153485265553427514532715) (((9009 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS003G016082E0AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_6a84aa7c3fdc4674 : q11EdgeS003G016082E0AtanShifted.hi = N3.frac (3661647346760189197792752793242026579211138101454119373929395580149332788629566053959011203291969198005882501306485458014549507623511486423508363718879324134549) (((9009 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS003G016082E0AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G016082E0AtanShifted_exact : atanS q11EdgeS003G016082E0AtanReduced = q11EdgeS003G016082E0AtanShifted := by
  refine q11AtanS082_exact q11EdgeS003G016082E0AtanReduced q11EdgeS003G016082E0AtanRatio q11EdgeS003G016082E0AtanIndex q11EdgeS003G016082E0AtanSeries q11EdgeS003G016082E0AtanShifted
    q11EdgeS003G016082E0AtanIndex_exact q11EdgeS003G016082E0AtanRatio_exact q11EdgeS003G016082E0AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G016082E0AtanSeries.lo = N3.frac (3661647346727514810895384308048968165854550204105804624978238614011171599731011342388098794514597346380832102858019877140213761174159667153485265553427514532715) (((9009 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_2a1e5666f577f0b8
  have hBridge5 : q11EdgeS003G016082E0AtanSeries.hi = N3.frac (3661647346760189197792752793242026579211138101454119373929395580149332788629566053959011203291969198005882501306485458014549507623511486423508363718879324134549) (((9009 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_ef9e381fe850c889
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (((9009 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt8 : (((9009 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt9 : ((0 : Int) * ((9009 * 2 ^ 520 : Nat) : Int) + (3661647346727514810895384308048968165854550204105804624978238614011171599731011342388098794514597346380832102858019877140213761174159667153485265553427514532715 : Int) * 1) * (((9009 * 2 ^ 520 : Nat) : Int) : Int) = (3661647346727514810895384308048968165854550204105804624978238614011171599731011342388098794514597346380832102858019877140213761174159667153485265553427514532715 : Int) * 1 * ((9009 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge10 : ((0 : Rat) + q11EdgeS003G016082E0AtanSeries.lo) = N3.frac (3661647346727514810895384308048968165854550204105804624978238614011171599731011342388098794514597346380832102858019877140213761174159667153485265553427514532715) (((9009 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge4).trans (N3.add hInt6 hInt7 hInt8 hInt9)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((9009 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt13 : (((9009 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt14 : ((0 : Int) * ((9009 * 2 ^ 520 : Nat) : Int) + (3661647346760189197792752793242026579211138101454119373929395580149332788629566053959011203291969198005882501306485458014549507623511486423508363718879324134549 : Int) * 1) * (((9009 * 2 ^ 520 : Nat) : Int) : Int) = (3661647346760189197792752793242026579211138101454119373929395580149332788629566053959011203291969198005882501306485458014549507623511486423508363718879324134549 : Int) * 1 * ((9009 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge15 : ((0 : Rat) + q11EdgeS003G016082E0AtanSeries.hi) = N3.frac (3661647346760189197792752793242026579211138101454119373929395580149332788629566053959011203291969198005882501306485458014549507623511486423508363718879324134549) (((9009 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge5).trans (N3.add hInt11 hInt12 hInt13 hInt14)
  have hBridge16 : q11EdgeS003G016082E0AtanShifted.lo = N3.frac (3661647346727514810895384308048968165854550204105804624978238614011171599731011342388098794514597346380832102858019877140213761174159667153485265553427514532715) (((9009 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_fef80d441d11f9cb
  have hBridge17 : q11EdgeS003G016082E0AtanShifted.hi = N3.frac (3661647346760189197792752793242026579211138101454119373929395580149332788629566053959011203291969198005882501306485458014549507623511486423508363718879324134549) (((9009 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_6a84aa7c3fdc4674
  have hInt18 : (((9009 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt19 : (((9009 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt20 : (3661647346727514810895384308048968165854550204105804624978238614011171599731011342388098794514597346380832102858019877140213761174159667153485265553427514532715 : Int) * ((9009 * 2 ^ 520 : Nat) : Int) = (3661647346727514810895384308048968165854550204105804624978238614011171599731011342388098794514597346380832102858019877140213761174159667153485265553427514532715 : Int) * ((9009 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge21 : ((0 : Rat) + q11EdgeS003G016082E0AtanSeries.lo) = q11EdgeS003G016082E0AtanShifted.lo := by simpa only [hBridge10, hBridge16] using N3.eq hInt18 hInt19 hInt20
  have hInt22 : (((9009 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt23 : (((9009 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt24 : (3661647346760189197792752793242026579211138101454119373929395580149332788629566053959011203291969198005882501306485458014549507623511486423508363718879324134549 : Int) * ((9009 * 2 ^ 520 : Nat) : Int) = (3661647346760189197792752793242026579211138101454119373929395580149332788629566053959011203291969198005882501306485458014549507623511486423508363718879324134549 : Int) * ((9009 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge25 : ((0 : Rat) + q11EdgeS003G016082E0AtanSeries.hi) = q11EdgeS003G016082E0AtanShifted.hi := by simpa only [hBridge15, hBridge17] using N3.eq hInt22 hInt23 hInt24
  simp only [q11QIFields082, q11EdgeS003G016082E0AtanIndex, atTab, add, pt]
  exact ⟨hBridge21, hBridge25⟩
private theorem root158SharedFracBridge_9cc815f9779e806e : q11EdgeS003G016082E0AtanPositive.lo = N3.frac (4283072692657871137608901816427531197122129038157353236274536409549407922888106287595027158464312072843466260689598479712872649387006435100907337750779815979561680449114749307) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS003G016082E0AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_1a8f159f4c53befe : q11EdgeS003G016082E0AtanPositive.hi = N3.frac (4283072692660987209982480926620149573917160371899077768181342194030994263313754167656216696001452495670136025013334974834715215173622421628842764285449256030841005796269999749) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS003G016082E0AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G016082E0AtanPositive_exact : atanP q11EdgeS003G016082E0AtanMagnitude = q11EdgeS003G016082E0AtanPositive := by
  refine q11AtanP082_exact q11EdgeS003G016082E0AtanMagnitude q11EdgeS003G016082E0AtanReduced q11EdgeS003G016082E0AtanShifted q11EdgeS003G016082E0AtanPositive
    q11EdgeS003G016082E0AtanReduced_exact q11EdgeS003G016082E0AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G016082E0AtanMagnitude = N3.frac (187816955802990984889) (22344647806250000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (22344647806250000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 22344647806249999999 rfl
  have hInt7 : (1 : Int) * 22344647806250000000 < (187816955802990984889 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 165472307996740984888 rfl
  have hBridge8 : (1 : Rat) < q11EdgeS003G016082E0AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS003G016082E0AtanShifted.lo = N3.frac (3661647346727514810895384308048968165854550204105804624978238614011171599731011342388098794514597346380832102858019877140213761174159667153485265553427514532715) (((9009 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_fef80d441d11f9cb
  have hBridge24 : q11EdgeS003G016082E0AtanShifted.hi = N3.frac (3661647346760189197792752793242026579211138101454119373929395580149332788629566053959011203291969198005882501306485458014549507623511486423508363718879324134549) (((9009 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_6a84aa7c3fdc4674
  have hInt25 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (((9009 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt32 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt33 : ((157079632679489661923 : Int) * ((9009 * 2 ^ 520 : Nat) : Int) - (3661647346760189197792752793242026579211138101454119373929395580149332788629566053959011203291969198005882501306485458014549507623511486423508363718879324134549 : Int) * 100000000000000000000) * (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) = (4283072692657871137608901816427531197122129038157353236274536409549407922888106287595027158464312072843466260689598479712872649387006435100907337750779815979561680449114749307 : Int) * 100000000000000000000 * ((9009 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS003G016082E0AtanShifted.hi) = N3.frac (4283072692657871137608901816427531197122129038157353236274536409549407922888106287595027158464312072843466260689598479712872649387006435100907337750779815979561680449114749307) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (((9009 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt42 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt43 : ((314159265358979323847 : Int) * ((9009 * 2 ^ 520 : Nat) : Int) - (3661647346727514810895384308048968165854550204105804624978238614011171599731011342388098794514597346380832102858019877140213761174159667153485265553427514532715 : Int) * 200000000000000000000) * (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) = (4283072692660987209982480926620149573917160371899077768181342194030994263313754167656216696001452495670136025013334974834715215173622421628842764285449256030841005796269999749 : Int) * 200000000000000000000 * ((9009 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS003G016082E0AtanShifted.lo) = N3.frac (4283072692660987209982480926620149573917160371899077768181342194030994263313754167656216696001452495670136025013334974834715215173622421628842764285449256030841005796269999749) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS003G016082E0AtanPositive.lo = N3.frac (4283072692657871137608901816427531197122129038157353236274536409549407922888106287595027158464312072843466260689598479712872649387006435100907337750779815979561680449114749307) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_9cc815f9779e806e
  have hBridge46 : q11EdgeS003G016082E0AtanPositive.hi = N3.frac (4283072692660987209982480926620149573917160371899077768181342194030994263313754167656216696001452495670136025013334974834715215173622421628842764285449256030841005796269999749) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_1a8f159f4c53befe
  have hInt47 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt48 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt49 : (4283072692657871137608901816427531197122129038157353236274536409549407922888106287595027158464312072843466260689598479712872649387006435100907337750779815979561680449114749307 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) = (4283072692657871137608901816427531197122129038157353236274536409549407922888106287595027158464312072843466260689598479712872649387006435100907337750779815979561680449114749307 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS003G016082E0AtanShifted.hi) = q11EdgeS003G016082E0AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt52 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt53 : (4283072692660987209982480926620149573917160371899077768181342194030994263313754167656216696001452495670136025013334974834715215173622421628842764285449256030841005796269999749 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) = (4283072692660987209982480926620149573917160371899077768181342194030994263313754167656216696001452495670136025013334974834715215173622421628842764285449256030841005796269999749 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS003G016082E0AtanShifted.lo) = q11EdgeS003G016082E0AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS003G016082E0AtanValue_exact : atanI q11EdgeS003G016082E0AtanArgument = q11EdgeS003G016082E0AtanValue := by
  refine q11AtanI082_exact q11EdgeS003G016082E0AtanArgument q11EdgeS003G016082E0AtanMagnitude q11EdgeS003G016082E0AtanPositive q11EdgeS003G016082E0AtanValue
    q11EdgeS003G016082E0AtanMagnitude_exact q11EdgeS003G016082E0AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G016082E0AtanArgument = N3.frac (187816955802990984889) (22344647806250000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (22344647806250000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 22344647806249999999 rfl
  have hInt7 : (0 : Int) * 22344647806250000000 ≤ (187816955802990984889 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 187816955802990984889 rfl
  have hBridge8 : (0 : Rat) ≤ q11EdgeS003G016082E0AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS003G016082E0AtanPositive.lo = N3.frac (4283072692657871137608901816427531197122129038157353236274536409549407922888106287595027158464312072843466260689598479712872649387006435100907337750779815979561680449114749307) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_9cc815f9779e806e
  have hBridge10 : q11EdgeS003G016082E0AtanPositive.hi = N3.frac (4283072692660987209982480926620149573917160371899077768181342194030994263313754167656216696001452495670136025013334974834715215173622421628842764285449256030841005796269999749) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_1a8f159f4c53befe
  have hInt11 : 0 < ((859165191650390625 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt12 : (1596911516759 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) ≤ (4283072692657871137608901816427531197122129038157353236274536409549407922888106287595027158464312072843466260689598479712872649387006435100907337750779815979561680449114749307 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 2567514682875779920813606800478829047507772617548189355449277062735710656977502859007227832103220086571419159395840724737134172477926328205737450651536472000112748749737951232 rfl
  have hInt13 : (4283072692657871137608901816427531197122129038157353236274536409549407922888106287595027158464312072843466260689598479712872649387006435100907337750779815979561680449114749307 : Int) * 1099511627776 < ((1596911516759 : Int)+1) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 381482915777854289881275797393155028724200201732007713396220130782096280203468447487110194073186968605814654334678143235069653944261822396006219853732366399887251250262048767 rfl
  have hBridge14 : (rdn q11EdgeS003G016082E0AtanPositive.lo) = N3.frac (1596911516759) 1099511627776 := root129_rdn_cert (1596911516759 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((859165191650390625 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt16 : ((1596911516762 : Int)-1) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) < (4283072692660987209982480926620149573917160371899077768181342194030994263313754167656216696001452495670136025013334974834715215173622421628842764285449256030841005796269999749 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 95677293310302922419345974210668566331679825231472445799920135791070088097683146340472138190985653010757117849005949239235741587917352753509038505578718905878453218101428223 rfl
  have hInt17 : (4283072692660987209982480926620149573917160371899077768181342194030994263313754167656216696001452495670136025013334974834715215173622421628842764285449256030841005796269999749 : Int) * 1099511627776 ≤ (1596911516762 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 2853320305343331288275536623661315509900292994048724623045577057726736849083288160153865887985421402166476695881512918732968084834270797848234631999690119494121546781898571776 rfl
  have hBridge18 : (rup q11EdgeS003G016082E0AtanPositive.hi) = N3.frac (1596911516762) 1099511627776 := root129_rup_cert (1596911516762 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS003G016082E0AtanValue.lo = N3.frac (1596911516759) (1099511627776) := rfl
  have hBridge20 : q11EdgeS003G016082E0AtanValue.hi = N3.frac (798455758381) (549755813888) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1596911516759 : Int) * 1099511627776 = (1596911516759 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn q11EdgeS003G016082E0AtanPositive.lo) = q11EdgeS003G016082E0AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1596911516762 : Int) * 549755813888 = (798455758381 : Int) * 1099511627776 := rfl
  have hBridge28 : (rup q11EdgeS003G016082E0AtanPositive.hi) = q11EdgeS003G016082E0AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS003G016082E0 : EV := ⟨⟨((54001887603 : Rat) / 549755813888), ((108003775717 : Rat) / 1099511627776)⟩, ⟨((955152938585 : Rat) / 1099511627776), ((59697058675 : Rat) / 68719476736)⟩, ⟨((1596911516759 : Rat) / 1099511627776), ((798455758381 : Rat) / 549755813888)⟩⟩
theorem q11EdgeS003G016082E0AtU_exact : edge q11EdgeS003G016082E0U q11EdgeS003G016082Y = q11EdgeS003G016082E0 := by
  refine q11Edge082_exact q11EdgeS003G016082E0U q11EdgeS003G016082Y q11EdgeS003G016082E0LogArgument q11EdgeS003G016082E0AtanArgument q11EdgeS003G016082E0LogValue q11EdgeS003G016082E0AtanValue q11EdgeS003G016082E0
    q11EdgeS003G016082E0LogArgument_exact q11EdgeS003G016082E0AtanArgument_exact q11EdgeS003G016082E0LogValue_exact q11EdgeS003G016082E0AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G016082E0U = N3.frac (187816955802990984889) (79343669753721805000) := rfl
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
  have hInt18 : (0 : Int) * 79343669753721805000 ≤ (187816955802990984889 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 187816955802990984889 rfl
  have hBridge19 : (0 : Rat) ≤ q11EdgeS003G016082E0U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt21 : 0 < (15868733950744361 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 15868733950744360 rfl
  have hInt22 : (0 : Int) * 15868733950744361 ≤ (4468929561250000 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 4468929561250000 rfl
  have hBridge23 : (0 : Rat) ≤ q11EdgeS003G016082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS003G016082E0LogValue.lo = N3.frac (955152938585) (549755813888) := rfl
  have hBridge25 : q11EdgeS003G016082E0LogValue.hi = N3.frac (59697058675) (34359738368) := rfl
  have hInt26 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) * (955152938585 : Int) * (1099511627776 : Int) = (955152938585 : Int) * 2 * 549755813888 := rfl
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS003G016082E0LogValue.lo) = N3.frac (955152938585) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1 : Int) * (59697058675 : Int) * (68719476736 : Int) = (59697058675 : Int) * 2 * 34359738368 := rfl
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS003G016082E0LogValue.hi) = N3.frac (59697058675) (68719476736) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS003G016082E0AtanValue.lo = N3.frac (1596911516759) (1099511627776) := rfl
  have hBridge37 : q11EdgeS003G016082E0AtanValue.hi = N3.frac (798455758381) (549755813888) := rfl
  have hInt38 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : ((955152938585 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (-144358689191 : Int) * 1099511627776 * 1 := rfl
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G016082E0LogValue.lo) - (1 : Rat)) = N3.frac (-144358689191) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (79343669753721805000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt44 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (87239287484636038849814855680000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (187816955802990984889 : Int) * (-144358689191 : Int) * (87239287484636038849814855680000 : Int) = (-27113009547563759415766128634799 : Int) * 79343669753721805000 * 1099511627776 := rfl
  have hBridge47 : (q11EdgeS003G016082E0U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G016082E0LogValue.lo) - (1 : Rat))) = N3.frac (-27113009547563759415766128634799) (87239287484636038849814855680000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (15868733950744361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt50 : (1090491093557950485622685696 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (4468929561250000 : Int) * (1596911516759 : Int) * (1090491093557950485622685696 : Int) = (446030317746554368249296875 : Int) * 15868733950744361 * 1099511627776 := rfl
  have hBridge52 : (q11EdgeS003G016082Y * q11EdgeS003G016082E0AtanValue.lo) = N3.frac (446030317746554368249296875) (1090491093557950485622685696) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (87239287484636038849814855680000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (1090491093557950485622685696 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt55 : (87239287484636038849814855680000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt56 : ((-27113009547563759415766128634799 : Int) * 1090491093557950485622685696 + (446030317746554368249296875 : Int) * 87239287484636038849814855680000) * (87239287484636038849814855680000 : Int) = (8569415872160590044177621365201 : Int) * 87239287484636038849814855680000 * 1090491093557950485622685696 := rfl
  have hBridge57 : ((q11EdgeS003G016082E0U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G016082E0LogValue.lo) - (1 : Rat))) + (q11EdgeS003G016082Y * q11EdgeS003G016082E0AtanValue.lo)) = N3.frac (8569415872160590044177621365201) (87239287484636038849814855680000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt59 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt60 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt61 : ((59697058675 : Int) * 1 - (1 : Int) * 68719476736) * (68719476736 : Int) = (-9022418061 : Int) * 68719476736 * 1 := rfl
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G016082E0LogValue.hi) - (1 : Rat)) = N3.frac (-9022418061) (68719476736) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (79343669753721805000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt64 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt65 : (5452455467789752428113428480000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt66 : (187816955802990984889 : Int) * (-9022418061 : Int) * (5452455467789752428113428480000 : Int) = (-1694563094198944619882691680229 : Int) * 79343669753721805000 * 68719476736 := rfl
  have hBridge67 : (q11EdgeS003G016082E0U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G016082E0LogValue.hi) - (1 : Rat))) = N3.frac (-1694563094198944619882691680229) (5452455467789752428113428480000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (15868733950744361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : (545245546778975242811342848 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt71 : (4468929561250000 : Int) * (798455758381 : Int) * (545245546778975242811342848 : Int) = (223015158873696146271015625 : Int) * 15868733950744361 * 549755813888 := rfl
  have hBridge72 : (q11EdgeS003G016082Y * q11EdgeS003G016082E0AtanValue.hi) = N3.frac (223015158873696146271015625) (545245546778975242811342848) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (5452455467789752428113428480000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (545245546778975242811342848 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (5452455467789752428113428480000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : ((-1694563094198944619882691680229 : Int) * 545245546778975242811342848 + (223015158873696146271015625 : Int) * 5452455467789752428113428480000) * (5452455467789752428113428480000 : Int) = (535588494538016842827464569771 : Int) * 5452455467789752428113428480000 * 545245546778975242811342848 := rfl
  have hBridge77 : ((q11EdgeS003G016082E0U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G016082E0LogValue.hi) - (1 : Rat))) + (q11EdgeS003G016082Y * q11EdgeS003G016082E0AtanValue.hi)) = N3.frac (535588494538016842827464569771) (5452455467789752428113428480000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (87239287484636038849814855680000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt79 : (108003775206 : Int) * 87239287484636038849814855680000 ≤ (8569415872160590044177621365201 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 66541162888669750941894601342976 rfl
  have hInt80 : (8569415872160590044177621365201 : Int) * 1099511627776 < ((108003775206 : Int)+1) * 87239287484636038849814855680000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 20698124595966287907920254337023 rfl
  have hBridge81 : (rdn ((q11EdgeS003G016082E0U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G016082E0LogValue.lo) - (1 : Rat))) + (q11EdgeS003G016082Y * q11EdgeS003G016082E0AtanValue.lo))) = N3.frac (108003775206) 1099511627776 := root129_rdn_cert (108003775206 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (5452455467789752428113428480000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt83 : ((108003775717 : Int)-1) * 5452455467789752428113428480000 < (535588494538016842827464569771 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2949900483000776866152941879295 rfl
  have hInt84 : (535588494538016842827464569771 : Int) * 1099511627776 ≤ (108003775717 : Int) * 5452455467789752428113428480000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2502554984788975561960486600704 rfl
  have hBridge85 : (rup ((q11EdgeS003G016082E0U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G016082E0LogValue.hi) - (1 : Rat))) + (q11EdgeS003G016082Y * q11EdgeS003G016082E0AtanValue.hi))) = N3.frac (108003775717) 1099511627776 := root129_rup_cert (108003775717 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS003G016082E0.g.lo = N3.frac (54001887603) (549755813888) := rfl
  have hInt87 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (108003775206 : Int) * 549755813888 = (54001887603 : Int) * 1099511627776 := rfl
  have hBridge90 : (rdn ((q11EdgeS003G016082E0U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G016082E0LogValue.lo) - (1 : Rat))) + (q11EdgeS003G016082Y * q11EdgeS003G016082E0AtanValue.lo))) = q11EdgeS003G016082E0.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS003G016082E0.g.hi = N3.frac (108003775717) (1099511627776) := rfl
  have hInt92 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (108003775717 : Int) * 1099511627776 = (108003775717 : Int) * 1099511627776 := rfl
  have hBridge95 : (rup ((q11EdgeS003G016082E0U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G016082E0LogValue.hi) - (1 : Rat))) + (q11EdgeS003G016082Y * q11EdgeS003G016082E0AtanValue.hi))) = q11EdgeS003G016082E0.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS003G016082E0.l.lo = N3.frac (955152938585) (1099511627776) := rfl
  have hInt97 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (955152938585 : Int) * 1099511627776 = (955152938585 : Int) * 1099511627776 := rfl
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS003G016082E0LogValue.lo) = q11EdgeS003G016082E0.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS003G016082E0.l.hi = N3.frac (59697058675) (68719476736) := rfl
  have hInt102 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (59697058675 : Int) * 68719476736 = (59697058675 : Int) * 68719476736 := rfl
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS003G016082E0LogValue.hi) = q11EdgeS003G016082E0.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS003G016082E0.a.lo = N3.frac (1596911516759) (1099511627776) := rfl
  have hInt107 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (1596911516759 : Int) * 1099511627776 = (1596911516759 : Int) * 1099511627776 := rfl
  have hBridge110 : q11EdgeS003G016082E0AtanValue.lo = q11EdgeS003G016082E0.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS003G016082E0.a.hi = N3.frac (798455758381) (549755813888) := rfl
  have hInt112 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt113 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt114 : (798455758381 : Int) * 549755813888 = (798455758381 : Int) * 549755813888 := rfl
  have hBridge115 : q11EdgeS003G016082E0AtanValue.hi = q11EdgeS003G016082E0.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS003G016082E0_exact : edge (q11EdgeS003G016082X) q11EdgeS003G016082Y = q11EdgeS003G016082E0 := by
  rw [q11EdgeS003G016082E0U_exact]
  exact q11EdgeS003G016082E0AtU_exact

end Li2Lean.P0.Q11Data
end
