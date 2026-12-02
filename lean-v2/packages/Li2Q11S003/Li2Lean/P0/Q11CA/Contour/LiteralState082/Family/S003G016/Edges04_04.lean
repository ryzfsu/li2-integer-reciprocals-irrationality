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
def q11EdgeS003G016082P04U : Rat := ((128309203487699631139 : Rat) / 79343669753721805000)
def q11EdgeS003G016082P04LogArgument : Rat := ((16962534985233264125068137147116658437321 : Rat) / 6295417929987668396101649332458025000000)
def q11EdgeS003G016082P04AtanArgument : Rat := ((128309203487699631139 : Rat) / 22344647806250000000)
theorem q11EdgeS003G016082P04U_exact : q11EdgeS003G016082X - pinnedEdge 4 = q11EdgeS003G016082P04U := by
  have hBridge1 : q11EdgeS003G016082X = N3.frac (187816955802990984889) (79343669753721805000) := rfl
  have hBridge2 : pinnedEdge 4 = N3.frac (24) (32) := by simp only [pinnedEdge, pinnedEdge32Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (79343669753721805000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (32 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (79343669753721805000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((187816955802990984889 : Int) * 32 - (24 : Int) * 79343669753721805000) * (79343669753721805000 : Int) = (128309203487699631139 : Int) * 79343669753721805000 * 32 := rfl
  have hBridge7 : (q11EdgeS003G016082X - pinnedEdge 4) = N3.frac (128309203487699631139) (79343669753721805000) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS003G016082P04U = N3.frac (128309203487699631139) (79343669753721805000) := rfl
  have hInt9 : (79343669753721805000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (79343669753721805000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (128309203487699631139 : Int) * 79343669753721805000 = (128309203487699631139 : Int) * 79343669753721805000 := rfl
  have hBridge12 : (q11EdgeS003G016082X - pinnedEdge 4) = q11EdgeS003G016082P04U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS003G016082P04LogArgument_exact : q11EdgeS003G016082P04U ^ 2 + q11EdgeS003G016082Y ^ 2 = q11EdgeS003G016082P04LogArgument := by
  have hBridge1 : q11EdgeS003G016082P04U = N3.frac (128309203487699631139) (79343669753721805000) := rfl
  have hInt2 : (79343669753721805000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (79343669753721805000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (6295417929987668396101649332458025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (128309203487699631139 : Int) * (128309203487699631139 : Int) * (6295417929987668396101649332458025000000 : Int) = (16463251699647911187529074647116658437321 : Int) * 79343669753721805000 * 79343669753721805000 := rfl
  have hBridge6 : (q11EdgeS003G016082P04U * q11EdgeS003G016082P04U) = N3.frac (16463251699647911187529074647116658437321) (6295417929987668396101649332458025000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G016082P04U ^ 2) = (q11EdgeS003G016082P04U * q11EdgeS003G016082P04U) := pow_two q11EdgeS003G016082P04U
  have hBridge8 : (q11EdgeS003G016082P04U ^ 2) = N3.frac (16463251699647911187529074647116658437321) (6295417929987668396101649332458025000000) := hBridge7.trans hBridge6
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
  have hInt20 : ((16463251699647911187529074647116658437321 : Int) * 251816717199506735844065973298321 + (19971331423414117501562500000000 : Int) * 6295417929987668396101649332458025000000) * (6295417929987668396101649332458025000000 : Int) = (16962534985233264125068137147116658437321 : Int) * 6295417929987668396101649332458025000000 * 251816717199506735844065973298321 := rfl
  have hBridge21 : ((q11EdgeS003G016082P04U ^ 2) + (q11EdgeS003G016082Y ^ 2)) = N3.frac (16962534985233264125068137147116658437321) (6295417929987668396101649332458025000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS003G016082P04LogArgument = N3.frac (16962534985233264125068137147116658437321) (6295417929987668396101649332458025000000) := rfl
  have hInt23 : (6295417929987668396101649332458025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (6295417929987668396101649332458025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (16962534985233264125068137147116658437321 : Int) * 6295417929987668396101649332458025000000 = (16962534985233264125068137147116658437321 : Int) * 6295417929987668396101649332458025000000 := rfl
  have hBridge26 : ((q11EdgeS003G016082P04U ^ 2) + (q11EdgeS003G016082Y ^ 2)) = q11EdgeS003G016082P04LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS003G016082P04AtanArgument_exact : q11EdgeS003G016082P04U / q11EdgeS003G016082Y = q11EdgeS003G016082P04AtanArgument := by
  have hBridge1 : q11EdgeS003G016082P04U = N3.frac (128309203487699631139) (79343669753721805000) := rfl
  have hBridge2 : q11EdgeS003G016082Y = N3.frac (4468929561250000) (15868733950744361) := rfl
  have hInt3 : (79343669753721805000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (15868733950744361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (22344647806250000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4468929561250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (128309203487699631139 : Int) * 15868733950744361 * (22344647806250000000 : Int) = (128309203487699631139 : Int) * 79343669753721805000 * (4468929561250000 : Int) := rfl
  have hBridge8 : (q11EdgeS003G016082P04U / q11EdgeS003G016082Y) = N3.frac (128309203487699631139) (22344647806250000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS003G016082P04AtanArgument = N3.frac (128309203487699631139) (22344647806250000000) := rfl
  have hInt10 : (22344647806250000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (22344647806250000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (128309203487699631139 : Int) * 22344647806250000000 = (128309203487699631139 : Int) * 22344647806250000000 := rfl
  have hBridge13 : (q11EdgeS003G016082P04U / q11EdgeS003G016082Y) = q11EdgeS003G016082P04AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS003G016082P04LogK : Int := 2
def q11EdgeS003G016082P04LogDown : Rat := ((370319029257 : Rat) / 549755813888)
def q11EdgeS003G016082P04LogUp : Rat := ((740638058515 : Rat) / 1099511627776)
def q11EdgeS003G016082P04LogY : Rat := ((-179436784631 : Rat) / 920074843145)
theorem q11EdgeS003G016082P04LogK_exact : logRed q11EdgeS003G016082P04LogArgument = q11EdgeS003G016082P04LogK := by
  have hBridge1 : q11EdgeS003G016082P04LogArgument = N3.frac (16962534985233264125068137147116658437321) (6295417929987668396101649332458025000000) := rfl
  have hInt2 : (6295417929987668396101649332458025000000 : Nat) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.natNe0 _ rfl
  have hInt3 : (-1577147063969417900303180203067908262919 : Int) * 16962534985233264125068137147116658437321 + (4249505361988187994827294889348436633846 : Int) * 6295417929987668396101649332458025000000 = 1 := rfl
  have hBridge4 : q11EdgeS003G016082P04LogArgument.num = (16962534985233264125068137147116658437321 : Int) ∧ q11EdgeS003G016082P04LogArgument.den = (6295417929987668396101649332458025000000 : Nat) := N3.canonical hInt2 (-1577147063969417900303180203067908262919) (4249505361988187994827294889348436633846) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 133 ≤ 16962534985233264125068137147116658437321 := Nat.le_of_ble_eq_true rfl
  have hInt6 : (16962534985233264125068137147116658437321 : Nat) < 2 ^ (133 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge7 : Nat.log2 16962534985233264125068137147116658437321 = 133 := N3.log2 hInt5 hInt6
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
  have hInt21 : (16962534985233264125068137147116658437321 : Int) * 1 * (12590835859975336792203298664916050000000 : Int) = (16962534985233264125068137147116658437321 : Int) * 6295417929987668396101649332458025000000 * (2 : Int) := rfl
  have hBridge22 : (q11EdgeS003G016082P04LogArgument / pow2z (1 : Int)) = N3.frac (16962534985233264125068137147116658437321) (12590835859975336792203298664916050000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt40 : 0 < (12590835859975336792203298664916050000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 12590835859975336792203298664916049999999 rfl
  have hInt41 : (4 : Int) * 12590835859975336792203298664916050000000 < (16962534985233264125068137147116658437321 : Int) * 3 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 524261515798445206391216781685775311962 rfl
  have hBridge42 : ((4 : Rat) / (3 : Rat)) < (q11EdgeS003G016082P04LogArgument / pow2z (1 : Int)) := by simpa only [hBridge30, hBridge22] using N3.lt hInt39 hInt40 hInt41
  have hInt43 : (133 : Int) - 132 = 1 := rfl
  have he : (Nat.log2 q11EdgeS003G016082P04LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS003G016082P04LogArgument.den : Int) = 1 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 16962534985233264125068137147116658437321 : Int) - (Nat.log2 6295417929987668396101649332458025000000 : Int)) = 1
    rw [hBridge7, hBridge10]
    exact hInt43
  exact root129_logRed_upper q11EdgeS003G016082P04LogArgument (1) he hBridge42
theorem q11EdgeS003G016082P04LogDown_exact : rdn (q11EdgeS003G016082P04LogArgument / pow2z q11EdgeS003G016082P04LogK) = q11EdgeS003G016082P04LogDown := by
  have hBridge1 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt2 : 0 ≤ (2 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hInt3 : ((2 : Int) ^ 2) = 4 := rfl
  have hBridge4 : pow2z (2 : Int) = (4 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (2 : Int) = (4 : Rat) := hBridge4
  have hBridge6 : pow2z (2 : Int) = N3.frac (4) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS003G016082P04LogK = pow2z (2 : Int) := by simp only [q11EdgeS003G016082P04LogK]
  have hBridge8 : pow2z q11EdgeS003G016082P04LogK = N3.frac (4) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G016082P04LogArgument = N3.frac (16962534985233264125068137147116658437321) (6295417929987668396101649332458025000000) := rfl
  have hInt10 : (6295417929987668396101649332458025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (25181671719950673584406597329832100000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (16962534985233264125068137147116658437321 : Int) * 1 * (25181671719950673584406597329832100000000 : Int) = (16962534985233264125068137147116658437321 : Int) * 6295417929987668396101649332458025000000 * (4 : Int) := rfl
  have hBridge15 : (q11EdgeS003G016082P04LogArgument / pow2z q11EdgeS003G016082P04LogK) = N3.frac (16962534985233264125068137147116658437321) (25181671719950673584406597329832100000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (25181671719950673584406597329832100000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : (740638058514 : Int) * 25181671719950673584406597329832100000000 ≤ (16962534985233264125068137147116658437321 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 20008357813964370398426865789117778628096 rfl
  have hInt18 : (16962534985233264125068137147116658437321 : Int) * 1099511627776 < ((740638058514 : Int)+1) * 25181671719950673584406597329832100000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 5173313905986303185979731540714321371903 rfl
  have hBridge19 : (rdn (q11EdgeS003G016082P04LogArgument / pow2z q11EdgeS003G016082P04LogK)) = N3.frac (740638058514) 1099511627776 := root129_rdn_cert (740638058514 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS003G016082P04LogDown = N3.frac (370319029257) (549755813888) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (740638058514 : Int) * 549755813888 = (370319029257 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn (q11EdgeS003G016082P04LogArgument / pow2z q11EdgeS003G016082P04LogK)) = q11EdgeS003G016082P04LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS003G016082P04LogUp_exact : rup (q11EdgeS003G016082P04LogArgument / pow2z q11EdgeS003G016082P04LogK) = q11EdgeS003G016082P04LogUp := by
  have hBridge1 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt2 : 0 ≤ (2 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hInt3 : ((2 : Int) ^ 2) = 4 := rfl
  have hBridge4 : pow2z (2 : Int) = (4 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (2 : Int) = (4 : Rat) := hBridge4
  have hBridge6 : pow2z (2 : Int) = N3.frac (4) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS003G016082P04LogK = pow2z (2 : Int) := by simp only [q11EdgeS003G016082P04LogK]
  have hBridge8 : pow2z q11EdgeS003G016082P04LogK = N3.frac (4) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G016082P04LogArgument = N3.frac (16962534985233264125068137147116658437321) (6295417929987668396101649332458025000000) := rfl
  have hInt10 : (6295417929987668396101649332458025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (25181671719950673584406597329832100000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (16962534985233264125068137147116658437321 : Int) * 1 * (25181671719950673584406597329832100000000 : Int) = (16962534985233264125068137147116658437321 : Int) * 6295417929987668396101649332458025000000 * (4 : Int) := rfl
  have hBridge15 : (q11EdgeS003G016082P04LogArgument / pow2z q11EdgeS003G016082P04LogK) = N3.frac (16962534985233264125068137147116658437321) (25181671719950673584406597329832100000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (25181671719950673584406597329832100000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : ((740638058515 : Int)-1) * 25181671719950673584406597329832100000000 < (16962534985233264125068137147116658437321 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 20008357813964370398426865789117778628095 rfl
  have hInt18 : (16962534985233264125068137147116658437321 : Int) * 1099511627776 ≤ (740638058515 : Int) * 25181671719950673584406597329832100000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 5173313905986303185979731540714321371904 rfl
  have hBridge19 : (rup (q11EdgeS003G016082P04LogArgument / pow2z q11EdgeS003G016082P04LogK)) = N3.frac (740638058515) 1099511627776 := root129_rup_cert (740638058515 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS003G016082P04LogUp = N3.frac (740638058515) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (740638058515 : Int) * 1099511627776 = (740638058515 : Int) * 1099511627776 := rfl
  have hBridge24 : (rup (q11EdgeS003G016082P04LogArgument / pow2z q11EdgeS003G016082P04LogK)) = q11EdgeS003G016082P04LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS003G016082P04LogY_exact : logCoordinate q11EdgeS003G016082P04LogDown = q11EdgeS003G016082P04LogY := by
  have hBridge1 : q11EdgeS003G016082P04LogDown = N3.frac (370319029257) (549755813888) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((370319029257 : Int) * 1 - (1 : Int) * 549755813888) * (549755813888 : Int) = (-179436784631 : Int) * 549755813888 * 1 := rfl
  have hBridge7 : (q11EdgeS003G016082P04LogDown - (1 : Rat)) = N3.frac (-179436784631) (549755813888) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : ((370319029257 : Int) * 1 + (1 : Int) * 549755813888) * (549755813888 : Int) = (920074843145 : Int) * 549755813888 * 1 := rfl
  have hBridge13 : (q11EdgeS003G016082P04LogDown + (1 : Rat)) = N3.frac (920074843145) (549755813888) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (920074843145 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (920074843145 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (-179436784631 : Int) * 549755813888 * (920074843145 : Int) = (-179436784631 : Int) * 549755813888 * (920074843145 : Int) := rfl
  have hBridge19 : ((q11EdgeS003G016082P04LogDown - (1 : Rat)) / (q11EdgeS003G016082P04LogDown + (1 : Rat))) = N3.frac (-179436784631) (920074843145) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS003G016082P04LogDown = ((q11EdgeS003G016082P04LogDown - (1 : Rat)) / (q11EdgeS003G016082P04LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS003G016082P04LogDown = N3.frac (-179436784631) (920074843145) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS003G016082P04LogY = N3.frac (-179436784631) (920074843145) := rfl
  have hInt23 : (920074843145 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (920074843145 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (-179436784631 : Int) * 920074843145 = (-179436784631 : Int) * 920074843145 := rfl
  have hBridge26 : logCoordinate q11EdgeS003G016082P04LogDown = q11EdgeS003G016082P04LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS003G016082P04LogH0 : Rat := ((305185407832859180310172394468023349884095226027090768980050373246908222573207150843730348082791988639526894708626222339388 : Rat) / 301276181073602835153238402072847066162161052382620682077631382961613588691866265375405091817453447381285539838879814453125)
def q11EdgeS003G016082P04LogH1 : Rat := ((121413759249618414399685679705413608161633909910657411977002401049581539230362037078817044563630983 : Rat) / 355892212511741011775583802583853108932905490855627737863908383094047889260572846825265627958203125)
def q11EdgeS003G016082P04LogH2 : Rat := ((86435797416808567177075421080750566039665590155721219105289439851427228128 : Rat) / 420409162367731019834843344232629140751799148837066388949974796655353953125)
def q11EdgeS003G016082P04LogH3 : Rat := ((73110042088647442423612968778746236516819488447823 : Rat) / 496621891654643554297047078828769730594395596583125)
def q11EdgeS003G016082P04LogH4 : Rat := ((9601692923979666788656724 : Rat) / 83807233981841338995611475)
def q11EdgeS003G016082P04LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS003G016082P04LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS003G016082P04LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS003G016082P04LogP1 : Rat := ((32197559678711877806161 : Rat) / 846537716988296353491025)
def q11EdgeS003G016082P04LogP2 : Rat := ((1036682849264212919979131797163220598289557921 : Rat) / 716626106283756932607571542321457042704755550625)
def q11EdgeS003G016082P04LogP3 : Rat := ((33378657907081565393145677100313322509772936608382765799836020151281 : Rat) / 606651027947663809285488231215915066019912191684078483333296964870640625)
def q11EdgeS003G016082P04LogP4 : Rat := ((1074711329958566806322959211143214398087726808631693033501943708754629312126357305613842241 : Rat) / 513552976207418487410654837783337819528002151306822132559752356557067661270667888636746937890625)
def q11EdgeS003G016082P04LogP5 : Rat := ((34603082183728767157760622075456392573652551650771781042503921406568379098474039868422265730219555421957031846801 : Rat) / 434741964031172922299045313236431552903551302139423783661805747419355827838190859127568675061260385831580865568369140625)
def q11EdgeS003G016082P04LogP6 : Rat := ((1114134803677978707358725690007843238005444565560856785954180218548031428275993200445332635037061675369483674233765275370385906125940961 : Rat) / 368025469709957176205613838756578877410502143002558839294403054903488545630958000846298834377466077026345326180229876768324800853140097900390625)
theorem q11EdgeS003G016082P04LogH6_exact : hsum (q11EdgeS003G016082P04LogY ^ 2) 6 0 = q11EdgeS003G016082P04LogH6 := by
  have hBridge1 : q11EdgeS003G016082P04LogY = N3.frac (-179436784631) (920074843145) := rfl
  have hInt2 : (920074843145 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (920074843145 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (846537716988296353491025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-179436784631 : Int) * (-179436784631 : Int) * (846537716988296353491025 : Int) = (32197559678711877806161 : Int) * 920074843145 * 920074843145 := rfl
  have hBridge6 : (q11EdgeS003G016082P04LogY * q11EdgeS003G016082P04LogY) = N3.frac (32197559678711877806161) (846537716988296353491025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G016082P04LogY ^ 2) = (q11EdgeS003G016082P04LogY * q11EdgeS003G016082P04LogY) := pow_two q11EdgeS003G016082P04LogY
  have hBridge8 : (q11EdgeS003G016082P04LogY ^ 2) = N3.frac (32197559678711877806161) (846537716988296353491025) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G016082P04LogH6 = N3.frac (0) (1) := rfl
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge14 : (0 : Rat) = q11EdgeS003G016082P04LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS003G016082P04LogH5_exact : hsum (q11EdgeS003G016082P04LogY ^ 2) 5 1 = q11EdgeS003G016082P04LogH5 := by
  have hBridge1 : q11EdgeS003G016082P04LogY = N3.frac (-179436784631) (920074843145) := rfl
  have hInt2 : (920074843145 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (920074843145 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (846537716988296353491025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-179436784631 : Int) * (-179436784631 : Int) * (846537716988296353491025 : Int) = (32197559678711877806161 : Int) * 920074843145 * 920074843145 := rfl
  have hBridge6 : (q11EdgeS003G016082P04LogY * q11EdgeS003G016082P04LogY) = N3.frac (32197559678711877806161) (846537716988296353491025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G016082P04LogY ^ 2) = (q11EdgeS003G016082P04LogY * q11EdgeS003G016082P04LogY) := pow_two q11EdgeS003G016082P04LogY
  have hBridge8 : (q11EdgeS003G016082P04LogY ^ 2) = N3.frac (32197559678711877806161) (846537716988296353491025) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G016082P04LogH5 = N3.frac (1) (11) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G016082P04LogH6 = N3.frac (0) (1) := rfl
  have hInt19 : (846537716988296353491025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (32197559678711877806161 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 846537716988296353491025 * 1 := rfl
  have hBridge23 : ((q11EdgeS003G016082P04LogY ^ 2) * q11EdgeS003G016082P04LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS003G016082P04LogY ^ 2) * q11EdgeS003G016082P04LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS003G016082P04LogY ^ 2) * q11EdgeS003G016082P04LogH6)) = q11EdgeS003G016082P04LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G016082P04LogY ^ 2) 5 0 q11EdgeS003G016082P04LogH6 q11EdgeS003G016082P04LogH5 q11EdgeS003G016082P04LogH6_exact hBridge32
theorem q11EdgeS003G016082P04LogH4_exact : hsum (q11EdgeS003G016082P04LogY ^ 2) 4 2 = q11EdgeS003G016082P04LogH4 := by
  have hBridge1 : q11EdgeS003G016082P04LogY = N3.frac (-179436784631) (920074843145) := rfl
  have hInt2 : (920074843145 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (920074843145 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (846537716988296353491025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-179436784631 : Int) * (-179436784631 : Int) * (846537716988296353491025 : Int) = (32197559678711877806161 : Int) * 920074843145 * 920074843145 := rfl
  have hBridge6 : (q11EdgeS003G016082P04LogY * q11EdgeS003G016082P04LogY) = N3.frac (32197559678711877806161) (846537716988296353491025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G016082P04LogY ^ 2) = (q11EdgeS003G016082P04LogY * q11EdgeS003G016082P04LogY) := pow_two q11EdgeS003G016082P04LogY
  have hBridge8 : (q11EdgeS003G016082P04LogY ^ 2) = N3.frac (32197559678711877806161) (846537716988296353491025) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G016082P04LogH4 = N3.frac (9601692923979666788656724) (83807233981841338995611475) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G016082P04LogH5 = N3.frac (1) (11) := rfl
  have hInt19 : (846537716988296353491025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (9311914886871259888401275 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (32197559678711877806161 : Int) * (1 : Int) * (9311914886871259888401275 : Int) = (32197559678711877806161 : Int) * 846537716988296353491025 * 11 := rfl
  have hBridge23 : ((q11EdgeS003G016082P04LogY ^ 2) * q11EdgeS003G016082P04LogH5) = N3.frac (32197559678711877806161) (9311914886871259888401275) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (9311914886871259888401275 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (83807233981841338995611475 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 9311914886871259888401275 + (32197559678711877806161 : Int) * 9) * (83807233981841338995611475 : Int) = (9601692923979666788656724 : Int) * 9 * 9311914886871259888401275 := rfl
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS003G016082P04LogY ^ 2) * q11EdgeS003G016082P04LogH5)) = N3.frac (9601692923979666788656724) (83807233981841338995611475) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (83807233981841338995611475 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (83807233981841338995611475 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (9601692923979666788656724 : Int) * 83807233981841338995611475 = (9601692923979666788656724 : Int) * 83807233981841338995611475 := rfl
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS003G016082P04LogY ^ 2) * q11EdgeS003G016082P04LogH5)) = q11EdgeS003G016082P04LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G016082P04LogY ^ 2) 4 1 q11EdgeS003G016082P04LogH5 q11EdgeS003G016082P04LogH4 q11EdgeS003G016082P04LogH5_exact hBridge32
theorem q11EdgeS003G016082P04LogH3_exact : hsum (q11EdgeS003G016082P04LogY ^ 2) 3 3 = q11EdgeS003G016082P04LogH3 := by
  have hBridge1 : q11EdgeS003G016082P04LogY = N3.frac (-179436784631) (920074843145) := rfl
  have hInt2 : (920074843145 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (920074843145 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (846537716988296353491025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-179436784631 : Int) * (-179436784631 : Int) * (846537716988296353491025 : Int) = (32197559678711877806161 : Int) * 920074843145 * 920074843145 := rfl
  have hBridge6 : (q11EdgeS003G016082P04LogY * q11EdgeS003G016082P04LogY) = N3.frac (32197559678711877806161) (846537716988296353491025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G016082P04LogY ^ 2) = (q11EdgeS003G016082P04LogY * q11EdgeS003G016082P04LogY) := pow_two q11EdgeS003G016082P04LogY
  have hBridge8 : (q11EdgeS003G016082P04LogY ^ 2) = N3.frac (32197559678711877806161) (846537716988296353491025) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G016082P04LogH3 = N3.frac (73110042088647442423612968778746236516819488447823) (496621891654643554297047078828769730594395596583125) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G016082P04LogH4 = N3.frac (9601692923979666788656724) (83807233981841338995611475) := rfl
  have hInt19 : (846537716988296353491025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (83807233981841338995611475 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (70945984522091936328149582689824247227770799511875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (32197559678711877806161 : Int) * (9601692923979666788656724 : Int) * (70945984522091936328149582689824247227770799511875 : Int) = (309151080936500870780483726988855612721241276564 : Int) * 846537716988296353491025 * 83807233981841338995611475 := rfl
  have hBridge23 : ((q11EdgeS003G016082P04LogY ^ 2) * q11EdgeS003G016082P04LogH4) = N3.frac (309151080936500870780483726988855612721241276564) (70945984522091936328149582689824247227770799511875) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (70945984522091936328149582689824247227770799511875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (496621891654643554297047078828769730594395596583125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 70945984522091936328149582689824247227770799511875 + (309151080936500870780483726988855612721241276564 : Int) * 7) * (496621891654643554297047078828769730594395596583125 : Int) = (73110042088647442423612968778746236516819488447823 : Int) * 7 * 70945984522091936328149582689824247227770799511875 := rfl
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS003G016082P04LogY ^ 2) * q11EdgeS003G016082P04LogH4)) = N3.frac (73110042088647442423612968778746236516819488447823) (496621891654643554297047078828769730594395596583125) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (496621891654643554297047078828769730594395596583125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (496621891654643554297047078828769730594395596583125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (73110042088647442423612968778746236516819488447823 : Int) * 496621891654643554297047078828769730594395596583125 = (73110042088647442423612968778746236516819488447823 : Int) * 496621891654643554297047078828769730594395596583125 := rfl
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS003G016082P04LogY ^ 2) * q11EdgeS003G016082P04LogH4)) = q11EdgeS003G016082P04LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G016082P04LogY ^ 2) 3 2 q11EdgeS003G016082P04LogH4 q11EdgeS003G016082P04LogH3 q11EdgeS003G016082P04LogH4_exact hBridge32
theorem q11EdgeS003G016082P04LogH2_exact : hsum (q11EdgeS003G016082P04LogY ^ 2) 2 4 = q11EdgeS003G016082P04LogH2 := by
  have hBridge1 : q11EdgeS003G016082P04LogY = N3.frac (-179436784631) (920074843145) := rfl
  have hInt2 : (920074843145 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (920074843145 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (846537716988296353491025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-179436784631 : Int) * (-179436784631 : Int) * (846537716988296353491025 : Int) = (32197559678711877806161 : Int) * 920074843145 * 920074843145 := rfl
  have hBridge6 : (q11EdgeS003G016082P04LogY * q11EdgeS003G016082P04LogY) = N3.frac (32197559678711877806161) (846537716988296353491025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G016082P04LogY ^ 2) = (q11EdgeS003G016082P04LogY * q11EdgeS003G016082P04LogY) := pow_two q11EdgeS003G016082P04LogY
  have hBridge8 : (q11EdgeS003G016082P04LogY ^ 2) = N3.frac (32197559678711877806161) (846537716988296353491025) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G016082P04LogH2 = N3.frac (86435797416808567177075421080750566039665590155721219105289439851427228128) (420409162367731019834843344232629140751799148837066388949974796655353953125) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G016082P04LogH3 = N3.frac (73110042088647442423612968778746236516819488447823) (496621891654643554297047078828769730594395596583125) := rfl
  have hInt19 : (846537716988296353491025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (496621891654643554297047078828769730594395596583125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (420409162367731019834843344232629140751799148837066388949974796655353953125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (32197559678711877806161 : Int) * (73110042088647442423612968778746236516819488447823 : Int) * (420409162367731019834843344232629140751799148837066388949974796655353953125 : Int) = (2353964943262363210106752234224737889305760388307941315294480520356437503 : Int) * 846537716988296353491025 * 496621891654643554297047078828769730594395596583125 := rfl
  have hBridge23 : ((q11EdgeS003G016082P04LogY ^ 2) * q11EdgeS003G016082P04LogH3) = N3.frac (2353964943262363210106752234224737889305760388307941315294480520356437503) (420409162367731019834843344232629140751799148837066388949974796655353953125) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (420409162367731019834843344232629140751799148837066388949974796655353953125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (420409162367731019834843344232629140751799148837066388949974796655353953125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 420409162367731019834843344232629140751799148837066388949974796655353953125 + (2353964943262363210106752234224737889305760388307941315294480520356437503 : Int) * 5) * (420409162367731019834843344232629140751799148837066388949974796655353953125 : Int) = (86435797416808567177075421080750566039665590155721219105289439851427228128 : Int) * 5 * 420409162367731019834843344232629140751799148837066388949974796655353953125 := rfl
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS003G016082P04LogY ^ 2) * q11EdgeS003G016082P04LogH3)) = N3.frac (86435797416808567177075421080750566039665590155721219105289439851427228128) (420409162367731019834843344232629140751799148837066388949974796655353953125) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (420409162367731019834843344232629140751799148837066388949974796655353953125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (420409162367731019834843344232629140751799148837066388949974796655353953125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (86435797416808567177075421080750566039665590155721219105289439851427228128 : Int) * 420409162367731019834843344232629140751799148837066388949974796655353953125 = (86435797416808567177075421080750566039665590155721219105289439851427228128 : Int) * 420409162367731019834843344232629140751799148837066388949974796655353953125 := rfl
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS003G016082P04LogY ^ 2) * q11EdgeS003G016082P04LogH3)) = q11EdgeS003G016082P04LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G016082P04LogY ^ 2) 2 3 q11EdgeS003G016082P04LogH3 q11EdgeS003G016082P04LogH2 q11EdgeS003G016082P04LogH3_exact hBridge32
theorem q11EdgeS003G016082P04LogH1_exact : hsum (q11EdgeS003G016082P04LogY ^ 2) 1 5 = q11EdgeS003G016082P04LogH1 := by
  have hBridge1 : q11EdgeS003G016082P04LogY = N3.frac (-179436784631) (920074843145) := rfl
  have hInt2 : (920074843145 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (920074843145 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (846537716988296353491025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-179436784631 : Int) * (-179436784631 : Int) * (846537716988296353491025 : Int) = (32197559678711877806161 : Int) * 920074843145 * 920074843145 := rfl
  have hBridge6 : (q11EdgeS003G016082P04LogY * q11EdgeS003G016082P04LogY) = N3.frac (32197559678711877806161) (846537716988296353491025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G016082P04LogY ^ 2) = (q11EdgeS003G016082P04LogY * q11EdgeS003G016082P04LogY) := pow_two q11EdgeS003G016082P04LogY
  have hBridge8 : (q11EdgeS003G016082P04LogY ^ 2) = N3.frac (32197559678711877806161) (846537716988296353491025) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G016082P04LogH1 = N3.frac (121413759249618414399685679705413608161633909910657411977002401049581539230362037078817044563630983) (355892212511741011775583802583853108932905490855627737863908383094047889260572846825265627958203125) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G016082P04LogH2 = N3.frac (86435797416808567177075421080750566039665590155721219105289439851427228128) (420409162367731019834843344232629140751799148837066388949974796655353953125) := rfl
  have hInt19 : (846537716988296353491025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (420409162367731019834843344232629140751799148837066388949974796655353953125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (355892212511741011775583802583853108932905490855627737863908383094047889260572846825265627958203125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (32197559678711877806161 : Int) * (86435797416808567177075421080750566039665590155721219105289439851427228128 : Int) * (355892212511741011775583802583853108932905490855627737863908383094047889260572846825265627958203125 : Int) = (2783021745704743807824412177462571850665412958781499355699606684898909476837754803728501910896608 : Int) * 846537716988296353491025 * 420409162367731019834843344232629140751799148837066388949974796655353953125 := rfl
  have hBridge23 : ((q11EdgeS003G016082P04LogY ^ 2) * q11EdgeS003G016082P04LogH2) = N3.frac (2783021745704743807824412177462571850665412958781499355699606684898909476837754803728501910896608) (355892212511741011775583802583853108932905490855627737863908383094047889260572846825265627958203125) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (355892212511741011775583802583853108932905490855627737863908383094047889260572846825265627958203125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (355892212511741011775583802583853108932905490855627737863908383094047889260572846825265627958203125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 355892212511741011775583802583853108932905490855627737863908383094047889260572846825265627958203125 + (2783021745704743807824412177462571850665412958781499355699606684898909476837754803728501910896608 : Int) * 3) * (355892212511741011775583802583853108932905490855627737863908383094047889260572846825265627958203125 : Int) = (121413759249618414399685679705413608161633909910657411977002401049581539230362037078817044563630983 : Int) * 3 * 355892212511741011775583802583853108932905490855627737863908383094047889260572846825265627958203125 := rfl
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS003G016082P04LogY ^ 2) * q11EdgeS003G016082P04LogH2)) = N3.frac (121413759249618414399685679705413608161633909910657411977002401049581539230362037078817044563630983) (355892212511741011775583802583853108932905490855627737863908383094047889260572846825265627958203125) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (355892212511741011775583802583853108932905490855627737863908383094047889260572846825265627958203125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (355892212511741011775583802583853108932905490855627737863908383094047889260572846825265627958203125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (121413759249618414399685679705413608161633909910657411977002401049581539230362037078817044563630983 : Int) * 355892212511741011775583802583853108932905490855627737863908383094047889260572846825265627958203125 = (121413759249618414399685679705413608161633909910657411977002401049581539230362037078817044563630983 : Int) * 355892212511741011775583802583853108932905490855627737863908383094047889260572846825265627958203125 := rfl
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS003G016082P04LogY ^ 2) * q11EdgeS003G016082P04LogH2)) = q11EdgeS003G016082P04LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G016082P04LogY ^ 2) 1 4 q11EdgeS003G016082P04LogH2 q11EdgeS003G016082P04LogH1 q11EdgeS003G016082P04LogH2_exact hBridge32
theorem q11EdgeS003G016082P04LogH0_exact : hsum (q11EdgeS003G016082P04LogY ^ 2) 0 6 = q11EdgeS003G016082P04LogH0 := by
  have hBridge1 : q11EdgeS003G016082P04LogY = N3.frac (-179436784631) (920074843145) := rfl
  have hInt2 : (920074843145 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (920074843145 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (846537716988296353491025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-179436784631 : Int) * (-179436784631 : Int) * (846537716988296353491025 : Int) = (32197559678711877806161 : Int) * 920074843145 * 920074843145 := rfl
  have hBridge6 : (q11EdgeS003G016082P04LogY * q11EdgeS003G016082P04LogY) = N3.frac (32197559678711877806161) (846537716988296353491025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G016082P04LogY ^ 2) = (q11EdgeS003G016082P04LogY * q11EdgeS003G016082P04LogY) := pow_two q11EdgeS003G016082P04LogY
  have hBridge8 : (q11EdgeS003G016082P04LogY ^ 2) = N3.frac (32197559678711877806161) (846537716988296353491025) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G016082P04LogH0 = N3.frac (305185407832859180310172394468023349884095226027090768980050373246908222573207150843730348082791988639526894708626222339388) (301276181073602835153238402072847066162161052382620682077631382961613588691866265375405091817453447381285539838879814453125) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G016082P04LogH1 = N3.frac (121413759249618414399685679705413608161633909910657411977002401049581539230362037078817044563630983) (355892212511741011775583802583853108932905490855627737863908383094047889260572846825265627958203125) := rfl
  have hInt19 : (846537716988296353491025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (355892212511741011775583802583853108932905490855627737863908383094047889260572846825265627958203125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (301276181073602835153238402072847066162161052382620682077631382961613588691866265375405091817453447381285539838879814453125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (32197559678711877806161 : Int) * (121413759249618414399685679705413608161633909910657411977002401049581539230362037078817044563630983 : Int) * (301276181073602835153238402072847066162161052382620682077631382961613588691866265375405091817453447381285539838879814453125 : Int) = (3909226759256345156933992395176283721934173644470086902418990285294633881340885468325256265338541258241354869746407886263 : Int) * 846537716988296353491025 * 355892212511741011775583802583853108932905490855627737863908383094047889260572846825265627958203125 := rfl
  have hBridge23 : ((q11EdgeS003G016082P04LogY ^ 2) * q11EdgeS003G016082P04LogH1) = N3.frac (3909226759256345156933992395176283721934173644470086902418990285294633881340885468325256265338541258241354869746407886263) (301276181073602835153238402072847066162161052382620682077631382961613588691866265375405091817453447381285539838879814453125) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (301276181073602835153238402072847066162161052382620682077631382961613588691866265375405091817453447381285539838879814453125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (301276181073602835153238402072847066162161052382620682077631382961613588691866265375405091817453447381285539838879814453125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 301276181073602835153238402072847066162161052382620682077631382961613588691866265375405091817453447381285539838879814453125 + (3909226759256345156933992395176283721934173644470086902418990285294633881340885468325256265338541258241354869746407886263 : Int) * 1) * (301276181073602835153238402072847066162161052382620682077631382961613588691866265375405091817453447381285539838879814453125 : Int) = (305185407832859180310172394468023349884095226027090768980050373246908222573207150843730348082791988639526894708626222339388 : Int) * 1 * 301276181073602835153238402072847066162161052382620682077631382961613588691866265375405091817453447381285539838879814453125 := rfl
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS003G016082P04LogY ^ 2) * q11EdgeS003G016082P04LogH1)) = N3.frac (305185407832859180310172394468023349884095226027090768980050373246908222573207150843730348082791988639526894708626222339388) (301276181073602835153238402072847066162161052382620682077631382961613588691866265375405091817453447381285539838879814453125) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (301276181073602835153238402072847066162161052382620682077631382961613588691866265375405091817453447381285539838879814453125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (301276181073602835153238402072847066162161052382620682077631382961613588691866265375405091817453447381285539838879814453125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (305185407832859180310172394468023349884095226027090768980050373246908222573207150843730348082791988639526894708626222339388 : Int) * 301276181073602835153238402072847066162161052382620682077631382961613588691866265375405091817453447381285539838879814453125 = (305185407832859180310172394468023349884095226027090768980050373246908222573207150843730348082791988639526894708626222339388 : Int) * 301276181073602835153238402072847066162161052382620682077631382961613588691866265375405091817453447381285539838879814453125 := rfl
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS003G016082P04LogY ^ 2) * q11EdgeS003G016082P04LogH1)) = q11EdgeS003G016082P04LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G016082P04LogY ^ 2) 0 5 q11EdgeS003G016082P04LogH1 q11EdgeS003G016082P04LogH0 q11EdgeS003G016082P04LogH1_exact hBridge32
theorem q11EdgeS003G016082P04LogP0_exact : (q11EdgeS003G016082P04LogY ^ 2) ^ (0 : Nat) = q11EdgeS003G016082P04LogP0 := by
  have hBridge1 : q11EdgeS003G016082P04LogP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS003G016082P04LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS003G016082P04LogP1_exact : (q11EdgeS003G016082P04LogY ^ 2) ^ (1 : Nat) = q11EdgeS003G016082P04LogP1 := by
  have hBridge1 : q11EdgeS003G016082P04LogP1 = N3.frac (32197559678711877806161) (846537716988296353491025) := rfl
  have hBridge2 : q11EdgeS003G016082P04LogP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS003G016082P04LogY = N3.frac (-179436784631) (920074843145) := rfl
  have hInt4 : (920074843145 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (920074843145 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (846537716988296353491025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-179436784631 : Int) * (-179436784631 : Int) * (846537716988296353491025 : Int) = (32197559678711877806161 : Int) * 920074843145 * 920074843145 := rfl
  have hBridge8 : (q11EdgeS003G016082P04LogY * q11EdgeS003G016082P04LogY) = N3.frac (32197559678711877806161) (846537716988296353491025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G016082P04LogY ^ 2) = (q11EdgeS003G016082P04LogY * q11EdgeS003G016082P04LogY) := pow_two q11EdgeS003G016082P04LogY
  have hBridge10 : (q11EdgeS003G016082P04LogY ^ 2) = N3.frac (32197559678711877806161) (846537716988296353491025) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (846537716988296353491025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (846537716988296353491025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) * (32197559678711877806161 : Int) * (846537716988296353491025 : Int) = (32197559678711877806161 : Int) * 1 * 846537716988296353491025 := rfl
  have hBridge15 : (q11EdgeS003G016082P04LogP0 * (q11EdgeS003G016082P04LogY ^ 2)) = N3.frac (32197559678711877806161) (846537716988296353491025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (846537716988296353491025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (846537716988296353491025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (32197559678711877806161 : Int) * 846537716988296353491025 = (32197559678711877806161 : Int) * 846537716988296353491025 := rfl
  have hBridge19 : (q11EdgeS003G016082P04LogP0 * (q11EdgeS003G016082P04LogY ^ 2)) = q11EdgeS003G016082P04LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G016082P04LogY ^ 2) 0 q11EdgeS003G016082P04LogP0 q11EdgeS003G016082P04LogP1 q11EdgeS003G016082P04LogP0_exact hBridge19
theorem q11EdgeS003G016082P04LogP2_exact : (q11EdgeS003G016082P04LogY ^ 2) ^ (2 : Nat) = q11EdgeS003G016082P04LogP2 := by
  have hBridge1 : q11EdgeS003G016082P04LogP2 = N3.frac (1036682849264212919979131797163220598289557921) (716626106283756932607571542321457042704755550625) := rfl
  have hBridge2 : q11EdgeS003G016082P04LogP1 = N3.frac (32197559678711877806161) (846537716988296353491025) := rfl
  have hBridge3 : q11EdgeS003G016082P04LogY = N3.frac (-179436784631) (920074843145) := rfl
  have hInt4 : (920074843145 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (920074843145 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (846537716988296353491025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-179436784631 : Int) * (-179436784631 : Int) * (846537716988296353491025 : Int) = (32197559678711877806161 : Int) * 920074843145 * 920074843145 := rfl
  have hBridge8 : (q11EdgeS003G016082P04LogY * q11EdgeS003G016082P04LogY) = N3.frac (32197559678711877806161) (846537716988296353491025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G016082P04LogY ^ 2) = (q11EdgeS003G016082P04LogY * q11EdgeS003G016082P04LogY) := pow_two q11EdgeS003G016082P04LogY
  have hBridge10 : (q11EdgeS003G016082P04LogY ^ 2) = N3.frac (32197559678711877806161) (846537716988296353491025) := hBridge9.trans hBridge8
  have hInt11 : (846537716988296353491025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (846537716988296353491025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (716626106283756932607571542321457042704755550625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (32197559678711877806161 : Int) * (32197559678711877806161 : Int) * (716626106283756932607571542321457042704755550625 : Int) = (1036682849264212919979131797163220598289557921 : Int) * 846537716988296353491025 * 846537716988296353491025 := rfl
  have hBridge15 : (q11EdgeS003G016082P04LogP1 * (q11EdgeS003G016082P04LogY ^ 2)) = N3.frac (1036682849264212919979131797163220598289557921) (716626106283756932607571542321457042704755550625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (716626106283756932607571542321457042704755550625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (716626106283756932607571542321457042704755550625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1036682849264212919979131797163220598289557921 : Int) * 716626106283756932607571542321457042704755550625 = (1036682849264212919979131797163220598289557921 : Int) * 716626106283756932607571542321457042704755550625 := rfl
  have hBridge19 : (q11EdgeS003G016082P04LogP1 * (q11EdgeS003G016082P04LogY ^ 2)) = q11EdgeS003G016082P04LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G016082P04LogY ^ 2) 1 q11EdgeS003G016082P04LogP1 q11EdgeS003G016082P04LogP2 q11EdgeS003G016082P04LogP1_exact hBridge19
theorem q11EdgeS003G016082P04LogP3_exact : (q11EdgeS003G016082P04LogY ^ 2) ^ (3 : Nat) = q11EdgeS003G016082P04LogP3 := by
  have hBridge1 : q11EdgeS003G016082P04LogP3 = N3.frac (33378657907081565393145677100313322509772936608382765799836020151281) (606651027947663809285488231215915066019912191684078483333296964870640625) := rfl
  have hBridge2 : q11EdgeS003G016082P04LogP2 = N3.frac (1036682849264212919979131797163220598289557921) (716626106283756932607571542321457042704755550625) := rfl
  have hBridge3 : q11EdgeS003G016082P04LogY = N3.frac (-179436784631) (920074843145) := rfl
  have hInt4 : (920074843145 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (920074843145 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (846537716988296353491025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-179436784631 : Int) * (-179436784631 : Int) * (846537716988296353491025 : Int) = (32197559678711877806161 : Int) * 920074843145 * 920074843145 := rfl
  have hBridge8 : (q11EdgeS003G016082P04LogY * q11EdgeS003G016082P04LogY) = N3.frac (32197559678711877806161) (846537716988296353491025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G016082P04LogY ^ 2) = (q11EdgeS003G016082P04LogY * q11EdgeS003G016082P04LogY) := pow_two q11EdgeS003G016082P04LogY
  have hBridge10 : (q11EdgeS003G016082P04LogY ^ 2) = N3.frac (32197559678711877806161) (846537716988296353491025) := hBridge9.trans hBridge8
  have hInt11 : (716626106283756932607571542321457042704755550625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (846537716988296353491025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (606651027947663809285488231215915066019912191684078483333296964870640625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1036682849264212919979131797163220598289557921 : Int) * (32197559678711877806161 : Int) * (606651027947663809285488231215915066019912191684078483333296964870640625 : Int) = (33378657907081565393145677100313322509772936608382765799836020151281 : Int) * 716626106283756932607571542321457042704755550625 * 846537716988296353491025 := rfl
  have hBridge15 : (q11EdgeS003G016082P04LogP2 * (q11EdgeS003G016082P04LogY ^ 2)) = N3.frac (33378657907081565393145677100313322509772936608382765799836020151281) (606651027947663809285488231215915066019912191684078483333296964870640625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (606651027947663809285488231215915066019912191684078483333296964870640625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (606651027947663809285488231215915066019912191684078483333296964870640625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (33378657907081565393145677100313322509772936608382765799836020151281 : Int) * 606651027947663809285488231215915066019912191684078483333296964870640625 = (33378657907081565393145677100313322509772936608382765799836020151281 : Int) * 606651027947663809285488231215915066019912191684078483333296964870640625 := rfl
  have hBridge19 : (q11EdgeS003G016082P04LogP2 * (q11EdgeS003G016082P04LogY ^ 2)) = q11EdgeS003G016082P04LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G016082P04LogY ^ 2) 2 q11EdgeS003G016082P04LogP2 q11EdgeS003G016082P04LogP3 q11EdgeS003G016082P04LogP2_exact hBridge19
theorem q11EdgeS003G016082P04LogP4_exact : (q11EdgeS003G016082P04LogY ^ 2) ^ (4 : Nat) = q11EdgeS003G016082P04LogP4 := by
  have hBridge1 : q11EdgeS003G016082P04LogP4 = N3.frac (1074711329958566806322959211143214398087726808631693033501943708754629312126357305613842241) (513552976207418487410654837783337819528002151306822132559752356557067661270667888636746937890625) := rfl
  have hBridge2 : q11EdgeS003G016082P04LogP3 = N3.frac (33378657907081565393145677100313322509772936608382765799836020151281) (606651027947663809285488231215915066019912191684078483333296964870640625) := rfl
  have hBridge3 : q11EdgeS003G016082P04LogY = N3.frac (-179436784631) (920074843145) := rfl
  have hInt4 : (920074843145 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (920074843145 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (846537716988296353491025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-179436784631 : Int) * (-179436784631 : Int) * (846537716988296353491025 : Int) = (32197559678711877806161 : Int) * 920074843145 * 920074843145 := rfl
  have hBridge8 : (q11EdgeS003G016082P04LogY * q11EdgeS003G016082P04LogY) = N3.frac (32197559678711877806161) (846537716988296353491025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G016082P04LogY ^ 2) = (q11EdgeS003G016082P04LogY * q11EdgeS003G016082P04LogY) := pow_two q11EdgeS003G016082P04LogY
  have hBridge10 : (q11EdgeS003G016082P04LogY ^ 2) = N3.frac (32197559678711877806161) (846537716988296353491025) := hBridge9.trans hBridge8
  have hInt11 : (606651027947663809285488231215915066019912191684078483333296964870640625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (846537716988296353491025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (513552976207418487410654837783337819528002151306822132559752356557067661270667888636746937890625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (33378657907081565393145677100313322509772936608382765799836020151281 : Int) * (32197559678711877806161 : Int) * (513552976207418487410654837783337819528002151306822132559752356557067661270667888636746937890625 : Int) = (1074711329958566806322959211143214398087726808631693033501943708754629312126357305613842241 : Int) * 606651027947663809285488231215915066019912191684078483333296964870640625 * 846537716988296353491025 := rfl
  have hBridge15 : (q11EdgeS003G016082P04LogP3 * (q11EdgeS003G016082P04LogY ^ 2)) = N3.frac (1074711329958566806322959211143214398087726808631693033501943708754629312126357305613842241) (513552976207418487410654837783337819528002151306822132559752356557067661270667888636746937890625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (513552976207418487410654837783337819528002151306822132559752356557067661270667888636746937890625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (513552976207418487410654837783337819528002151306822132559752356557067661270667888636746937890625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1074711329958566806322959211143214398087726808631693033501943708754629312126357305613842241 : Int) * 513552976207418487410654837783337819528002151306822132559752356557067661270667888636746937890625 = (1074711329958566806322959211143214398087726808631693033501943708754629312126357305613842241 : Int) * 513552976207418487410654837783337819528002151306822132559752356557067661270667888636746937890625 := rfl
  have hBridge19 : (q11EdgeS003G016082P04LogP3 * (q11EdgeS003G016082P04LogY ^ 2)) = q11EdgeS003G016082P04LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G016082P04LogY ^ 2) 3 q11EdgeS003G016082P04LogP3 q11EdgeS003G016082P04LogP4 q11EdgeS003G016082P04LogP3_exact hBridge19
theorem q11EdgeS003G016082P04LogP5_exact : (q11EdgeS003G016082P04LogY ^ 2) ^ (5 : Nat) = q11EdgeS003G016082P04LogP5 := by
  have hBridge1 : q11EdgeS003G016082P04LogP5 = N3.frac (34603082183728767157760622075456392573652551650771781042503921406568379098474039868422265730219555421957031846801) (434741964031172922299045313236431552903551302139423783661805747419355827838190859127568675061260385831580865568369140625) := rfl
  have hBridge2 : q11EdgeS003G016082P04LogP4 = N3.frac (1074711329958566806322959211143214398087726808631693033501943708754629312126357305613842241) (513552976207418487410654837783337819528002151306822132559752356557067661270667888636746937890625) := rfl
  have hBridge3 : q11EdgeS003G016082P04LogY = N3.frac (-179436784631) (920074843145) := rfl
  have hInt4 : (920074843145 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (920074843145 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (846537716988296353491025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-179436784631 : Int) * (-179436784631 : Int) * (846537716988296353491025 : Int) = (32197559678711877806161 : Int) * 920074843145 * 920074843145 := rfl
  have hBridge8 : (q11EdgeS003G016082P04LogY * q11EdgeS003G016082P04LogY) = N3.frac (32197559678711877806161) (846537716988296353491025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G016082P04LogY ^ 2) = (q11EdgeS003G016082P04LogY * q11EdgeS003G016082P04LogY) := pow_two q11EdgeS003G016082P04LogY
  have hBridge10 : (q11EdgeS003G016082P04LogY ^ 2) = N3.frac (32197559678711877806161) (846537716988296353491025) := hBridge9.trans hBridge8
  have hInt11 : (513552976207418487410654837783337819528002151306822132559752356557067661270667888636746937890625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (846537716988296353491025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (434741964031172922299045313236431552903551302139423783661805747419355827838190859127568675061260385831580865568369140625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1074711329958566806322959211143214398087726808631693033501943708754629312126357305613842241 : Int) * (32197559678711877806161 : Int) * (434741964031172922299045313236431552903551302139423783661805747419355827838190859127568675061260385831580865568369140625 : Int) = (34603082183728767157760622075456392573652551650771781042503921406568379098474039868422265730219555421957031846801 : Int) * 513552976207418487410654837783337819528002151306822132559752356557067661270667888636746937890625 * 846537716988296353491025 := rfl
  have hBridge15 : (q11EdgeS003G016082P04LogP4 * (q11EdgeS003G016082P04LogY ^ 2)) = N3.frac (34603082183728767157760622075456392573652551650771781042503921406568379098474039868422265730219555421957031846801) (434741964031172922299045313236431552903551302139423783661805747419355827838190859127568675061260385831580865568369140625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (434741964031172922299045313236431552903551302139423783661805747419355827838190859127568675061260385831580865568369140625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (434741964031172922299045313236431552903551302139423783661805747419355827838190859127568675061260385831580865568369140625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (34603082183728767157760622075456392573652551650771781042503921406568379098474039868422265730219555421957031846801 : Int) * 434741964031172922299045313236431552903551302139423783661805747419355827838190859127568675061260385831580865568369140625 = (34603082183728767157760622075456392573652551650771781042503921406568379098474039868422265730219555421957031846801 : Int) * 434741964031172922299045313236431552903551302139423783661805747419355827838190859127568675061260385831580865568369140625 := rfl
  have hBridge19 : (q11EdgeS003G016082P04LogP4 * (q11EdgeS003G016082P04LogY ^ 2)) = q11EdgeS003G016082P04LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G016082P04LogY ^ 2) 4 q11EdgeS003G016082P04LogP4 q11EdgeS003G016082P04LogP5 q11EdgeS003G016082P04LogP4_exact hBridge19
theorem q11EdgeS003G016082P04LogP6_exact : (q11EdgeS003G016082P04LogY ^ 2) ^ (6 : Nat) = q11EdgeS003G016082P04LogP6 := by
  have hBridge1 : q11EdgeS003G016082P04LogP6 = N3.frac (1114134803677978707358725690007843238005444565560856785954180218548031428275993200445332635037061675369483674233765275370385906125940961) (368025469709957176205613838756578877410502143002558839294403054903488545630958000846298834377466077026345326180229876768324800853140097900390625) := rfl
  have hBridge2 : q11EdgeS003G016082P04LogP5 = N3.frac (34603082183728767157760622075456392573652551650771781042503921406568379098474039868422265730219555421957031846801) (434741964031172922299045313236431552903551302139423783661805747419355827838190859127568675061260385831580865568369140625) := rfl
  have hBridge3 : q11EdgeS003G016082P04LogY = N3.frac (-179436784631) (920074843145) := rfl
  have hInt4 : (920074843145 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (920074843145 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (846537716988296353491025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-179436784631 : Int) * (-179436784631 : Int) * (846537716988296353491025 : Int) = (32197559678711877806161 : Int) * 920074843145 * 920074843145 := rfl
  have hBridge8 : (q11EdgeS003G016082P04LogY * q11EdgeS003G016082P04LogY) = N3.frac (32197559678711877806161) (846537716988296353491025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G016082P04LogY ^ 2) = (q11EdgeS003G016082P04LogY * q11EdgeS003G016082P04LogY) := pow_two q11EdgeS003G016082P04LogY
  have hBridge10 : (q11EdgeS003G016082P04LogY ^ 2) = N3.frac (32197559678711877806161) (846537716988296353491025) := hBridge9.trans hBridge8
  have hInt11 : (434741964031172922299045313236431552903551302139423783661805747419355827838190859127568675061260385831580865568369140625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (846537716988296353491025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (368025469709957176205613838756578877410502143002558839294403054903488545630958000846298834377466077026345326180229876768324800853140097900390625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (34603082183728767157760622075456392573652551650771781042503921406568379098474039868422265730219555421957031846801 : Int) * (32197559678711877806161 : Int) * (368025469709957176205613838756578877410502143002558839294403054903488545630958000846298834377466077026345326180229876768324800853140097900390625 : Int) = (1114134803677978707358725690007843238005444565560856785954180218548031428275993200445332635037061675369483674233765275370385906125940961 : Int) * 434741964031172922299045313236431552903551302139423783661805747419355827838190859127568675061260385831580865568369140625 * 846537716988296353491025 := rfl
  have hBridge15 : (q11EdgeS003G016082P04LogP5 * (q11EdgeS003G016082P04LogY ^ 2)) = N3.frac (1114134803677978707358725690007843238005444565560856785954180218548031428275993200445332635037061675369483674233765275370385906125940961) (368025469709957176205613838756578877410502143002558839294403054903488545630958000846298834377466077026345326180229876768324800853140097900390625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (368025469709957176205613838756578877410502143002558839294403054903488545630958000846298834377466077026345326180229876768324800853140097900390625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (368025469709957176205613838756578877410502143002558839294403054903488545630958000846298834377466077026345326180229876768324800853140097900390625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1114134803677978707358725690007843238005444565560856785954180218548031428275993200445332635037061675369483674233765275370385906125940961 : Int) * 368025469709957176205613838756578877410502143002558839294403054903488545630958000846298834377466077026345326180229876768324800853140097900390625 = (1114134803677978707358725690007843238005444565560856785954180218548031428275993200445332635037061675369483674233765275370385906125940961 : Int) * 368025469709957176205613838756578877410502143002558839294403054903488545630958000846298834377466077026345326180229876768324800853140097900390625 := rfl
  have hBridge19 : (q11EdgeS003G016082P04LogP5 * (q11EdgeS003G016082P04LogY ^ 2)) = q11EdgeS003G016082P04LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G016082P04LogY ^ 2) 5 q11EdgeS003G016082P04LogP5 q11EdgeS003G016082P04LogP6 q11EdgeS003G016082P04LogP5_exact hBridge19
def q11EdgeS003G016082P04LogPositive : QI := ⟨((1089819466259 : Rat) / 1099511627776), ((1089819468961 : Rat) / 1099511627776)⟩
theorem q11EdgeS003G016082P04LogPositive_exact : logPos q11EdgeS003G016082P04LogArgument q11EdgeS003G016082P04LogK = q11EdgeS003G016082P04LogPositive := by
  refine q11LogPos082_exact q11EdgeS003G016082P04LogArgument q11EdgeS003G016082P04LogK q11EdgeS003G016082P04LogDown q11EdgeS003G016082P04LogUp q11EdgeS003G016082P04LogY q11EdgeS003G016082P04LogH0 q11EdgeS003G016082P04LogP6 q11EdgeS003G016082P04LogPositive
    q11EdgeS003G016082P04LogDown_exact q11EdgeS003G016082P04LogUp_exact q11EdgeS003G016082P04LogY_exact q11EdgeS003G016082P04LogH0_exact q11EdgeS003G016082P04LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G016082P04LogDown = N3.frac (370319029257) (549755813888) := rfl
  have hBridge5 : q11EdgeS003G016082P04LogUp = N3.frac (740638058515) (1099511627776) := rfl
  have hBridge6 : q11EdgeS003G016082P04LogY = N3.frac (-179436784631) (920074843145) := rfl
  have hBridge7 : q11EdgeS003G016082P04LogH0 = N3.frac (305185407832859180310172394468023349884095226027090768980050373246908222573207150843730348082791988639526894708626222339388) (301276181073602835153238402072847066162161052382620682077631382961613588691866265375405091817453447381285539838879814453125) := rfl
  have hBridge8 : q11EdgeS003G016082P04LogP6 = N3.frac (1114134803677978707358725690007843238005444565560856785954180218548031428275993200445332635037061675369483674233765275370385906125940961) (368025469709957176205613838756578877410502143002558839294403054903488545630958000846298834377466077026345326180229876768324800853140097900390625) := rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : 0 < (549755813888 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 549755813887 rfl
  have hInt11 : (0 : Int) * 549755813888 < (370319029257 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 370319029256 rfl
  have hBridge12 : (0 : Rat) < q11EdgeS003G016082P04LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (920074843145 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 920074843144 rfl
  have hInt14 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt15 : (-179436784631 : Int) * 1 < (0 : Int) * 920074843145 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 179436784630 rfl
  have hBridge16 : q11EdgeS003G016082P04LogY < (0 : Rat) := by simpa only [hBridge6, hBridge1] using N3.lt hInt13 hInt14 hInt15
  have hBridge17 : (-q11EdgeS003G016082P04LogY) = N3.frac (179436784631) (920074843145) := (congrArg (fun a : Rat => -a) hBridge6).trans (N3.neg (-179436784631) (920074843145))
  have hInt18 : (920074843145 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (301276181073602835153238402072847066162161052382620682077631382961613588691866265375405091817453447381285539838879814453125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (277196635044619746253643114825965207262723767405167852586609607391536048171769399852592784394777803572675804075713993855465688330078125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (-179436784631 : Int) * (305185407832859180310172394468023349884095226027090768980050373246908222573207150843730348082791988639526894708626222339388 : Int) * (277196635044619746253643114825965207262723767405167852586609607391536048171769399852592784394777803572675804075713993855465688330078125 : Int) = (-54761488297828653182267599724640281649431553884918352084961474359836634920491584156895572405570609822682986099563976955791885544345828 : Int) * 920074843145 * 301276181073602835153238402072847066162161052382620682077631382961613588691866265375405091817453447381285539838879814453125 := rfl
  have hBridge22 : (q11EdgeS003G016082P04LogY * q11EdgeS003G016082P04LogH0) = N3.frac (-54761488297828653182267599724640281649431553884918352084961474359836634920491584156895572405570609822682986099563976955791885544345828) (277196635044619746253643114825965207262723767405167852586609607391536048171769399852592784394777803572675804075713993855465688330078125) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (277196635044619746253643114825965207262723767405167852586609607391536048171769399852592784394777803572675804075713993855465688330078125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (277196635044619746253643114825965207262723767405167852586609607391536048171769399852592784394777803572675804075713993855465688330078125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (2 : Int) * (-54761488297828653182267599724640281649431553884918352084961474359836634920491584156895572405570609822682986099563976955791885544345828 : Int) * (277196635044619746253643114825965207262723767405167852586609607391536048171769399852592784394777803572675804075713993855465688330078125 : Int) = (-109522976595657306364535199449280563298863107769836704169922948719673269840983168313791144811141219645365972199127953911583771088691656 : Int) * 1 * 277196635044619746253643114825965207262723767405167852586609607391536048171769399852592784394777803572675804075713993855465688330078125 := rfl
  have hBridge27 : ((2 : Rat) * (q11EdgeS003G016082P04LogY * q11EdgeS003G016082P04LogH0)) = N3.frac (-109522976595657306364535199449280563298863107769836704169922948719673269840983168313791144811141219645365972199127953911583771088691656) (277196635044619746253643114825965207262723767405167852586609607391536048171769399852592784394777803572675804075713993855465688330078125) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge22).trans (N3.mul hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (920074843145 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (368025469709957176205613838756578877410502143002558839294403054903488545630958000846298834377466077026345326180229876768324800853140097900390625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (338610976316753797542047278962400632470287942998765683397431153216736046734707857684741177293643434542573164017878865867659120649366237756411848131103515625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (179436784631 : Int) * (1114134803677978707358725690007843238005444565560856785954180218548031428275993200445332635037061675369483674233765275370385906125940961 : Int) * (338610976316753797542047278962400632470287942998765683397431153216736046734707857684741177293643434542573164017878865867659120649366237756411848131103515625 : Int) = (199916766817466931989731436496544235798792630515952818825095101709763626924578715535929565322300960546338079403154703664842344592878251781178170391 : Int) * 920074843145 * 368025469709957176205613838756578877410502143002558839294403054903488545630958000846298834377466077026345326180229876768324800853140097900390625 := rfl
  have hBridge32 : ((-q11EdgeS003G016082P04LogY) * q11EdgeS003G016082P04LogP6) = N3.frac (199916766817466931989731436496544235798792630515952818825095101709763626924578715535929565322300960546338079403154703664842344592878251781178170391) (338610976316753797542047278962400632470287942998765683397431153216736046734707857684741177293643434542573164017878865867659120649366237756411848131103515625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge8).trans (N3.mul hInt28 hInt29 hInt30 hInt31)
  have hInt33 : (920074843145 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (920074843145 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (846537716988296353491025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (-179436784631 : Int) * (-179436784631 : Int) * (846537716988296353491025 : Int) = (32197559678711877806161 : Int) * 920074843145 * 920074843145 := rfl
  have hBridge37 : (q11EdgeS003G016082P04LogY * q11EdgeS003G016082P04LogY) = N3.frac (32197559678711877806161) (846537716988296353491025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt33 hInt34 hInt35 hInt36)
  have hBridge38 : (q11EdgeS003G016082P04LogY ^ 2) = (q11EdgeS003G016082P04LogY * q11EdgeS003G016082P04LogY) := pow_two q11EdgeS003G016082P04LogY
  have hBridge39 : (q11EdgeS003G016082P04LogY ^ 2) = N3.frac (32197559678711877806161) (846537716988296353491025) := hBridge38.trans hBridge37
  have hInt40 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (846537716988296353491025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : (846537716988296353491025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt43 : ((1 : Int) * 846537716988296353491025 - (32197559678711877806161 : Int) * 1) * (846537716988296353491025 : Int) = (814340157309584475684864 : Int) * 1 * 846537716988296353491025 := rfl
  have hBridge44 : ((1 : Rat) - (q11EdgeS003G016082P04LogY ^ 2)) = N3.frac (814340157309584475684864) (846537716988296353491025) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge39).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (338610976316753797542047278962400632470287942998765683397431153216736046734707857684741177293643434542573164017878865867659120649366237756411848131103515625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (846537716988296353491025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (325732108784881848616723085037678662334603472218213898983638637735941745263346125710223764026913707572553476123467882336705314376964282575434547200000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt48 : (814340157309584475684864 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (199916766817466931989731436496544235798792630515952818825095101709763626924578715535929565322300960546338079403154703664842344592878251781178170391 : Int) * 846537716988296353491025 * (325732108784881848616723085037678662334603472218213898983638637735941745263346125710223764026913707572553476123467882336705314376964282575434547200000000000 : Int) = (199916766817466931989731436496544235798792630515952818825095101709763626924578715535929565322300960546338079403154703664842344592878251781178170391 : Int) * 338610976316753797542047278962400632470287942998765683397431153216736046734707857684741177293643434542573164017878865867659120649366237756411848131103515625 * (814340157309584475684864 : Int) := rfl
  have hBridge50 : (((-q11EdgeS003G016082P04LogY) * q11EdgeS003G016082P04LogP6) / ((1 : Rat) - (q11EdgeS003G016082P04LogY ^ 2))) = N3.frac (199916766817466931989731436496544235798792630515952818825095101709763626924578715535929565322300960546338079403154703664842344592878251781178170391) (325732108784881848616723085037678662334603472218213898983638637735941745263346125710223764026913707572553476123467882336705314376964282575434547200000000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge32 hBridge44).trans (N3.div hInt45 hInt48 hInt46 hInt47 hInt49)
  have hInt51 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt52 : (325732108784881848616723085037678662334603472218213898983638637735941745263346125710223764026913707572553476123467882336705314376964282575434547200000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt53 : (162866054392440924308361542518839331167301736109106949491819318867970872631673062855111882013456853786276738061733941168352657188482141287717273600000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (2 : Int) * (199916766817466931989731436496544235798792630515952818825095101709763626924578715535929565322300960546338079403154703664842344592878251781178170391 : Int) * (162866054392440924308361542518839331167301736109106949491819318867970872631673062855111882013456853786276738061733941168352657188482141287717273600000000000 : Int) = (199916766817466931989731436496544235798792630515952818825095101709763626924578715535929565322300960546338079403154703664842344592878251781178170391 : Int) * 1 * 325732108784881848616723085037678662334603472218213898983638637735941745263346125710223764026913707572553476123467882336705314376964282575434547200000000000 := rfl
  have hBridge55 : ((2 : Rat) * (((-q11EdgeS003G016082P04LogY) * q11EdgeS003G016082P04LogP6) / ((1 : Rat) - (q11EdgeS003G016082P04LogY ^ 2)))) = N3.frac (199916766817466931989731436496544235798792630515952818825095101709763626924578715535929565322300960546338079403154703664842344592878251781178170391) (162866054392440924308361542518839331167301736109106949491819318867970872631673062855111882013456853786276738061733941168352657188482141287717273600000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge50).trans (N3.mul hInt51 hInt52 hInt53 hInt54)
  have hInt56 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge57 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt56
  have hBridge58 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge60 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge61 : (q11EdgeS003G016082P04LogK : Rat) = (2 : Rat) := by simp only [q11EdgeS003G016082P04LogK, Int.cast_ofNat]
  have hBridge62 : (q11EdgeS003G016082P04LogK : Rat) = N3.frac (2) (1) := hBridge61.trans hBridge60
  have hInt63 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt64 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt65 : (0 : Int) * 1 ≤ (2 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hBridge66 : (0 : Rat) ≤ (q11EdgeS003G016082P04LogK : Rat) := by simpa only [hBridge1, hBridge62] using N3.le hInt63 hInt64 hInt65
  have hInt67 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt68 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : ((740638058515 : Int) * 549755813888 - (370319029257 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 549755813888 := rfl
  have hBridge71 : (q11EdgeS003G016082P04LogUp - q11EdgeS003G016082P04LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt67 hInt68 hInt69 hInt70)
  have hInt72 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt73 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (740638058514 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (370319029257 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : (1 : Int) * 549755813888 * (740638058514 : Int) = (1 : Int) * 1099511627776 * (370319029257 : Int) := rfl
  have hBridge77 : ((q11EdgeS003G016082P04LogUp - q11EdgeS003G016082P04LogDown) / q11EdgeS003G016082P04LogDown) = N3.frac (1) (740638058514) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge71 hBridge4).trans (N3.div hInt72 hInt75 hInt73 hInt74 hInt76)
  have hInt78 : (277196635044619746253643114825965207262723767405167852586609607391536048171769399852592784394777803572675804075713993855465688330078125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt79 : (162866054392440924308361542518839331167301736109106949491819318867970872631673062855111882013456853786276738061733941168352657188482141287717273600000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt80 : (7524411712930770703046303264370377099929340208240741066522052531700254315583295503906168949021706644925985298452108081977892762107874927492538040320000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt81 : ((-109522976595657306364535199449280563298863107769836704169922948719673269840983168313791144811141219645365972199127953911583771088691656 : Int) * 162866054392440924308361542518839331167301736109106949491819318867970872631673062855111882013456853786276738061733941168352657188482141287717273600000000000 - (199916766817466931989731436496544235798792630515952818825095101709763626924578715535929565322300960546338079403154703664842344592878251781178170391 : Int) * 277196635044619746253643114825965207262723767405167852586609607391536048171769399852592784394777803572675804075713993855465688330078125) * (7524411712930770703046303264370377099929340208240741066522052531700254315583295503906168949021706644925985298452108081977892762107874927492538040320000000000 : Int) = (-2972965275566871615897135320110275074820725969071273815070470532190694731840135566789354259538320570065010955834260074718528526673804629869164717707975548557 : Int) * 277196635044619746253643114825965207262723767405167852586609607391536048171769399852592784394777803572675804075713993855465688330078125 * 162866054392440924308361542518839331167301736109106949491819318867970872631673062855111882013456853786276738061733941168352657188482141287717273600000000000 := rfl
  have hBridge82 : (((2 : Rat) * (q11EdgeS003G016082P04LogY * q11EdgeS003G016082P04LogH0)) - ((2 : Rat) * (((-q11EdgeS003G016082P04LogY) * q11EdgeS003G016082P04LogP6) / ((1 : Rat) - (q11EdgeS003G016082P04LogY ^ 2))))) = N3.frac (-2972965275566871615897135320110275074820725969071273815070470532190694731840135566789354259538320570065010955834260074718528526673804629869164717707975548557) (7524411712930770703046303264370377099929340208240741066522052531700254315583295503906168949021706644925985298452108081977892762107874927492538040320000000000) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge27 hBridge55).trans (N3.sub hInt78 hInt79 hInt80 hInt81)
  have hInt83 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt84 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt85 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt86 : (2 : Int) * (693147180559945309417 : Int) * (500000000000000000000 : Int) = (693147180559945309417 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge87 : ((q11EdgeS003G016082P04LogK : Rat) * L2.lo) = N3.frac (693147180559945309417) (500000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge58).trans (N3.mul hInt83 hInt84 hInt85 hInt86)
  have hInt88 : (7524411712930770703046303264370377099929340208240741066522052531700254315583295503906168949021706644925985298452108081977892762107874927492538040320000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt90 : (367402915670447788234682776580584819332487314855504934888772096274426480253090600776668405713950519771776625900981839940326795024798580443971584000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt91 : ((-2972965275566871615897135320110275074820725969071273815070470532190694731840135566789354259538320570065010955834260074718528526673804629869164717707975548557 : Int) * 500000000000000000000 + (693147180559945309417 : Int) * 7524411712930770703046303264370377099929340208240741066522052531700254315583295503906168949021706644925985298452108081977892762107874927492538040320000000000) * (367402915670447788234682776580584819332487314855504934888772096274426480253090600776668405713950519771776625900981839940326795024798580443971584000000000000000000000 : Int) = (364164270156909812975831468582570774491027864939057720270970588260118535461538149812640705822273841697289039762587190988699187322228477625167349047235564088586447431 : Int) * 7524411712930770703046303264370377099929340208240741066522052531700254315583295503906168949021706644925985298452108081977892762107874927492538040320000000000 * 500000000000000000000 := rfl
  have hBridge92 : ((((2 : Rat) * (q11EdgeS003G016082P04LogY * q11EdgeS003G016082P04LogH0)) - ((2 : Rat) * (((-q11EdgeS003G016082P04LogY) * q11EdgeS003G016082P04LogP6) / ((1 : Rat) - (q11EdgeS003G016082P04LogY ^ 2))))) + ((q11EdgeS003G016082P04LogK : Rat) * L2.lo)) = N3.frac (364164270156909812975831468582570774491027864939057720270970588260118535461538149812640705822273841697289039762587190988699187322228477625167349047235564088586447431) (367402915670447788234682776580584819332487314855504934888772096274426480253090600776668405713950519771776625900981839940326795024798580443971584000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge82 hBridge87).trans (N3.add hInt88 hInt89 hInt90 hInt91)
  have hInt93 : (277196635044619746253643114825965207262723767405167852586609607391536048171769399852592784394777803572675804075713993855465688330078125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (162866054392440924308361542518839331167301736109106949491819318867970872631673062855111882013456853786276738061733941168352657188482141287717273600000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt95 : (37622058564653853515231516321851885499646701041203705332610262658501271577916477519530844745108533224629926492260540409889463810539374637462690201600000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt96 : ((-109522976595657306364535199449280563298863107769836704169922948719673269840983168313791144811141219645365972199127953911583771088691656 : Int) * 162866054392440924308361542518839331167301736109106949491819318867970872631673062855111882013456853786276738061733941168352657188482141287717273600000000000 + (199916766817466931989731436496544235798792630515952818825095101709763626924578715535929565322300960546338079403154703664842344592878251781178170391 : Int) * 277196635044619746253643114825965207262723767405167852586609607391536048171769399852592784394777803572675804075713993855465688330078125) * (37622058564653853515231516321851885499646701041203705332610262658501271577916477519530844745108533224629926492260540409889463810539374637462690201600000000000 : Int) = (-14864826285472811809815954021295451712700192906314173776982150363759536669289882194791404720092143671422011006763107689335169540211859947436071265635563022143 : Int) * 277196635044619746253643114825965207262723767405167852586609607391536048171769399852592784394777803572675804075713993855465688330078125 * 162866054392440924308361542518839331167301736109106949491819318867970872631673062855111882013456853786276738061733941168352657188482141287717273600000000000 := rfl
  have hBridge97 : (((2 : Rat) * (q11EdgeS003G016082P04LogY * q11EdgeS003G016082P04LogH0)) + ((2 : Rat) * (((-q11EdgeS003G016082P04LogY) * q11EdgeS003G016082P04LogP6) / ((1 : Rat) - (q11EdgeS003G016082P04LogY ^ 2))))) = N3.frac (-14864826285472811809815954021295451712700192906314173776982150363759536669289882194791404720092143671422011006763107689335169540211859947436071265635563022143) (37622058564653853515231516321851885499646701041203705332610262658501271577916477519530844745108533224629926492260540409889463810539374637462690201600000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge27 hBridge55).trans (N3.add hInt93 hInt94 hInt95 hInt96)
  have hInt98 : (37622058564653853515231516321851885499646701041203705332610262658501271577916477519530844745108533224629926492260540409889463810539374637462690201600000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (740638058514 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt100 : (37622058564653853515231516321851885499646701041203705332610262658501271577916477519530844745108533224629926492260540409889463810539374637462690201600000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt101 : ((-14864826285472811809815954021295451712700192906314173776982150363759536669289882194791404720092143671422011006763107689335169540211859947436071265635563022143 : Int) * 740638058514 + (1 : Int) * 37622058564653853515231516321851885499646701041203705332610262658501271577916477519530844745108533224629926492260540409889463810539374637462690201600000000000) * (37622058564653853515231516321851885499646701041203705332610262658501271577916477519530844745108533224629926492260540409889463810539374637462690201600000000000 : Int) = (-14864826285422014989247297410696402509541447592316210672517633810874201745715864181176350633145138520284681947796436562392633215456285757261017851235563022143 : Int) * 37622058564653853515231516321851885499646701041203705332610262658501271577916477519530844745108533224629926492260540409889463810539374637462690201600000000000 * 740638058514 := rfl
  have hBridge102 : ((((2 : Rat) * (q11EdgeS003G016082P04LogY * q11EdgeS003G016082P04LogH0)) + ((2 : Rat) * (((-q11EdgeS003G016082P04LogY) * q11EdgeS003G016082P04LogP6) / ((1 : Rat) - (q11EdgeS003G016082P04LogY ^ 2))))) + ((q11EdgeS003G016082P04LogUp - q11EdgeS003G016082P04LogDown) / q11EdgeS003G016082P04LogDown)) = N3.frac (-14864826285422014989247297410696402509541447592316210672517633810874201745715864181176350633145138520284681947796436562392633215456285757261017851235563022143) (37622058564653853515231516321851885499646701041203705332610262658501271577916477519530844745108533224629926492260540409889463810539374637462690201600000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge97 hBridge77).trans (N3.add hInt98 hInt99 hInt100 hInt101)
  have hInt103 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt105 : (250000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt106 : (2 : Int) * (693147180559945309418 : Int) * (250000000000000000000 : Int) = (346573590279972654709 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge107 : ((q11EdgeS003G016082P04LogK : Rat) * L2.hi) = N3.frac (346573590279972654709) (250000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge59).trans (N3.mul hInt103 hInt104 hInt105 hInt106)
  have hInt108 : (37622058564653853515231516321851885499646701041203705332610262658501271577916477519530844745108533224629926492260540409889463810539374637462690201600000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (250000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt110 : (367402915670447788234682776580584819332487314855504934888772096274426480253090600776668405713950519771776625900981839940326795024798580443971584000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt111 : ((-14864826285422014989247297410696402509541447592316210672517633810874201745715864181176350633145138520284681947796436562392633215456285757261017851235563022143 : Int) * 250000000000000000000 + (346573590279972654709 : Int) * 37622058564653853515231516321851885499646701041203705332610262658501271577916477519530844745108533224629926492260540409889463810539374637462690201600000000000) * (367402915670447788234682776580584819332487314855504934888772096274426480253090600776668405713950519771776625900981839940326795024798580443971584000000000000000000000 : Int) = (364164271059374100967175446189839139447987291557064186812318364160134935111440827333025698084991588621892892505410246434492832545834517399626183665647609693243921849 : Int) * 37622058564653853515231516321851885499646701041203705332610262658501271577916477519530844745108533224629926492260540409889463810539374637462690201600000000000 * 250000000000000000000 := rfl
  have hBridge112 : (((((2 : Rat) * (q11EdgeS003G016082P04LogY * q11EdgeS003G016082P04LogH0)) + ((2 : Rat) * (((-q11EdgeS003G016082P04LogY) * q11EdgeS003G016082P04LogP6) / ((1 : Rat) - (q11EdgeS003G016082P04LogY ^ 2))))) + ((q11EdgeS003G016082P04LogUp - q11EdgeS003G016082P04LogDown) / q11EdgeS003G016082P04LogDown)) + ((q11EdgeS003G016082P04LogK : Rat) * L2.hi)) = N3.frac (364164271059374100967175446189839139447987291557064186812318364160134935111440827333025698084991588621892892505410246434492832545834517399626183665647609693243921849) (367402915670447788234682776580584819332487314855504934888772096274426480253090600776668405713950519771776625900981839940326795024798580443971584000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge102 hBridge107).trans (N3.add hInt108 hInt109 hInt110 hInt111)
  have hInt113 : 0 < (367402915670447788234682776580584819332487314855504934888772096274426480253090600776668405713950519771776625900981839940326795024798580443971584000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt114 : (1089819466259 : Int) * 367402915670447788234682776580584819332487314855504934888772096274426480253090600776668405713950519771776625900981839940326795024798580443971584000000000000000000000 ≤ (364164270156909812975831468582570774491027864939057720270970588260118535461538149812640705822273841697289039762587190988699187322228477625167349047235564088586447431 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 115131685635141163033902816345795551802763206332389803615177527265788767621519104279850954197985824146287161293326109509690453000159806289953527959254677751863443456 rfl
  have hInt115 : (364164270156909812975831468582570774491027864939057720270970588260118535461538149812640705822273841697289039762587190988699187322228477625167349047235564088586447431 : Int) * 1099511627776 < ((1089819466259 : Int)+1) * 367402915670447788234682776580584819332487314855504934888772096274426480253090600776668405713950519771776625900981839940326795024798580443971584000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 252271230035306625200779960234789267529724108523115131273594569008637712631571496496817451515964695625489464607655730430636342024638774154018056040745322248136556543 rfl
  have hBridge116 : (rdn ((((2 : Rat) * (q11EdgeS003G016082P04LogY * q11EdgeS003G016082P04LogH0)) - ((2 : Rat) * (((-q11EdgeS003G016082P04LogY) * q11EdgeS003G016082P04LogP6) / ((1 : Rat) - (q11EdgeS003G016082P04LogY ^ 2))))) + ((q11EdgeS003G016082P04LogK : Rat) * L2.lo))) = N3.frac (1089819466259) 1099511627776 := root129_rdn_cert (1089819466259 : Int) hInt113 hBridge92 hInt114 hInt115
  have hInt117 : 0 < (367402915670447788234682776580584819332487314855504934888772096274426480253090600776668405713950519771776625900981839940326795024798580443971584000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt118 : ((1089819468961 : Int)-1) * 367402915670447788234682776580584819332487314855504934888772096274426480253090600776668405713950519771776625900981839940326795024798580443971584000000000000000000000 < (364164271059374100967175446189839139447987291557064186812318364160134935111440827333025698084991588621892892505410246434492832545834517399626183665647609693243921849 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 29834758827131358057856874882693875106438360584934557786040494199315084443112671480442479532031993800000597487848622690741383979427187916913227022140542012121677823 rfl
  have hInt119 : (364164271059374100967175446189839139447987291557064186812318364160134935111440827333025698084991588621892892505410246434492832545834517399626183665647609693243921849 : Int) * 1099511627776 ≤ (1089819468961 : Int) * 367402915670447788234682776580584819332487314855504934888772096274426480253090600776668405713950519771776625900981839940326795024798580443971584000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 337568156843316430176825901697890944226048954270570377102731602075111395809977929296225926181918525971776028413133217249585411045371392527058356977859457987878322176 rfl
  have hBridge120 : (rup (((((2 : Rat) * (q11EdgeS003G016082P04LogY * q11EdgeS003G016082P04LogH0)) + ((2 : Rat) * (((-q11EdgeS003G016082P04LogY) * q11EdgeS003G016082P04LogP6) / ((1 : Rat) - (q11EdgeS003G016082P04LogY ^ 2))))) + ((q11EdgeS003G016082P04LogUp - q11EdgeS003G016082P04LogDown) / q11EdgeS003G016082P04LogDown)) + ((q11EdgeS003G016082P04LogK : Rat) * L2.hi))) = N3.frac (1089819468961) 1099511627776 := root129_rup_cert (1089819468961 : Int) hInt117 hBridge112 hInt118 hInt119
  have hBridge121 : q11EdgeS003G016082P04LogPositive.lo = N3.frac (1089819466259) (1099511627776) := rfl
  have hBridge122 : q11EdgeS003G016082P04LogPositive.hi = N3.frac (1089819468961) (1099511627776) := rfl
  have hInt123 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt124 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt125 : (1089819466259 : Int) * 1099511627776 = (1089819466259 : Int) * 1099511627776 := rfl
  have hBridge126 : (rdn ((((2 : Rat) * (q11EdgeS003G016082P04LogY * q11EdgeS003G016082P04LogH0)) - ((2 : Rat) * (((-q11EdgeS003G016082P04LogY) * q11EdgeS003G016082P04LogP6) / ((1 : Rat) - (q11EdgeS003G016082P04LogY ^ 2))))) + ((q11EdgeS003G016082P04LogK : Rat) * L2.lo))) = q11EdgeS003G016082P04LogPositive.lo := by simpa only [hBridge116, hBridge121] using N3.eq hInt123 hInt124 hInt125
  have hInt127 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt128 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt129 : (1089819468961 : Int) * 1099511627776 = (1089819468961 : Int) * 1099511627776 := rfl
  have hBridge130 : (rup (((((2 : Rat) * (q11EdgeS003G016082P04LogY * q11EdgeS003G016082P04LogH0)) + ((2 : Rat) * (((-q11EdgeS003G016082P04LogY) * q11EdgeS003G016082P04LogP6) / ((1 : Rat) - (q11EdgeS003G016082P04LogY ^ 2))))) + ((q11EdgeS003G016082P04LogUp - q11EdgeS003G016082P04LogDown) / q11EdgeS003G016082P04LogDown)) + ((q11EdgeS003G016082P04LogK : Rat) * L2.hi))) = q11EdgeS003G016082P04LogPositive.hi := by simpa only [hBridge120, hBridge122] using N3.eq hInt127 hInt128 hInt129
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge66, abs_of_neg hBridge16]
  exact ⟨hBridge126, hBridge130⟩
def q11EdgeS003G016082P04LogValue : QI := ⟨((1089819466259 : Rat) / 1099511627776), ((1089819468961 : Rat) / 1099511627776)⟩
theorem q11EdgeS003G016082P04LogValue_exact : logI q11EdgeS003G016082P04LogArgument = q11EdgeS003G016082P04LogValue := by
  refine q11LogI082_exact q11EdgeS003G016082P04LogArgument q11EdgeS003G016082P04LogK q11EdgeS003G016082P04LogPositive q11EdgeS003G016082P04LogValue q11EdgeS003G016082P04LogK_exact q11EdgeS003G016082P04LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G016082P04LogArgument = N3.frac (16962534985233264125068137147116658437321) (6295417929987668396101649332458025000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (6295417929987668396101649332458025000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 6295417929987668396101649332458024999999 rfl
  have hInt7 : (0 : Int) * 6295417929987668396101649332458025000000 < (16962534985233264125068137147116658437321 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 16962534985233264125068137147116658437320 rfl
  have hBridge8 : (0 : Rat) < q11EdgeS003G016082P04LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS003G016082P04LogPositive.lo = N3.frac (1089819466259) (1099511627776) := rfl
  have hBridge10 : q11EdgeS003G016082P04LogPositive.hi = N3.frac (1089819468961) (1099511627776) := rfl
  have hBridge11 : q11EdgeS003G016082P04LogValue.lo = N3.frac (1089819466259) (1099511627776) := rfl
  have hBridge12 : q11EdgeS003G016082P04LogValue.hi = N3.frac (1089819468961) (1099511627776) := rfl
  have hInt13 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1089819466259 : Int) * 1099511627776 = (1089819466259 : Int) * 1099511627776 := rfl
  have hBridge16 : q11EdgeS003G016082P04LogPositive.lo = q11EdgeS003G016082P04LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1089819468961 : Int) * 1099511627776 = (1089819468961 : Int) * 1099511627776 := rfl
  have hBridge20 : q11EdgeS003G016082P04LogPositive.hi = q11EdgeS003G016082P04LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS003G016082P04AtanMagnitude : Rat := ((128309203487699631139 : Rat) / 22344647806250000000)
def q11EdgeS003G016082P04AtanReduced : Rat := ((22344647806250000000 : Rat) / 128309203487699631139)
def q11EdgeS003G016082P04AtanRatio : Rat := ((-38930612262699631139 : Rat) / 535581461757048524556)
def q11EdgeS003G016082P04AtanDown : Rat := ((-9990231159 : Rat) / 137438953472)
def q11EdgeS003G016082P04AtanUp : Rat := ((-79921849271 : Rat) / 1099511627776)
def q11EdgeS003G016082P04AtanIndex : Nat := 1
theorem q11EdgeS003G016082P04AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS003G016082P04AtanArgument = q11EdgeS003G016082P04AtanMagnitude := by
  have hBridge1 : q11EdgeS003G016082P04AtanArgument = N3.frac (128309203487699631139) (22344647806250000000) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (22344647806250000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 22344647806249999999 rfl
  have hInt5 : (0 : Int) * 22344647806250000000 ≤ (128309203487699631139 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 128309203487699631139 rfl
  have hBridge6 : (0 : Rat) ≤ q11EdgeS003G016082P04AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS003G016082P04AtanMagnitude = N3.frac (128309203487699631139) (22344647806250000000) := rfl
  have hInt8 : (22344647806250000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (22344647806250000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (128309203487699631139 : Int) * 22344647806250000000 = (128309203487699631139 : Int) * 22344647806250000000 := rfl
  have hBridge11 : q11EdgeS003G016082P04AtanArgument = q11EdgeS003G016082P04AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS003G016082P04AtanReduced_exact : q11AtanPArg082 q11EdgeS003G016082P04AtanMagnitude = q11EdgeS003G016082P04AtanReduced := by
  have hBridge1 : q11EdgeS003G016082P04AtanMagnitude = N3.frac (128309203487699631139) (22344647806250000000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (22344647806250000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 22344647806249999999 rfl
  have hInt5 : (1 : Int) * 22344647806250000000 < (128309203487699631139 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 105964555681449631138 rfl
  have hBridge6 : (1 : Rat) < q11EdgeS003G016082P04AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (22344647806250000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (128309203487699631139 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (128309203487699631139 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) * 22344647806250000000 * (128309203487699631139 : Int) = (22344647806250000000 : Int) * 1 * (128309203487699631139 : Int) := rfl
  have hBridge12 : ((1 : Rat) / q11EdgeS003G016082P04AtanMagnitude) = N3.frac (22344647806250000000) (128309203487699631139) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS003G016082P04AtanReduced = N3.frac (22344647806250000000) (128309203487699631139) := rfl
  have hInt14 : (128309203487699631139 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (128309203487699631139 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (22344647806250000000 : Int) * 128309203487699631139 = (22344647806250000000 : Int) * 128309203487699631139 := rfl
  have hBridge17 : ((1 : Rat) / q11EdgeS003G016082P04AtanMagnitude) = q11EdgeS003G016082P04AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS003G016082P04AtanIndex_exact : atIdx q11EdgeS003G016082P04AtanReduced = q11EdgeS003G016082P04AtanIndex := by
  have hBridge1 : q11EdgeS003G016082P04AtanReduced = N3.frac (22344647806250000000) (128309203487699631139) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt11 : 0 < (128309203487699631139 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 128309203487699631138 rfl
  have hInt12 : (1 : Int) * 128309203487699631139 ≤ (22344647806250000000 : Int) * 8 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 50447978962300368861 rfl
  have hBridge13 : ((1 : Rat) / (8 : Rat)) ≤ q11EdgeS003G016082P04AtanReduced := by simpa only [hBridge9, hBridge1] using N3.le hInt10 hInt11 hInt12
  have hBridge14 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hBridge15 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (3 : Int) * 1 * (8 : Int) = (3 : Int) * 1 * (8 : Int) := rfl
  have hBridge21 : ((3 : Rat) / (8 : Rat)) = N3.frac (3) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge14 hBridge15).trans (N3.div hInt16 hInt19 hInt17 hInt18 hInt20)
  have hInt22 : 0 < (128309203487699631139 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 128309203487699631138 rfl
  have hInt23 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt24 : (22344647806250000000 : Int) * 8 < (3 : Int) * 128309203487699631139 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 206170428013098893416 rfl
  have hBridge25 : q11EdgeS003G016082P04AtanReduced < ((3 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge21] using N3.lt hInt22 hInt23 hInt24
  simp only [atIdx, if_neg (not_lt_of_ge hBridge13), if_pos hBridge25, q11EdgeS003G016082P04AtanIndex]
theorem q11EdgeS003G016082P04AtanRatio_exact : (q11EdgeS003G016082P04AtanReduced - (q11EdgeS003G016082P04AtanIndex : Rat) / 4) / (1 + q11EdgeS003G016082P04AtanReduced * ((q11EdgeS003G016082P04AtanIndex : Rat) / 4)) = q11EdgeS003G016082P04AtanRatio := by
  have hBridge1 : q11EdgeS003G016082P04AtanReduced = N3.frac (22344647806250000000) (128309203487699631139) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (q11EdgeS003G016082P04AtanIndex : Rat) = (1 : Rat) := by simp only [q11EdgeS003G016082P04AtanIndex, Nat.cast_one]
  have hBridge4 : (q11EdgeS003G016082P04AtanIndex : Rat) = N3.frac (1) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) * 1 * (4 : Int) = (1 : Int) * 1 * (4 : Int) := rfl
  have hBridge11 : ((q11EdgeS003G016082P04AtanIndex : Rat) / (4 : Rat)) = N3.frac (1) (4) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (128309203487699631139 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (513236813950798524556 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : ((22344647806250000000 : Int) * 4 - (1 : Int) * 128309203487699631139) * (513236813950798524556 : Int) = (-38930612262699631139 : Int) * 128309203487699631139 * 4 := rfl
  have hBridge16 : (q11EdgeS003G016082P04AtanReduced - ((q11EdgeS003G016082P04AtanIndex : Rat) / (4 : Rat))) = N3.frac (-38930612262699631139) (513236813950798524556) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (128309203487699631139 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (128309203487699631139 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (22344647806250000000 : Int) * (1 : Int) * (128309203487699631139 : Int) = (5586161951562500000 : Int) * 128309203487699631139 * 4 := rfl
  have hBridge22 : (q11EdgeS003G016082P04AtanReduced * ((q11EdgeS003G016082P04AtanIndex : Rat) / (4 : Rat))) = N3.frac (5586161951562500000) (128309203487699631139) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (128309203487699631139 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (128309203487699631139 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : ((1 : Int) * 128309203487699631139 + (5586161951562500000 : Int) * 1) * (128309203487699631139 : Int) = (133895365439262131139 : Int) * 1 * 128309203487699631139 := rfl
  have hBridge27 : ((1 : Rat) + (q11EdgeS003G016082P04AtanReduced * ((q11EdgeS003G016082P04AtanIndex : Rat) / (4 : Rat)))) = N3.frac (133895365439262131139) (128309203487699631139) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (513236813950798524556 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (128309203487699631139 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (535581461757048524556 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (133895365439262131139 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (-38930612262699631139 : Int) * 128309203487699631139 * (535581461757048524556 : Int) = (-38930612262699631139 : Int) * 513236813950798524556 * (133895365439262131139 : Int) := rfl
  have hBridge33 : ((q11EdgeS003G016082P04AtanReduced - ((q11EdgeS003G016082P04AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS003G016082P04AtanReduced * ((q11EdgeS003G016082P04AtanIndex : Rat) / (4 : Rat))))) = N3.frac (-38930612262699631139) (535581461757048524556) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS003G016082P04AtanRatio = N3.frac (-38930612262699631139) (535581461757048524556) := rfl
  have hInt35 : (535581461757048524556 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (535581461757048524556 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (-38930612262699631139 : Int) * 535581461757048524556 = (-38930612262699631139 : Int) * 535581461757048524556 := rfl
  have hBridge38 : ((q11EdgeS003G016082P04AtanReduced - ((q11EdgeS003G016082P04AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS003G016082P04AtanReduced * ((q11EdgeS003G016082P04AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS003G016082P04AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS003G016082P04AtanDown_exact : rdn q11EdgeS003G016082P04AtanRatio = q11EdgeS003G016082P04AtanDown := by
  have hBridge1 : q11EdgeS003G016082P04AtanRatio = N3.frac (-38930612262699631139) (535581461757048524556) := rfl
  have hInt2 : 0 < (535581461757048524556 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : (-79921849272 : Int) * 535581461757048524556 ≤ (-38930612262699631139 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 147086501357955806368 rfl
  have hInt4 : (-38930612262699631139 : Int) * 1099511627776 < ((-79921849272 : Int)+1) * 535581461757048524556 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 388494960399092718187 rfl
  have hBridge5 : (rdn q11EdgeS003G016082P04AtanRatio) = N3.frac (-79921849272) 1099511627776 := root129_rdn_cert (-79921849272 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS003G016082P04AtanDown = N3.frac (-9990231159) (137438953472) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (-79921849272 : Int) * 137438953472 = (-9990231159 : Int) * 1099511627776 := rfl
  have hBridge10 : (rdn q11EdgeS003G016082P04AtanRatio) = q11EdgeS003G016082P04AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS003G016082P04AtanUp_exact : rup q11EdgeS003G016082P04AtanRatio = q11EdgeS003G016082P04AtanUp := by
  have hBridge1 : q11EdgeS003G016082P04AtanRatio = N3.frac (-38930612262699631139) (535581461757048524556) := rfl
  have hInt2 : 0 < (535581461757048524556 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : ((-79921849271 : Int)-1) * 535581461757048524556 < (-38930612262699631139 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 147086501357955806367 rfl
  have hInt4 : (-38930612262699631139 : Int) * 1099511627776 ≤ (-79921849271 : Int) * 535581461757048524556 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 388494960399092718188 rfl
  have hBridge5 : (rup q11EdgeS003G016082P04AtanRatio) = N3.frac (-79921849271) 1099511627776 := root129_rup_cert (-79921849271 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS003G016082P04AtanUp = N3.frac (-79921849271) (1099511627776) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (-79921849271 : Int) * 1099511627776 = (-79921849271 : Int) * 1099511627776 := rfl
  have hBridge10 : (rup q11EdgeS003G016082P04AtanRatio) = q11EdgeS003G016082P04AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS003G016082P04AtanH0 : Rat := ((924263895985925752447174443741271401923013032317295509621644152730195566359119698713827927465554024811068119710253 : Rat) / (385 * 2 ^ 370))
def q11EdgeS003G016082P04AtanH1 : Rat := ((48861372572315732372533702728190107140815261533100097392528516013233904798737183758777722281 : Rat) / (1155 * 2 ^ 296))
def q11EdgeS003G016082P04AtanH2 : Rat := ((517028354265050759022696564861316600495804547382050285407028602627853 : Rat) / (385 * 2 ^ 222))
def q11EdgeS003G016082P04AtanH3 : Rat := ((3908871453696257883734854502572932328356816231 : Rat) / (77 * 2 ^ 148))
def q11EdgeS003G016082P04AtanH4 : Rat := ((206885882778772099053095 : Rat) / (99 * 2 ^ 74))
def q11EdgeS003G016082P04AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS003G016082P04AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS003G016082P04AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS003G016082P04AtanP1 : Rat := ((99804718610254483281 : Rat) / (1 * 2 ^ 74))
def q11EdgeS003G016082P04AtanP2 : Rat := ((9960981856872077596602373880560308524961 : Rat) / (1 * 2 ^ 148))
def q11EdgeS003G016082P04AtanP3 : Rat := ((994152991306967902639903295911405308026030455656014345677041 : Rat) / (1 * 2 ^ 222))
def q11EdgeS003G016082P04AtanP4 : Rat := ((99221159552934702970321186276074861409464592490145874588181614480503971560051521 : Rat) / (1 * 2 ^ 296))
def q11EdgeS003G016082P04AtanP5 : Rat := ((9902739909363811555884492493995693099373709346770429045076035947136015193615260531723638409593120401 : Rat) / (1 * 2 ^ 370))
def q11EdgeS003G016082P04AtanP6 : Rat := ((988340170124592198195142608413304464841803725366147263712491279295323478317756861670253771506612142301386241764674515681 : Rat) / (1 * 2 ^ 444))
theorem q11EdgeS003G016082P04AtanH6_exact : hsum (-q11EdgeS003G016082P04AtanDown ^ 2) 6 0 = q11EdgeS003G016082P04AtanH6 := by
  have hBridge1 : q11EdgeS003G016082P04AtanDown = N3.frac (-9990231159) (137438953472) := rfl
  have hInt2 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-9990231159 : Int) * (-9990231159 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (99804718610254483281 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge6 : (q11EdgeS003G016082P04AtanDown * q11EdgeS003G016082P04AtanDown) = N3.frac (99804718610254483281) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G016082P04AtanDown ^ 2) = (q11EdgeS003G016082P04AtanDown * q11EdgeS003G016082P04AtanDown) := pow_two q11EdgeS003G016082P04AtanDown
  have hBridge8 : (q11EdgeS003G016082P04AtanDown ^ 2) = N3.frac (99804718610254483281) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G016082P04AtanDown ^ 2)) = N3.frac (-99804718610254483281) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (99804718610254483281) (((1 * 2 ^ 74 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G016082P04AtanH6 = N3.frac (0) (1) := rfl
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge15 : (0 : Rat) = q11EdgeS003G016082P04AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS003G016082P04AtanH5_exact : hsum (-q11EdgeS003G016082P04AtanDown ^ 2) 5 1 = q11EdgeS003G016082P04AtanH5 := by
  have hBridge1 : q11EdgeS003G016082P04AtanDown = N3.frac (-9990231159) (137438953472) := rfl
  have hInt2 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-9990231159 : Int) * (-9990231159 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (99804718610254483281 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge6 : (q11EdgeS003G016082P04AtanDown * q11EdgeS003G016082P04AtanDown) = N3.frac (99804718610254483281) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G016082P04AtanDown ^ 2) = (q11EdgeS003G016082P04AtanDown * q11EdgeS003G016082P04AtanDown) := pow_two q11EdgeS003G016082P04AtanDown
  have hBridge8 : (q11EdgeS003G016082P04AtanDown ^ 2) = N3.frac (99804718610254483281) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G016082P04AtanDown ^ 2)) = N3.frac (-99804718610254483281) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (99804718610254483281) (((1 * 2 ^ 74 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G016082P04AtanH5 = N3.frac (1) (11) := rfl
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G016082P04AtanH6 = N3.frac (0) (1) := rfl
  have hInt20 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (-99804718610254483281 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 74 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS003G016082P04AtanDown ^ 2)) * q11EdgeS003G016082P04AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS003G016082P04AtanDown ^ 2)) * q11EdgeS003G016082P04AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS003G016082P04AtanDown ^ 2)) * q11EdgeS003G016082P04AtanH6)) = q11EdgeS003G016082P04AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G016082P04AtanDown ^ 2) 5 0 q11EdgeS003G016082P04AtanH6 q11EdgeS003G016082P04AtanH5 q11EdgeS003G016082P04AtanH6_exact hBridge33
private theorem root158SharedFracBridge_6d998223d82afa7e : q11EdgeS003G016082P04AtanH4 = N3.frac (206885882778772099053095) (((99 * 2 ^ 74 : Nat) : Int)) := by simp only [q11EdgeS003G016082P04AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G016082P04AtanH4_exact : hsum (-q11EdgeS003G016082P04AtanDown ^ 2) 4 2 = q11EdgeS003G016082P04AtanH4 := by
  have hBridge1 : q11EdgeS003G016082P04AtanDown = N3.frac (-9990231159) (137438953472) := rfl
  have hInt2 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-9990231159 : Int) * (-9990231159 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (99804718610254483281 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge6 : (q11EdgeS003G016082P04AtanDown * q11EdgeS003G016082P04AtanDown) = N3.frac (99804718610254483281) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G016082P04AtanDown ^ 2) = (q11EdgeS003G016082P04AtanDown * q11EdgeS003G016082P04AtanDown) := pow_two q11EdgeS003G016082P04AtanDown
  have hBridge8 : (q11EdgeS003G016082P04AtanDown ^ 2) = N3.frac (99804718610254483281) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G016082P04AtanDown ^ 2)) = N3.frac (-99804718610254483281) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (99804718610254483281) (((1 * 2 ^ 74 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G016082P04AtanH4 = N3.frac (206885882778772099053095) (((99 * 2 ^ 74 : Nat) : Int)) := root158SharedFracBridge_6d998223d82afa7e
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G016082P04AtanH5 = N3.frac (1) (11) := rfl
  have hInt20 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (((11 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-99804718610254483281 : Int) * (1 : Int) * (((11 * 2 ^ 74 : Nat) : Int) : Int) = (-99804718610254483281 : Int) * ((1 * 2 ^ 74 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS003G016082P04AtanDown ^ 2)) * q11EdgeS003G016082P04AtanH5) = N3.frac (-99804718610254483281) (((11 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 74 : Nat) : Int) + (-99804718610254483281 : Int) * 9) * (((99 * 2 ^ 74 : Nat) : Int) : Int) = (206885882778772099053095 : Int) * 9 * ((11 * 2 ^ 74 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS003G016082P04AtanDown ^ 2)) * q11EdgeS003G016082P04AtanH5)) = N3.frac (206885882778772099053095) (((99 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (206885882778772099053095 : Int) * ((99 * 2 ^ 74 : Nat) : Int) = (206885882778772099053095 : Int) * ((99 * 2 ^ 74 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS003G016082P04AtanDown ^ 2)) * q11EdgeS003G016082P04AtanH5)) = q11EdgeS003G016082P04AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G016082P04AtanDown ^ 2) 4 1 q11EdgeS003G016082P04AtanH5 q11EdgeS003G016082P04AtanH4 q11EdgeS003G016082P04AtanH5_exact hBridge33
private theorem root158SharedFracBridge_db6d272f1afcf0be : q11EdgeS003G016082P04AtanH3 = N3.frac (3908871453696257883734854502572932328356816231) (((77 * 2 ^ 148 : Nat) : Int)) := by simp only [q11EdgeS003G016082P04AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G016082P04AtanH3_exact : hsum (-q11EdgeS003G016082P04AtanDown ^ 2) 3 3 = q11EdgeS003G016082P04AtanH3 := by
  have hBridge1 : q11EdgeS003G016082P04AtanDown = N3.frac (-9990231159) (137438953472) := rfl
  have hInt2 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-9990231159 : Int) * (-9990231159 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (99804718610254483281 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge6 : (q11EdgeS003G016082P04AtanDown * q11EdgeS003G016082P04AtanDown) = N3.frac (99804718610254483281) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G016082P04AtanDown ^ 2) = (q11EdgeS003G016082P04AtanDown * q11EdgeS003G016082P04AtanDown) := pow_two q11EdgeS003G016082P04AtanDown
  have hBridge8 : (q11EdgeS003G016082P04AtanDown ^ 2) = N3.frac (99804718610254483281) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G016082P04AtanDown ^ 2)) = N3.frac (-99804718610254483281) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (99804718610254483281) (((1 * 2 ^ 74 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G016082P04AtanH3 = N3.frac (3908871453696257883734854502572932328356816231) (((77 * 2 ^ 148 : Nat) : Int)) := root158SharedFracBridge_db6d272f1afcf0be
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G016082P04AtanH4 = N3.frac (206885882778772099053095) (((99 * 2 ^ 74 : Nat) : Int)) := root158SharedFracBridge_6d998223d82afa7e
  have hInt20 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((11 * 2 ^ 148 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 148 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-99804718610254483281 : Int) * (206885882778772099053095 : Int) * (((11 * 2 ^ 148 : Nat) : Int) : Int) = (-2294243035018827025061701916168470956533855 : Int) * ((1 * 2 ^ 74 : Nat) : Int) * ((99 * 2 ^ 74 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS003G016082P04AtanDown ^ 2)) * q11EdgeS003G016082P04AtanH4) = N3.frac (-2294243035018827025061701916168470956533855) (((11 * 2 ^ 148 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 148 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 148 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((77 * 2 ^ 148 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 148 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 148 : Nat) : Int) + (-2294243035018827025061701916168470956533855 : Int) * 7) * (((77 * 2 ^ 148 : Nat) : Int) : Int) = (3908871453696257883734854502572932328356816231 : Int) * 7 * ((11 * 2 ^ 148 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS003G016082P04AtanDown ^ 2)) * q11EdgeS003G016082P04AtanH4)) = N3.frac (3908871453696257883734854502572932328356816231) (((77 * 2 ^ 148 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((77 * 2 ^ 148 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 148 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt31 : (((77 * 2 ^ 148 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 148 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt32 : (3908871453696257883734854502572932328356816231 : Int) * ((77 * 2 ^ 148 : Nat) : Int) = (3908871453696257883734854502572932328356816231 : Int) * ((77 * 2 ^ 148 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS003G016082P04AtanDown ^ 2)) * q11EdgeS003G016082P04AtanH4)) = q11EdgeS003G016082P04AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G016082P04AtanDown ^ 2) 3 2 q11EdgeS003G016082P04AtanH4 q11EdgeS003G016082P04AtanH3 q11EdgeS003G016082P04AtanH4_exact hBridge33
private theorem root158SharedFracBridge_7229a268d95f59ed : q11EdgeS003G016082P04AtanH2 = N3.frac (517028354265050759022696564861316600495804547382050285407028602627853) (((385 * 2 ^ 222 : Nat) : Int)) := by simp only [q11EdgeS003G016082P04AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G016082P04AtanH2_exact : hsum (-q11EdgeS003G016082P04AtanDown ^ 2) 2 4 = q11EdgeS003G016082P04AtanH2 := by
  have hBridge1 : q11EdgeS003G016082P04AtanDown = N3.frac (-9990231159) (137438953472) := rfl
  have hInt2 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-9990231159 : Int) * (-9990231159 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (99804718610254483281 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge6 : (q11EdgeS003G016082P04AtanDown * q11EdgeS003G016082P04AtanDown) = N3.frac (99804718610254483281) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G016082P04AtanDown ^ 2) = (q11EdgeS003G016082P04AtanDown * q11EdgeS003G016082P04AtanDown) := pow_two q11EdgeS003G016082P04AtanDown
  have hBridge8 : (q11EdgeS003G016082P04AtanDown ^ 2) = N3.frac (99804718610254483281) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G016082P04AtanDown ^ 2)) = N3.frac (-99804718610254483281) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (99804718610254483281) (((1 * 2 ^ 74 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G016082P04AtanH2 = N3.frac (517028354265050759022696564861316600495804547382050285407028602627853) (((385 * 2 ^ 222 : Nat) : Int)) := root158SharedFracBridge_7229a268d95f59ed
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G016082P04AtanH3 = N3.frac (3908871453696257883734854502572932328356816231) (((77 * 2 ^ 148 : Nat) : Int)) := root158SharedFracBridge_db6d272f1afcf0be
  have hInt20 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((77 * 2 ^ 148 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 148 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt22 : (((77 * 2 ^ 222 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 222 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt23 : (-99804718610254483281 : Int) * (3908871453696257883734854502572932328356816231 : Int) * (((77 * 2 ^ 222 : Nat) : Int) : Int) = (-390123815519811404928695112762257994342096550371146970843178933911 : Int) * ((1 * 2 ^ 74 : Nat) : Int) * ((77 * 2 ^ 148 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS003G016082P04AtanDown ^ 2)) * q11EdgeS003G016082P04AtanH3) = N3.frac (-390123815519811404928695112762257994342096550371146970843178933911) (((77 * 2 ^ 222 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((77 * 2 ^ 222 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 222 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt27 : (((385 * 2 ^ 222 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 222 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt28 : ((1 : Int) * ((77 * 2 ^ 222 : Nat) : Int) + (-390123815519811404928695112762257994342096550371146970843178933911 : Int) * 5) * (((385 * 2 ^ 222 : Nat) : Int) : Int) = (517028354265050759022696564861316600495804547382050285407028602627853 : Int) * 5 * ((77 * 2 ^ 222 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS003G016082P04AtanDown ^ 2)) * q11EdgeS003G016082P04AtanH3)) = N3.frac (517028354265050759022696564861316600495804547382050285407028602627853) (((385 * 2 ^ 222 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((385 * 2 ^ 222 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 222 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt31 : (((385 * 2 ^ 222 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 222 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt32 : (517028354265050759022696564861316600495804547382050285407028602627853 : Int) * ((385 * 2 ^ 222 : Nat) : Int) = (517028354265050759022696564861316600495804547382050285407028602627853 : Int) * ((385 * 2 ^ 222 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS003G016082P04AtanDown ^ 2)) * q11EdgeS003G016082P04AtanH3)) = q11EdgeS003G016082P04AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G016082P04AtanDown ^ 2) 2 3 q11EdgeS003G016082P04AtanH3 q11EdgeS003G016082P04AtanH2 q11EdgeS003G016082P04AtanH3_exact hBridge33
private theorem root158SharedFracBridge_2b06bb0a9bf44b5f : q11EdgeS003G016082P04AtanH1 = N3.frac (48861372572315732372533702728190107140815261533100097392528516013233904798737183758777722281) (((1155 * 2 ^ 296 : Nat) : Int)) := by simp only [q11EdgeS003G016082P04AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G016082P04AtanH1_exact : hsum (-q11EdgeS003G016082P04AtanDown ^ 2) 1 5 = q11EdgeS003G016082P04AtanH1 := by
  have hBridge1 : q11EdgeS003G016082P04AtanDown = N3.frac (-9990231159) (137438953472) := rfl
  have hInt2 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-9990231159 : Int) * (-9990231159 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (99804718610254483281 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge6 : (q11EdgeS003G016082P04AtanDown * q11EdgeS003G016082P04AtanDown) = N3.frac (99804718610254483281) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G016082P04AtanDown ^ 2) = (q11EdgeS003G016082P04AtanDown * q11EdgeS003G016082P04AtanDown) := pow_two q11EdgeS003G016082P04AtanDown
  have hBridge8 : (q11EdgeS003G016082P04AtanDown ^ 2) = N3.frac (99804718610254483281) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G016082P04AtanDown ^ 2)) = N3.frac (-99804718610254483281) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (99804718610254483281) (((1 * 2 ^ 74 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G016082P04AtanH1 = N3.frac (48861372572315732372533702728190107140815261533100097392528516013233904798737183758777722281) (((1155 * 2 ^ 296 : Nat) : Int)) := root158SharedFracBridge_2b06bb0a9bf44b5f
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G016082P04AtanH2 = N3.frac (517028354265050759022696564861316600495804547382050285407028602627853) (((385 * 2 ^ 222 : Nat) : Int)) := root158SharedFracBridge_7229a268d95f59ed
  have hInt20 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((385 * 2 ^ 222 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 222 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt22 : (((385 * 2 ^ 296 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 296 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt23 : (-99804718610254483281 : Int) * (517028354265050759022696564861316600495804547382050285407028602627853 : Int) * (((385 * 2 ^ 296 : Nat) : Int) : Int) = (-51601869410946359433590549720184953161898896495497879467871183118631742272701911253425693 : Int) * ((1 * 2 ^ 74 : Nat) : Int) * ((385 * 2 ^ 222 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS003G016082P04AtanDown ^ 2)) * q11EdgeS003G016082P04AtanH2) = N3.frac (-51601869410946359433590549720184953161898896495497879467871183118631742272701911253425693) (((385 * 2 ^ 296 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((385 * 2 ^ 296 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 296 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt27 : (((1155 * 2 ^ 296 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 296 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt28 : ((1 : Int) * ((385 * 2 ^ 296 : Nat) : Int) + (-51601869410946359433590549720184953161898896495497879467871183118631742272701911253425693 : Int) * 3) * (((1155 * 2 ^ 296 : Nat) : Int) : Int) = (48861372572315732372533702728190107140815261533100097392528516013233904798737183758777722281 : Int) * 3 * ((385 * 2 ^ 296 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS003G016082P04AtanDown ^ 2)) * q11EdgeS003G016082P04AtanH2)) = N3.frac (48861372572315732372533702728190107140815261533100097392528516013233904798737183758777722281) (((1155 * 2 ^ 296 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((1155 * 2 ^ 296 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 296 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt31 : (((1155 * 2 ^ 296 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 296 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt32 : (48861372572315732372533702728190107140815261533100097392528516013233904798737183758777722281 : Int) * ((1155 * 2 ^ 296 : Nat) : Int) = (48861372572315732372533702728190107140815261533100097392528516013233904798737183758777722281 : Int) * ((1155 * 2 ^ 296 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS003G016082P04AtanDown ^ 2)) * q11EdgeS003G016082P04AtanH2)) = q11EdgeS003G016082P04AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G016082P04AtanDown ^ 2) 1 4 q11EdgeS003G016082P04AtanH2 q11EdgeS003G016082P04AtanH1 q11EdgeS003G016082P04AtanH2_exact hBridge33
private theorem root158SharedFracBridge_ec6c551d13fbcfb0 : q11EdgeS003G016082P04AtanH0 = N3.frac (924263895985925752447174443741271401923013032317295509621644152730195566359119698713827927465554024811068119710253) (((385 * 2 ^ 370 : Nat) : Int)) := by simp only [q11EdgeS003G016082P04AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G016082P04AtanH0_exact : hsum (-q11EdgeS003G016082P04AtanDown ^ 2) 0 6 = q11EdgeS003G016082P04AtanH0 := by
  have hBridge1 : q11EdgeS003G016082P04AtanDown = N3.frac (-9990231159) (137438953472) := rfl
  have hInt2 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-9990231159 : Int) * (-9990231159 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (99804718610254483281 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge6 : (q11EdgeS003G016082P04AtanDown * q11EdgeS003G016082P04AtanDown) = N3.frac (99804718610254483281) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G016082P04AtanDown ^ 2) = (q11EdgeS003G016082P04AtanDown * q11EdgeS003G016082P04AtanDown) := pow_two q11EdgeS003G016082P04AtanDown
  have hBridge8 : (q11EdgeS003G016082P04AtanDown ^ 2) = N3.frac (99804718610254483281) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G016082P04AtanDown ^ 2)) = N3.frac (-99804718610254483281) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (99804718610254483281) (((1 * 2 ^ 74 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G016082P04AtanH0 = N3.frac (924263895985925752447174443741271401923013032317295509621644152730195566359119698713827927465554024811068119710253) (((385 * 2 ^ 370 : Nat) : Int)) := root158SharedFracBridge_ec6c551d13fbcfb0
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G016082P04AtanH1 = N3.frac (48861372572315732372533702728190107140815261533100097392528516013233904798737183758777722281) (((1155 * 2 ^ 296 : Nat) : Int)) := root158SharedFracBridge_2b06bb0a9bf44b5f
  have hInt20 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((1155 * 2 ^ 296 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 296 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt22 : (((385 * 2 ^ 370 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 370 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt23 : (-99804718610254483281 : Int) * (48861372572315732372533702728190107140815261533100097392528516013233904798737183758777722281 : Int) * (((385 * 2 ^ 370 : Nat) : Int) : Int) = (-1625531846830259315974386736956827749576055764320516205998239886662519702063534037300765657657188672241925227987 : Int) * ((1 * 2 ^ 74 : Nat) : Int) * ((1155 * 2 ^ 296 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS003G016082P04AtanDown ^ 2)) * q11EdgeS003G016082P04AtanH1) = N3.frac (-1625531846830259315974386736956827749576055764320516205998239886662519702063534037300765657657188672241925227987) (((385 * 2 ^ 370 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((385 * 2 ^ 370 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 370 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt27 : (((385 * 2 ^ 370 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 370 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt28 : ((1 : Int) * ((385 * 2 ^ 370 : Nat) : Int) + (-1625531846830259315974386736956827749576055764320516205998239886662519702063534037300765657657188672241925227987 : Int) * 1) * (((385 * 2 ^ 370 : Nat) : Int) : Int) = (924263895985925752447174443741271401923013032317295509621644152730195566359119698713827927465554024811068119710253 : Int) * 1 * ((385 * 2 ^ 370 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS003G016082P04AtanDown ^ 2)) * q11EdgeS003G016082P04AtanH1)) = N3.frac (924263895985925752447174443741271401923013032317295509621644152730195566359119698713827927465554024811068119710253) (((385 * 2 ^ 370 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((385 * 2 ^ 370 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 370 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt31 : (((385 * 2 ^ 370 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 370 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt32 : (924263895985925752447174443741271401923013032317295509621644152730195566359119698713827927465554024811068119710253 : Int) * ((385 * 2 ^ 370 : Nat) : Int) = (924263895985925752447174443741271401923013032317295509621644152730195566359119698713827927465554024811068119710253 : Int) * ((385 * 2 ^ 370 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS003G016082P04AtanDown ^ 2)) * q11EdgeS003G016082P04AtanH1)) = q11EdgeS003G016082P04AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G016082P04AtanDown ^ 2) 0 5 q11EdgeS003G016082P04AtanH1 q11EdgeS003G016082P04AtanH0 q11EdgeS003G016082P04AtanH1_exact hBridge33
theorem q11EdgeS003G016082P04AtanP0_exact : (q11EdgeS003G016082P04AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS003G016082P04AtanP0 := by
  have hBridge1 : q11EdgeS003G016082P04AtanP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS003G016082P04AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_1b10cbc2108a9742 : q11EdgeS003G016082P04AtanP1 = N3.frac (99804718610254483281) (((1 * 2 ^ 74 : Nat) : Int)) := by simp only [q11EdgeS003G016082P04AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G016082P04AtanP1_exact : (q11EdgeS003G016082P04AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS003G016082P04AtanP1 := by
  have hBridge1 : q11EdgeS003G016082P04AtanP1 = N3.frac (99804718610254483281) (((1 * 2 ^ 74 : Nat) : Int)) := root158SharedFracBridge_1b10cbc2108a9742
  have hBridge2 : q11EdgeS003G016082P04AtanP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS003G016082P04AtanDown = N3.frac (-9990231159) (137438953472) := rfl
  have hInt4 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-9990231159 : Int) * (-9990231159 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (99804718610254483281 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge8 : (q11EdgeS003G016082P04AtanDown * q11EdgeS003G016082P04AtanDown) = N3.frac (99804718610254483281) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G016082P04AtanDown ^ 2) = (q11EdgeS003G016082P04AtanDown * q11EdgeS003G016082P04AtanDown) := pow_two q11EdgeS003G016082P04AtanDown
  have hBridge10 : (q11EdgeS003G016082P04AtanDown ^ 2) = N3.frac (99804718610254483281) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (99804718610254483281 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (99804718610254483281 : Int) * 1 * ((1 * 2 ^ 74 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G016082P04AtanP0 * (q11EdgeS003G016082P04AtanDown ^ 2)) = N3.frac (99804718610254483281) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (99804718610254483281 : Int) * ((1 * 2 ^ 74 : Nat) : Int) = (99804718610254483281 : Int) * ((1 * 2 ^ 74 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G016082P04AtanP0 * (q11EdgeS003G016082P04AtanDown ^ 2)) = q11EdgeS003G016082P04AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G016082P04AtanDown ^ 2) 0 q11EdgeS003G016082P04AtanP0 q11EdgeS003G016082P04AtanP1 q11EdgeS003G016082P04AtanP0_exact hBridge19
private theorem root158SharedFracBridge_7a62920e8e2ae960 : q11EdgeS003G016082P04AtanP2 = N3.frac (9960981856872077596602373880560308524961) (((1 * 2 ^ 148 : Nat) : Int)) := by simp only [q11EdgeS003G016082P04AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G016082P04AtanP2_exact : (q11EdgeS003G016082P04AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS003G016082P04AtanP2 := by
  have hBridge1 : q11EdgeS003G016082P04AtanP2 = N3.frac (9960981856872077596602373880560308524961) (((1 * 2 ^ 148 : Nat) : Int)) := root158SharedFracBridge_7a62920e8e2ae960
  have hBridge2 : q11EdgeS003G016082P04AtanP1 = N3.frac (99804718610254483281) (((1 * 2 ^ 74 : Nat) : Int)) := root158SharedFracBridge_1b10cbc2108a9742
  have hBridge3 : q11EdgeS003G016082P04AtanDown = N3.frac (-9990231159) (137438953472) := rfl
  have hInt4 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-9990231159 : Int) * (-9990231159 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (99804718610254483281 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge8 : (q11EdgeS003G016082P04AtanDown * q11EdgeS003G016082P04AtanDown) = N3.frac (99804718610254483281) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G016082P04AtanDown ^ 2) = (q11EdgeS003G016082P04AtanDown * q11EdgeS003G016082P04AtanDown) := pow_two q11EdgeS003G016082P04AtanDown
  have hBridge10 : (q11EdgeS003G016082P04AtanDown ^ 2) = N3.frac (99804718610254483281) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 148 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 148 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (99804718610254483281 : Int) * (99804718610254483281 : Int) * (((1 * 2 ^ 148 : Nat) : Int) : Int) = (9960981856872077596602373880560308524961 : Int) * ((1 * 2 ^ 74 : Nat) : Int) * ((1 * 2 ^ 74 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G016082P04AtanP1 * (q11EdgeS003G016082P04AtanDown ^ 2)) = N3.frac (9960981856872077596602373880560308524961) (((1 * 2 ^ 148 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 148 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 148 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 148 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 148 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (9960981856872077596602373880560308524961 : Int) * ((1 * 2 ^ 148 : Nat) : Int) = (9960981856872077596602373880560308524961 : Int) * ((1 * 2 ^ 148 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G016082P04AtanP1 * (q11EdgeS003G016082P04AtanDown ^ 2)) = q11EdgeS003G016082P04AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G016082P04AtanDown ^ 2) 1 q11EdgeS003G016082P04AtanP1 q11EdgeS003G016082P04AtanP2 q11EdgeS003G016082P04AtanP1_exact hBridge19
private theorem root158SharedFracBridge_dec43aa98275c165 : q11EdgeS003G016082P04AtanP3 = N3.frac (994152991306967902639903295911405308026030455656014345677041) (((1 * 2 ^ 222 : Nat) : Int)) := by simp only [q11EdgeS003G016082P04AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G016082P04AtanP3_exact : (q11EdgeS003G016082P04AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS003G016082P04AtanP3 := by
  have hBridge1 : q11EdgeS003G016082P04AtanP3 = N3.frac (994152991306967902639903295911405308026030455656014345677041) (((1 * 2 ^ 222 : Nat) : Int)) := root158SharedFracBridge_dec43aa98275c165
  have hBridge2 : q11EdgeS003G016082P04AtanP2 = N3.frac (9960981856872077596602373880560308524961) (((1 * 2 ^ 148 : Nat) : Int)) := root158SharedFracBridge_7a62920e8e2ae960
  have hBridge3 : q11EdgeS003G016082P04AtanDown = N3.frac (-9990231159) (137438953472) := rfl
  have hInt4 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-9990231159 : Int) * (-9990231159 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (99804718610254483281 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge8 : (q11EdgeS003G016082P04AtanDown * q11EdgeS003G016082P04AtanDown) = N3.frac (99804718610254483281) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G016082P04AtanDown ^ 2) = (q11EdgeS003G016082P04AtanDown * q11EdgeS003G016082P04AtanDown) := pow_two q11EdgeS003G016082P04AtanDown
  have hBridge10 : (q11EdgeS003G016082P04AtanDown ^ 2) = N3.frac (99804718610254483281) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 148 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 148 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 222 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 222 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (9960981856872077596602373880560308524961 : Int) * (99804718610254483281 : Int) * (((1 * 2 ^ 222 : Nat) : Int) : Int) = (994152991306967902639903295911405308026030455656014345677041 : Int) * ((1 * 2 ^ 148 : Nat) : Int) * ((1 * 2 ^ 74 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G016082P04AtanP2 * (q11EdgeS003G016082P04AtanDown ^ 2)) = N3.frac (994152991306967902639903295911405308026030455656014345677041) (((1 * 2 ^ 222 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 222 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 222 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 222 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 222 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (994152991306967902639903295911405308026030455656014345677041 : Int) * ((1 * 2 ^ 222 : Nat) : Int) = (994152991306967902639903295911405308026030455656014345677041 : Int) * ((1 * 2 ^ 222 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G016082P04AtanP2 * (q11EdgeS003G016082P04AtanDown ^ 2)) = q11EdgeS003G016082P04AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G016082P04AtanDown ^ 2) 2 q11EdgeS003G016082P04AtanP2 q11EdgeS003G016082P04AtanP3 q11EdgeS003G016082P04AtanP2_exact hBridge19
private theorem root158SharedFracBridge_8638bada980165a3 : q11EdgeS003G016082P04AtanP4 = N3.frac (99221159552934702970321186276074861409464592490145874588181614480503971560051521) (((1 * 2 ^ 296 : Nat) : Int)) := by simp only [q11EdgeS003G016082P04AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G016082P04AtanP4_exact : (q11EdgeS003G016082P04AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS003G016082P04AtanP4 := by
  have hBridge1 : q11EdgeS003G016082P04AtanP4 = N3.frac (99221159552934702970321186276074861409464592490145874588181614480503971560051521) (((1 * 2 ^ 296 : Nat) : Int)) := root158SharedFracBridge_8638bada980165a3
  have hBridge2 : q11EdgeS003G016082P04AtanP3 = N3.frac (994152991306967902639903295911405308026030455656014345677041) (((1 * 2 ^ 222 : Nat) : Int)) := root158SharedFracBridge_dec43aa98275c165
  have hBridge3 : q11EdgeS003G016082P04AtanDown = N3.frac (-9990231159) (137438953472) := rfl
  have hInt4 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-9990231159 : Int) * (-9990231159 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (99804718610254483281 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge8 : (q11EdgeS003G016082P04AtanDown * q11EdgeS003G016082P04AtanDown) = N3.frac (99804718610254483281) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G016082P04AtanDown ^ 2) = (q11EdgeS003G016082P04AtanDown * q11EdgeS003G016082P04AtanDown) := pow_two q11EdgeS003G016082P04AtanDown
  have hBridge10 : (q11EdgeS003G016082P04AtanDown ^ 2) = N3.frac (99804718610254483281) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 222 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 222 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 296 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 296 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (994152991306967902639903295911405308026030455656014345677041 : Int) * (99804718610254483281 : Int) * (((1 * 2 ^ 296 : Nat) : Int) : Int) = (99221159552934702970321186276074861409464592490145874588181614480503971560051521 : Int) * ((1 * 2 ^ 222 : Nat) : Int) * ((1 * 2 ^ 74 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G016082P04AtanP3 * (q11EdgeS003G016082P04AtanDown ^ 2)) = N3.frac (99221159552934702970321186276074861409464592490145874588181614480503971560051521) (((1 * 2 ^ 296 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 296 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 296 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 296 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 296 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (99221159552934702970321186276074861409464592490145874588181614480503971560051521 : Int) * ((1 * 2 ^ 296 : Nat) : Int) = (99221159552934702970321186276074861409464592490145874588181614480503971560051521 : Int) * ((1 * 2 ^ 296 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G016082P04AtanP3 * (q11EdgeS003G016082P04AtanDown ^ 2)) = q11EdgeS003G016082P04AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G016082P04AtanDown ^ 2) 3 q11EdgeS003G016082P04AtanP3 q11EdgeS003G016082P04AtanP4 q11EdgeS003G016082P04AtanP3_exact hBridge19
private theorem root158SharedFracBridge_01f1f3a9fa9df748 : q11EdgeS003G016082P04AtanP5 = N3.frac (9902739909363811555884492493995693099373709346770429045076035947136015193615260531723638409593120401) (((1 * 2 ^ 370 : Nat) : Int)) := by simp only [q11EdgeS003G016082P04AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G016082P04AtanP5_exact : (q11EdgeS003G016082P04AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS003G016082P04AtanP5 := by
  have hBridge1 : q11EdgeS003G016082P04AtanP5 = N3.frac (9902739909363811555884492493995693099373709346770429045076035947136015193615260531723638409593120401) (((1 * 2 ^ 370 : Nat) : Int)) := root158SharedFracBridge_01f1f3a9fa9df748
  have hBridge2 : q11EdgeS003G016082P04AtanP4 = N3.frac (99221159552934702970321186276074861409464592490145874588181614480503971560051521) (((1 * 2 ^ 296 : Nat) : Int)) := root158SharedFracBridge_8638bada980165a3
  have hBridge3 : q11EdgeS003G016082P04AtanDown = N3.frac (-9990231159) (137438953472) := rfl
  have hInt4 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-9990231159 : Int) * (-9990231159 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (99804718610254483281 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge8 : (q11EdgeS003G016082P04AtanDown * q11EdgeS003G016082P04AtanDown) = N3.frac (99804718610254483281) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G016082P04AtanDown ^ 2) = (q11EdgeS003G016082P04AtanDown * q11EdgeS003G016082P04AtanDown) := pow_two q11EdgeS003G016082P04AtanDown
  have hBridge10 : (q11EdgeS003G016082P04AtanDown ^ 2) = N3.frac (99804718610254483281) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 296 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 296 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 370 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 370 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (99221159552934702970321186276074861409464592490145874588181614480503971560051521 : Int) * (99804718610254483281 : Int) * (((1 * 2 ^ 370 : Nat) : Int) : Int) = (9902739909363811555884492493995693099373709346770429045076035947136015193615260531723638409593120401 : Int) * ((1 * 2 ^ 296 : Nat) : Int) * ((1 * 2 ^ 74 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G016082P04AtanP4 * (q11EdgeS003G016082P04AtanDown ^ 2)) = N3.frac (9902739909363811555884492493995693099373709346770429045076035947136015193615260531723638409593120401) (((1 * 2 ^ 370 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 370 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 370 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 370 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 370 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (9902739909363811555884492493995693099373709346770429045076035947136015193615260531723638409593120401 : Int) * ((1 * 2 ^ 370 : Nat) : Int) = (9902739909363811555884492493995693099373709346770429045076035947136015193615260531723638409593120401 : Int) * ((1 * 2 ^ 370 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G016082P04AtanP4 * (q11EdgeS003G016082P04AtanDown ^ 2)) = q11EdgeS003G016082P04AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G016082P04AtanDown ^ 2) 4 q11EdgeS003G016082P04AtanP4 q11EdgeS003G016082P04AtanP5 q11EdgeS003G016082P04AtanP4_exact hBridge19
private theorem root158SharedFracBridge_50c6201e3e9f548a : q11EdgeS003G016082P04AtanP6 = N3.frac (988340170124592198195142608413304464841803725366147263712491279295323478317756861670253771506612142301386241764674515681) (((1 * 2 ^ 444 : Nat) : Int)) := by simp only [q11EdgeS003G016082P04AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G016082P04AtanP6_exact : (q11EdgeS003G016082P04AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS003G016082P04AtanP6 := by
  have hBridge1 : q11EdgeS003G016082P04AtanP6 = N3.frac (988340170124592198195142608413304464841803725366147263712491279295323478317756861670253771506612142301386241764674515681) (((1 * 2 ^ 444 : Nat) : Int)) := root158SharedFracBridge_50c6201e3e9f548a
  have hBridge2 : q11EdgeS003G016082P04AtanP5 = N3.frac (9902739909363811555884492493995693099373709346770429045076035947136015193615260531723638409593120401) (((1 * 2 ^ 370 : Nat) : Int)) := root158SharedFracBridge_01f1f3a9fa9df748
  have hBridge3 : q11EdgeS003G016082P04AtanDown = N3.frac (-9990231159) (137438953472) := rfl
  have hInt4 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-9990231159 : Int) * (-9990231159 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (99804718610254483281 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge8 : (q11EdgeS003G016082P04AtanDown * q11EdgeS003G016082P04AtanDown) = N3.frac (99804718610254483281) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G016082P04AtanDown ^ 2) = (q11EdgeS003G016082P04AtanDown * q11EdgeS003G016082P04AtanDown) := pow_two q11EdgeS003G016082P04AtanDown
  have hBridge10 : (q11EdgeS003G016082P04AtanDown ^ 2) = N3.frac (99804718610254483281) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 370 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 370 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 444 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 444 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (9902739909363811555884492493995693099373709346770429045076035947136015193615260531723638409593120401 : Int) * (99804718610254483281 : Int) * (((1 * 2 ^ 444 : Nat) : Int) : Int) = (988340170124592198195142608413304464841803725366147263712491279295323478317756861670253771506612142301386241764674515681 : Int) * ((1 * 2 ^ 370 : Nat) : Int) * ((1 * 2 ^ 74 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G016082P04AtanP5 * (q11EdgeS003G016082P04AtanDown ^ 2)) = N3.frac (988340170124592198195142608413304464841803725366147263712491279295323478317756861670253771506612142301386241764674515681) (((1 * 2 ^ 444 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 444 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 444 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 444 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 444 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (988340170124592198195142608413304464841803725366147263712491279295323478317756861670253771506612142301386241764674515681 : Int) * ((1 * 2 ^ 444 : Nat) : Int) = (988340170124592198195142608413304464841803725366147263712491279295323478317756861670253771506612142301386241764674515681 : Int) * ((1 * 2 ^ 444 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G016082P04AtanP5 * (q11EdgeS003G016082P04AtanDown ^ 2)) = q11EdgeS003G016082P04AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G016082P04AtanDown ^ 2) 5 q11EdgeS003G016082P04AtanP5 q11EdgeS003G016082P04AtanP6 q11EdgeS003G016082P04AtanP5_exact hBridge19
def q11EdgeS003G016082P04AtanSeries : QI := ⟨((-2267433493079223579637099481621355563326866871396561810117187691823231728236828560573538022213504079234036792475602512041039594796692514023491230999 : Rat) / (5005 * 2 ^ 481)), ((-2267433493050795447046626822367454774508714324366292096715848637056186424817724477087040909004257929926663008986896627525677521502549411790563058409 : Rat) / (5005 * 2 ^ 481))⟩
def q11EdgeS003G016082P04AtanShifted : QI := ⟨((513823698952856324926168134332814905363069048889366556966176533169437820742098211754564313851321067900941368972483554021254277070363774380760579308706524406969497 : Rat) / (477313995361328125 * 2 ^ 481)), ((513823698955567442923620876454628388915087416997231785890205500987049326809307875700544105055813432500377395705122580069722085646489268653306874576107204135652199 : Rat) / (477313995361328125 * 2 ^ 481))⟩
def q11EdgeS003G016082P04AtanPositive : QI := ⟨((4167319858754763290314524661975163997998201636648870146914264641650480743740914013605231206574958630322428081371093381776902201865745790112344530555309430498096281 : Rat) / (477313995361328125 * 2 ^ 481)), ((4167319858757474408326877946827625084697788606493867255034719747110035399956563161749709709892633946781054221215068903525877111300810112040293693252705492409813863 : Rat) / (477313995361328125 * 2 ^ 481))⟩
def q11EdgeS003G016082P04AtanValue : QI := ⟨((1537533472501 : Rat) / 1099511627776), ((1537533472503 : Rat) / 1099511627776)⟩
private theorem root158SharedFracBridge_107230c0d720a037 : q11EdgeS003G016082P04AtanSeries.lo = N3.frac (-2267433493079223579637099481621355563326866871396561810117187691823231728236828560573538022213504079234036792475602512041039594796692514023491230999) (((5005 * 2 ^ 481 : Nat) : Int)) := by simp only [q11EdgeS003G016082P04AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_61276108416eb631 : q11EdgeS003G016082P04AtanSeries.hi = N3.frac (-2267433493050795447046626822367454774508714324366292096715848637056186424817724477087040909004257929926663008986896627525677521502549411790563058409) (((5005 * 2 ^ 481 : Nat) : Int)) := by simp only [q11EdgeS003G016082P04AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G016082P04AtanSeries_exact : atser q11EdgeS003G016082P04AtanRatio = q11EdgeS003G016082P04AtanSeries := by
  refine q11Atser082_exact q11EdgeS003G016082P04AtanRatio q11EdgeS003G016082P04AtanDown q11EdgeS003G016082P04AtanUp q11EdgeS003G016082P04AtanH0 q11EdgeS003G016082P04AtanP6 q11EdgeS003G016082P04AtanSeries
    q11EdgeS003G016082P04AtanDown_exact q11EdgeS003G016082P04AtanUp_exact q11EdgeS003G016082P04AtanH0_exact q11EdgeS003G016082P04AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G016082P04AtanDown = N3.frac (-9990231159) (137438953472) := rfl
  have hBridge5 : q11EdgeS003G016082P04AtanUp = N3.frac (-79921849271) (1099511627776) := rfl
  have hBridge6 : q11EdgeS003G016082P04AtanH0 = N3.frac (924263895985925752447174443741271401923013032317295509621644152730195566359119698713827927465554024811068119710253) (((385 * 2 ^ 370 : Nat) : Int)) := root158SharedFracBridge_ec6c551d13fbcfb0
  have hBridge7 : q11EdgeS003G016082P04AtanP6 = N3.frac (988340170124592198195142608413304464841803725366147263712491279295323478317756861670253771506612142301386241764674515681) (((1 * 2 ^ 444 : Nat) : Int)) := root158SharedFracBridge_50c6201e3e9f548a
  have hInt8 : 0 < (137438953472 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 137438953471 rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : (-9990231159 : Int) * 1 < (0 : Int) * 137438953472 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 9990231158 rfl
  have hBridge11 : q11EdgeS003G016082P04AtanDown < (0 : Rat) := by simpa only [hBridge4, hBridge1] using N3.lt hInt8 hInt9 hInt10
  have hInt12 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((385 * 2 ^ 370 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 370 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt14 : (((385 * 2 ^ 407 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 407 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt15 : (-9990231159 : Int) * (924263895985925752447174443741271401923013032317295509621644152730195566359119698713827927465554024811068119710253 : Int) * (((385 * 2 ^ 407 : Nat) : Int) : Int) = (-9233609972817330477558282629372542093766897314619319574832933715415354667204529797901575985130769717865391817600911572373227 : Int) * 137438953472 * ((385 * 2 ^ 370 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS003G016082P04AtanDown * q11EdgeS003G016082P04AtanH0) = N3.frac (-9233609972817330477558282629372542093766897314619319574832933715415354667204529797901575985130769717865391817600911572373227) (((385 * 2 ^ 407 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (-q11EdgeS003G016082P04AtanDown) = N3.frac (9990231159) (137438953472) := (congrArg (fun a : Rat => -a) hBridge4).trans (N3.neg (-9990231159) (137438953472))
  have hInt18 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (((1 * 2 ^ 444 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 444 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (((1 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (9990231159 : Int) * (988340170124592198195142608413304464841803725366147263712491279295323478317756861670253771506612142301386241764674515681 : Int) * (((1 * 2 ^ 481 : Nat) : Int) : Int) = (9873746763270061890577417249019129814816407582915163077723120395931912176074315502444222011542622998547050801371358492049560304279 : Int) * 137438953472 * ((1 * 2 ^ 444 : Nat) : Int) := rfl
  have hBridge22 : ((-q11EdgeS003G016082P04AtanDown) * q11EdgeS003G016082P04AtanP6) = N3.frac (9873746763270061890577417249019129814816407582915163077723120395931912176074315502444222011542622998547050801371358492049560304279) (((1 * 2 ^ 481 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hBridge23 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt24 : (((1 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((13 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt27 : (13 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (9873746763270061890577417249019129814816407582915163077723120395931912176074315502444222011542622998547050801371358492049560304279 : Int) * 1 * (((13 * 2 ^ 481 : Nat) : Int) : Int) = (9873746763270061890577417249019129814816407582915163077723120395931912176074315502444222011542622998547050801371358492049560304279 : Int) * ((1 * 2 ^ 481 : Nat) : Int) * (13 : Int) := rfl
  have hBridge29 : (((-q11EdgeS003G016082P04AtanDown) * q11EdgeS003G016082P04AtanP6) / (13 : Rat)) = N3.frac (9873746763270061890577417249019129814816407582915163077723120395931912176074315502444222011542622998547050801371358492049560304279) (((13 * 2 ^ 481 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge22 hBridge23).trans (N3.div hInt24 hInt27 hInt25 hInt26 hInt28)
  have hInt30 : (((385 * 2 ^ 407 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 407 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt31 : (((13 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt32 : (((5005 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt33 : ((-9233609972817330477558282629372542093766897314619319574832933715415354667204529797901575985130769717865391817600911572373227 : Int) * ((13 * 2 ^ 481 : Nat) : Int) - (9873746763270061890577417249019129814816407582915163077723120395931912176074315502444222011542622998547050801371358492049560304279 : Int) * ((385 * 2 ^ 407 : Nat) : Int)) * (((5005 * 2 ^ 481 : Nat) : Int) : Int) = (-2267433493079223579637099481621355563326866871396561810117187691823231728236828560573538022213504079234036792475602512041039594796692514023491230999 : Int) * ((385 * 2 ^ 407 : Nat) : Int) * ((13 * 2 ^ 481 : Nat) : Int) := rfl
  have hBridge34 : ((q11EdgeS003G016082P04AtanDown * q11EdgeS003G016082P04AtanH0) - (((-q11EdgeS003G016082P04AtanDown) * q11EdgeS003G016082P04AtanP6) / (13 : Rat))) = N3.frac (-2267433493079223579637099481621355563326866871396561810117187691823231728236828560573538022213504079234036792475602512041039594796692514023491230999) (((5005 * 2 ^ 481 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge29).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (((385 * 2 ^ 407 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 407 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt36 : (((13 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt37 : (((5005 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt38 : ((-9233609972817330477558282629372542093766897314619319574832933715415354667204529797901575985130769717865391817600911572373227 : Int) * ((13 * 2 ^ 481 : Nat) : Int) + (9873746763270061890577417249019129814816407582915163077723120395931912176074315502444222011542622998547050801371358492049560304279 : Int) * ((385 * 2 ^ 407 : Nat) : Int)) * (((5005 * 2 ^ 481 : Nat) : Int) : Int) = (-2267433493079215976852091763673699818715585126666604401483348847147661881434123693001162444990567197183087904655893630811922538850653635862056936169 : Int) * ((385 * 2 ^ 407 : Nat) : Int) * ((13 * 2 ^ 481 : Nat) : Int) := rfl
  have hBridge39 : ((q11EdgeS003G016082P04AtanDown * q11EdgeS003G016082P04AtanH0) + (((-q11EdgeS003G016082P04AtanDown) * q11EdgeS003G016082P04AtanP6) / (13 : Rat))) = N3.frac (-2267433493079215976852091763673699818715585126666604401483348847147661881434123693001162444990567197183087904655893630811922538850653635862056936169) (((5005 * 2 ^ 481 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge29).trans (N3.add hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt43 : ((-79921849271 : Int) * 137438953472 - (-9990231159 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 137438953472 := rfl
  have hBridge44 : (q11EdgeS003G016082P04AtanUp - q11EdgeS003G016082P04AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (((5005 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt46 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (((5005 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt48 : ((-2267433493079215976852091763673699818715585126666604401483348847147661881434123693001162444990567197183087904655893630811922538850653635862056936169 : Int) * 1099511627776 + (1 : Int) * ((5005 * 2 ^ 481 : Nat) : Int)) * (((5005 * 2 ^ 481 : Nat) : Int) : Int) = (-2267433493050795447046626822367454774508714324366292096715848637056186424817724477087040909004257929926663008986896627525677521502549411790563058409 : Int) * ((5005 * 2 ^ 481 : Nat) : Int) * 1099511627776 := rfl
  have hBridge49 : (((q11EdgeS003G016082P04AtanDown * q11EdgeS003G016082P04AtanH0) + (((-q11EdgeS003G016082P04AtanDown) * q11EdgeS003G016082P04AtanP6) / (13 : Rat))) + (q11EdgeS003G016082P04AtanUp - q11EdgeS003G016082P04AtanDown)) = N3.frac (-2267433493050795447046626822367454774508714324366292096715848637056186424817724477087040909004257929926663008986896627525677521502549411790563058409) (((5005 * 2 ^ 481 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge39 hBridge44).trans (N3.add hInt45 hInt46 hInt47 hInt48)
  have hInt50 : (2 : Nat) * 6 + 1 = 13 := rfl
  have hBridge51 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt50
  have hBridge52 : q11EdgeS003G016082P04AtanSeries.lo = N3.frac (-2267433493079223579637099481621355563326866871396561810117187691823231728236828560573538022213504079234036792475602512041039594796692514023491230999) (((5005 * 2 ^ 481 : Nat) : Int)) := root158SharedFracBridge_107230c0d720a037
  have hBridge53 : q11EdgeS003G016082P04AtanSeries.hi = N3.frac (-2267433493050795447046626822367454774508714324366292096715848637056186424817724477087040909004257929926663008986896627525677521502549411790563058409) (((5005 * 2 ^ 481 : Nat) : Int)) := root158SharedFracBridge_61276108416eb631
  have hInt54 : (((5005 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt55 : (((5005 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt56 : (-2267433493079223579637099481621355563326866871396561810117187691823231728236828560573538022213504079234036792475602512041039594796692514023491230999 : Int) * ((5005 * 2 ^ 481 : Nat) : Int) = (-2267433493079223579637099481621355563326866871396561810117187691823231728236828560573538022213504079234036792475602512041039594796692514023491230999 : Int) * ((5005 * 2 ^ 481 : Nat) : Int) := rfl
  have hBridge57 : ((q11EdgeS003G016082P04AtanDown * q11EdgeS003G016082P04AtanH0) - (((-q11EdgeS003G016082P04AtanDown) * q11EdgeS003G016082P04AtanP6) / (13 : Rat))) = q11EdgeS003G016082P04AtanSeries.lo := by simpa only [hBridge34, hBridge52] using N3.eq hInt54 hInt55 hInt56
  have hInt58 : (((5005 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt59 : (((5005 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt60 : (-2267433493050795447046626822367454774508714324366292096715848637056186424817724477087040909004257929926663008986896627525677521502549411790563058409 : Int) * ((5005 * 2 ^ 481 : Nat) : Int) = (-2267433493050795447046626822367454774508714324366292096715848637056186424817724477087040909004257929926663008986896627525677521502549411790563058409 : Int) * ((5005 * 2 ^ 481 : Nat) : Int) := rfl
  have hBridge61 : (((q11EdgeS003G016082P04AtanDown * q11EdgeS003G016082P04AtanH0) + (((-q11EdgeS003G016082P04AtanDown) * q11EdgeS003G016082P04AtanP6) / (13 : Rat))) + (q11EdgeS003G016082P04AtanUp - q11EdgeS003G016082P04AtanDown)) = q11EdgeS003G016082P04AtanSeries.hi := by simpa only [hBridge49, hBridge53] using N3.eq hInt58 hInt59 hInt60
  simp only [q11QIFields082, q11AtserFinish082, abs_of_neg hBridge11, nAtan, hBridge51]
  exact ⟨hBridge57, hBridge61⟩
private theorem root158SharedFracBridge_c61cfd1f3c7a0d94 : q11EdgeS003G016082P04AtanShifted.lo = N3.frac (513823698952856324926168134332814905363069048889366556966176533169437820742098211754564313851321067900941368972483554021254277070363774380760579308706524406969497) (((477313995361328125 * 2 ^ 481 : Nat) : Int)) := by simp only [q11EdgeS003G016082P04AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_dc5480c01a024a2d : q11EdgeS003G016082P04AtanShifted.hi = N3.frac (513823698955567442923620876454628388915087416997231785890205500987049326809307875700544105055813432500377395705122580069722085646489268653306874576107204135652199) (((477313995361328125 * 2 ^ 481 : Nat) : Int)) := by simp only [q11EdgeS003G016082P04AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G016082P04AtanShifted_exact : atanS q11EdgeS003G016082P04AtanReduced = q11EdgeS003G016082P04AtanShifted := by
  refine q11AtanS082_exact q11EdgeS003G016082P04AtanReduced q11EdgeS003G016082P04AtanRatio q11EdgeS003G016082P04AtanIndex q11EdgeS003G016082P04AtanSeries q11EdgeS003G016082P04AtanShifted
    q11EdgeS003G016082P04AtanIndex_exact q11EdgeS003G016082P04AtanRatio_exact q11EdgeS003G016082P04AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt4 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge5 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt4
  have hBridge6 : (atTab 1).lo = N3.frac (244978663126864154172) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge7 : (atTab 1).hi = N3.frac (244978663126864154174) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge8 : q11EdgeS003G016082P04AtanSeries.lo = N3.frac (-2267433493079223579637099481621355563326866871396561810117187691823231728236828560573538022213504079234036792475602512041039594796692514023491230999) (((5005 * 2 ^ 481 : Nat) : Int)) := root158SharedFracBridge_107230c0d720a037
  have hBridge9 : q11EdgeS003G016082P04AtanSeries.hi = N3.frac (-2267433493050795447046626822367454774508714324366292096715848637056186424817724477087040909004257929926663008986896627525677521502549411790563058409) (((5005 * 2 ^ 481 : Nat) : Int)) := root158SharedFracBridge_61276108416eb631
  have hInt10 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (((5005 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt12 : (((477313995361328125 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt13 : ((244978663126864154172 : Int) * ((5005 * 2 ^ 481 : Nat) : Int) + (-2267433493079223579637099481621355563326866871396561810117187691823231728236828560573538022213504079234036792475602512041039594796692514023491230999 : Int) * 1000000000000000000000) * (((477313995361328125 * 2 ^ 481 : Nat) : Int) : Int) = (513823698952856324926168134332814905363069048889366556966176533169437820742098211754564313851321067900941368972483554021254277070363774380760579308706524406969497 : Int) * 1000000000000000000000 * ((5005 * 2 ^ 481 : Nat) : Int) := rfl
  have hBridge14 : ((atTab 1).lo + q11EdgeS003G016082P04AtanSeries.lo) = N3.frac (513823698952856324926168134332814905363069048889366556966176533169437820742098211754564313851321067900941368972483554021254277070363774380760579308706524406969497) (((477313995361328125 * 2 ^ 481 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge6 hBridge8).trans (N3.add hInt10 hInt11 hInt12 hInt13)
  have hInt15 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (((5005 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt17 : (((477313995361328125 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt18 : ((244978663126864154174 : Int) * ((5005 * 2 ^ 481 : Nat) : Int) + (-2267433493050795447046626822367454774508714324366292096715848637056186424817724477087040909004257929926663008986896627525677521502549411790563058409 : Int) * 1000000000000000000000) * (((477313995361328125 * 2 ^ 481 : Nat) : Int) : Int) = (513823698955567442923620876454628388915087416997231785890205500987049326809307875700544105055813432500377395705122580069722085646489268653306874576107204135652199 : Int) * 1000000000000000000000 * ((5005 * 2 ^ 481 : Nat) : Int) := rfl
  have hBridge19 : ((atTab 1).hi + q11EdgeS003G016082P04AtanSeries.hi) = N3.frac (513823698955567442923620876454628388915087416997231785890205500987049326809307875700544105055813432500377395705122580069722085646489268653306874576107204135652199) (((477313995361328125 * 2 ^ 481 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge7 hBridge9).trans (N3.add hInt15 hInt16 hInt17 hInt18)
  have hBridge20 : q11EdgeS003G016082P04AtanShifted.lo = N3.frac (513823698952856324926168134332814905363069048889366556966176533169437820742098211754564313851321067900941368972483554021254277070363774380760579308706524406969497) (((477313995361328125 * 2 ^ 481 : Nat) : Int)) := root158SharedFracBridge_c61cfd1f3c7a0d94
  have hBridge21 : q11EdgeS003G016082P04AtanShifted.hi = N3.frac (513823698955567442923620876454628388915087416997231785890205500987049326809307875700544105055813432500377395705122580069722085646489268653306874576107204135652199) (((477313995361328125 * 2 ^ 481 : Nat) : Int)) := root158SharedFracBridge_dc5480c01a024a2d
  have hInt22 : (((477313995361328125 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt23 : (((477313995361328125 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt24 : (513823698952856324926168134332814905363069048889366556966176533169437820742098211754564313851321067900941368972483554021254277070363774380760579308706524406969497 : Int) * ((477313995361328125 * 2 ^ 481 : Nat) : Int) = (513823698952856324926168134332814905363069048889366556966176533169437820742098211754564313851321067900941368972483554021254277070363774380760579308706524406969497 : Int) * ((477313995361328125 * 2 ^ 481 : Nat) : Int) := rfl
  have hBridge25 : ((atTab 1).lo + q11EdgeS003G016082P04AtanSeries.lo) = q11EdgeS003G016082P04AtanShifted.lo := by simpa only [hBridge14, hBridge20] using N3.eq hInt22 hInt23 hInt24
  have hInt26 : (((477313995361328125 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt27 : (((477313995361328125 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt28 : (513823698955567442923620876454628388915087416997231785890205500987049326809307875700544105055813432500377395705122580069722085646489268653306874576107204135652199 : Int) * ((477313995361328125 * 2 ^ 481 : Nat) : Int) = (513823698955567442923620876454628388915087416997231785890205500987049326809307875700544105055813432500377395705122580069722085646489268653306874576107204135652199 : Int) * ((477313995361328125 * 2 ^ 481 : Nat) : Int) := rfl
  have hBridge29 : ((atTab 1).hi + q11EdgeS003G016082P04AtanSeries.hi) = q11EdgeS003G016082P04AtanShifted.hi := by simpa only [hBridge19, hBridge21] using N3.eq hInt26 hInt27 hInt28
  simp only [q11QIFields082, q11EdgeS003G016082P04AtanIndex, add]
  exact ⟨hBridge25, hBridge29⟩
private theorem root158SharedFracBridge_4d201ab362e6f4a7 : q11EdgeS003G016082P04AtanPositive.lo = N3.frac (4167319858754763290314524661975163997998201636648870146914264641650480743740914013605231206574958630322428081371093381776902201865745790112344530555309430498096281) (((477313995361328125 * 2 ^ 481 : Nat) : Int)) := by simp only [q11EdgeS003G016082P04AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_ea167a4250b5479f : q11EdgeS003G016082P04AtanPositive.hi = N3.frac (4167319858757474408326877946827625084697788606493867255034719747110035399956563161749709709892633946781054221215068903525877111300810112040293693252705492409813863) (((477313995361328125 * 2 ^ 481 : Nat) : Int)) := by simp only [q11EdgeS003G016082P04AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G016082P04AtanPositive_exact : atanP q11EdgeS003G016082P04AtanMagnitude = q11EdgeS003G016082P04AtanPositive := by
  refine q11AtanP082_exact q11EdgeS003G016082P04AtanMagnitude q11EdgeS003G016082P04AtanReduced q11EdgeS003G016082P04AtanShifted q11EdgeS003G016082P04AtanPositive
    q11EdgeS003G016082P04AtanReduced_exact q11EdgeS003G016082P04AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G016082P04AtanMagnitude = N3.frac (128309203487699631139) (22344647806250000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (22344647806250000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 22344647806249999999 rfl
  have hInt7 : (1 : Int) * 22344647806250000000 < (128309203487699631139 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 105964555681449631138 rfl
  have hBridge8 : (1 : Rat) < q11EdgeS003G016082P04AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS003G016082P04AtanShifted.lo = N3.frac (513823698952856324926168134332814905363069048889366556966176533169437820742098211754564313851321067900941368972483554021254277070363774380760579308706524406969497) (((477313995361328125 * 2 ^ 481 : Nat) : Int)) := root158SharedFracBridge_c61cfd1f3c7a0d94
  have hBridge24 : q11EdgeS003G016082P04AtanShifted.hi = N3.frac (513823698955567442923620876454628388915087416997231785890205500987049326809307875700544105055813432500377395705122580069722085646489268653306874576107204135652199) (((477313995361328125 * 2 ^ 481 : Nat) : Int)) := root158SharedFracBridge_dc5480c01a024a2d
  have hInt25 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (((477313995361328125 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt32 : (((477313995361328125 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt33 : ((157079632679489661923 : Int) * ((477313995361328125 * 2 ^ 481 : Nat) : Int) - (513823698955567442923620876454628388915087416997231785890205500987049326809307875700544105055813432500377395705122580069722085646489268653306874576107204135652199 : Int) * 100000000000000000000) * (((477313995361328125 * 2 ^ 481 : Nat) : Int) : Int) = (4167319858754763290314524661975163997998201636648870146914264641650480743740914013605231206574958630322428081371093381776902201865745790112344530555309430498096281 : Int) * 100000000000000000000 * ((477313995361328125 * 2 ^ 481 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS003G016082P04AtanShifted.hi) = N3.frac (4167319858754763290314524661975163997998201636648870146914264641650480743740914013605231206574958630322428081371093381776902201865745790112344530555309430498096281) (((477313995361328125 * 2 ^ 481 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (((477313995361328125 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt42 : (((477313995361328125 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt43 : ((314159265358979323847 : Int) * ((477313995361328125 * 2 ^ 481 : Nat) : Int) - (513823698952856324926168134332814905363069048889366556966176533169437820742098211754564313851321067900941368972483554021254277070363774380760579308706524406969497 : Int) * 200000000000000000000) * (((477313995361328125 * 2 ^ 481 : Nat) : Int) : Int) = (4167319858757474408326877946827625084697788606493867255034719747110035399956563161749709709892633946781054221215068903525877111300810112040293693252705492409813863 : Int) * 200000000000000000000 * ((477313995361328125 * 2 ^ 481 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS003G016082P04AtanShifted.lo) = N3.frac (4167319858757474408326877946827625084697788606493867255034719747110035399956563161749709709892633946781054221215068903525877111300810112040293693252705492409813863) (((477313995361328125 * 2 ^ 481 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS003G016082P04AtanPositive.lo = N3.frac (4167319858754763290314524661975163997998201636648870146914264641650480743740914013605231206574958630322428081371093381776902201865745790112344530555309430498096281) (((477313995361328125 * 2 ^ 481 : Nat) : Int)) := root158SharedFracBridge_4d201ab362e6f4a7
  have hBridge46 : q11EdgeS003G016082P04AtanPositive.hi = N3.frac (4167319858757474408326877946827625084697788606493867255034719747110035399956563161749709709892633946781054221215068903525877111300810112040293693252705492409813863) (((477313995361328125 * 2 ^ 481 : Nat) : Int)) := root158SharedFracBridge_ea167a4250b5479f
  have hInt47 : (((477313995361328125 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt48 : (((477313995361328125 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt49 : (4167319858754763290314524661975163997998201636648870146914264641650480743740914013605231206574958630322428081371093381776902201865745790112344530555309430498096281 : Int) * ((477313995361328125 * 2 ^ 481 : Nat) : Int) = (4167319858754763290314524661975163997998201636648870146914264641650480743740914013605231206574958630322428081371093381776902201865745790112344530555309430498096281 : Int) * ((477313995361328125 * 2 ^ 481 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS003G016082P04AtanShifted.hi) = q11EdgeS003G016082P04AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((477313995361328125 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt52 : (((477313995361328125 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt53 : (4167319858757474408326877946827625084697788606493867255034719747110035399956563161749709709892633946781054221215068903525877111300810112040293693252705492409813863 : Int) * ((477313995361328125 * 2 ^ 481 : Nat) : Int) = (4167319858757474408326877946827625084697788606493867255034719747110035399956563161749709709892633946781054221215068903525877111300810112040293693252705492409813863 : Int) * ((477313995361328125 * 2 ^ 481 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS003G016082P04AtanShifted.lo) = q11EdgeS003G016082P04AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS003G016082P04AtanValue_exact : atanI q11EdgeS003G016082P04AtanArgument = q11EdgeS003G016082P04AtanValue := by
  refine q11AtanI082_exact q11EdgeS003G016082P04AtanArgument q11EdgeS003G016082P04AtanMagnitude q11EdgeS003G016082P04AtanPositive q11EdgeS003G016082P04AtanValue
    q11EdgeS003G016082P04AtanMagnitude_exact q11EdgeS003G016082P04AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G016082P04AtanArgument = N3.frac (128309203487699631139) (22344647806250000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (22344647806250000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 22344647806249999999 rfl
  have hInt7 : (0 : Int) * 22344647806250000000 ≤ (128309203487699631139 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 128309203487699631139 rfl
  have hBridge8 : (0 : Rat) ≤ q11EdgeS003G016082P04AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS003G016082P04AtanPositive.lo = N3.frac (4167319858754763290314524661975163997998201636648870146914264641650480743740914013605231206574958630322428081371093381776902201865745790112344530555309430498096281) (((477313995361328125 * 2 ^ 481 : Nat) : Int)) := root158SharedFracBridge_4d201ab362e6f4a7
  have hBridge10 : q11EdgeS003G016082P04AtanPositive.hi = N3.frac (4167319858757474408326877946827625084697788606493867255034719747110035399956563161749709709892633946781054221215068903525877111300810112040293693252705492409813863) (((477313995361328125 * 2 ^ 481 : Nat) : Int)) := root158SharedFracBridge_ea167a4250b5479f
  have hInt11 : 0 < ((477313995361328125 * 2 ^ 481) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 477313995361328125 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt12 : (1537533472501 : Int) * ((477313995361328125 * 2 ^ 481 : Nat) : Int) ≤ (4167319858754763290314524661975163997998201636648870146914264641650480743740914013605231206574958630322428081371093381776902201865745790112344530555309430498096281 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 2271792924546713302112936109810511517218626392756630460152688531816348314319453890030984687004473418532375920513760501493999047394177261831865126325380391481901056 rfl
  have hInt13 : (4167319858754763290314524661975163997998201636648870146914264641650480743740914013605231206574958630322428081371093381776902201865745790112344530555309430498096281 : Int) * 1099511627776 < ((1537533472501 : Int)+1) * ((477313995361328125 * 2 ^ 481 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 708315621582807327400784237615864322066601135631999569535208307883394108317136481807037935262825721569044251274005029586574438604899174775110873674619608518098943 rfl
  have hBridge14 : (rdn q11EdgeS003G016082P04AtanPositive.lo) = N3.frac (1537533472501) 1099511627776 := root129_rdn_cert (1537533472501 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((477313995361328125 * 2 ^ 481) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 477313995361328125 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt16 : ((1537533472503 : Int)-1) * ((477313995361328125 * 2 ^ 481 : Nat) : Int) < (4167319858757474408326877946827625084697788606493867255034719747110035399956563161749709709892633946781054221215068903525877111300810112040293693252705492409813863 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 2272590157272586577109309199144868399085595623902261316229476279825076852526192727650365696417125054903892334040288102743178735656175292015092075450053384300658687 rfl
  have hInt17 : (4167319858757474408326877946827625084697788606493867255034719747110035399956563161749709709892633946781054221215068903525877111300810112040293693252705492409813863 : Int) * 1099511627776 ≤ (1537533472503 : Int) * ((477313995361328125 * 2 ^ 481 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 707518388856934052404411148281507440199631904486368713458420559874665570110397644187656925850174085197527837747477428337394750342901144591883924549946615699341312 rfl
  have hBridge18 : (rup q11EdgeS003G016082P04AtanPositive.hi) = N3.frac (1537533472503) 1099511627776 := root129_rup_cert (1537533472503 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS003G016082P04AtanValue.lo = N3.frac (1537533472501) (1099511627776) := rfl
  have hBridge20 : q11EdgeS003G016082P04AtanValue.hi = N3.frac (1537533472503) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1537533472501 : Int) * 1099511627776 = (1537533472501 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn q11EdgeS003G016082P04AtanPositive.lo) = q11EdgeS003G016082P04AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1537533472503 : Int) * 1099511627776 = (1537533472503 : Int) * 1099511627776 := rfl
  have hBridge28 : (rup q11EdgeS003G016082P04AtanPositive.hi) = q11EdgeS003G016082P04AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS003G016082P04 : EV := ⟨⟨((-463866664295 : Rat) / 1099511627776), ((-115966665527 : Rat) / 274877906944)⟩, ⟨((1089819466259 : Rat) / 2199023255552), ((1089819468961 : Rat) / 2199023255552)⟩, ⟨((1537533472501 : Rat) / 1099511627776), ((1537533472503 : Rat) / 1099511627776)⟩⟩
theorem q11EdgeS003G016082P04AtU_exact : edge q11EdgeS003G016082P04U q11EdgeS003G016082Y = q11EdgeS003G016082P04 := by
  refine q11Edge082_exact q11EdgeS003G016082P04U q11EdgeS003G016082Y q11EdgeS003G016082P04LogArgument q11EdgeS003G016082P04AtanArgument q11EdgeS003G016082P04LogValue q11EdgeS003G016082P04AtanValue q11EdgeS003G016082P04
    q11EdgeS003G016082P04LogArgument_exact q11EdgeS003G016082P04AtanArgument_exact q11EdgeS003G016082P04LogValue_exact q11EdgeS003G016082P04AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G016082P04U = N3.frac (128309203487699631139) (79343669753721805000) := rfl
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
  have hInt18 : (0 : Int) * 79343669753721805000 ≤ (128309203487699631139 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 128309203487699631139 rfl
  have hBridge19 : (0 : Rat) ≤ q11EdgeS003G016082P04U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt21 : 0 < (15868733950744361 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 15868733950744360 rfl
  have hInt22 : (0 : Int) * 15868733950744361 ≤ (4468929561250000 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 4468929561250000 rfl
  have hBridge23 : (0 : Rat) ≤ q11EdgeS003G016082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS003G016082P04LogValue.lo = N3.frac (1089819466259) (1099511627776) := rfl
  have hBridge25 : q11EdgeS003G016082P04LogValue.hi = N3.frac (1089819468961) (1099511627776) := rfl
  have hInt26 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) * (1089819466259 : Int) * (2199023255552 : Int) = (1089819466259 : Int) * 2 * 1099511627776 := rfl
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS003G016082P04LogValue.lo) = N3.frac (1089819466259) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1 : Int) * (1089819468961 : Int) * (2199023255552 : Int) = (1089819468961 : Int) * 2 * 1099511627776 := rfl
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS003G016082P04LogValue.hi) = N3.frac (1089819468961) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS003G016082P04AtanValue.lo = N3.frac (1537533472501) (1099511627776) := rfl
  have hBridge37 : q11EdgeS003G016082P04AtanValue.hi = N3.frac (1537533472503) (1099511627776) := rfl
  have hInt38 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : ((1089819466259 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (-1109203789293 : Int) * 2199023255552 * 1 := rfl
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G016082P04LogValue.lo) - (1 : Rat)) = N3.frac (-1109203789293) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (79343669753721805000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt44 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (174478574969272077699629711360000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (128309203487699631139 : Int) * (-1109203789293 : Int) * (174478574969272077699629711360000 : Int) = (-142321054709723042375177177594727 : Int) * 79343669753721805000 * 2199023255552 := rfl
  have hBridge47 : (q11EdgeS003G016082P04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G016082P04LogValue.lo) - (1 : Rat))) = N3.frac (-142321054709723042375177177594727) (174478574969272077699629711360000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (15868733950744361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt50 : (1090491093557950485622685696 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (4468929561250000 : Int) * (1537533472501 : Int) * (1090491093557950485622685696 : Int) = (429445549166942679386640625 : Int) * 15868733950744361 * 1099511627776 := rfl
  have hBridge52 : (q11EdgeS003G016082Y * q11EdgeS003G016082P04AtanValue.lo) = N3.frac (429445549166942679386640625) (1090491093557950485622685696) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (174478574969272077699629711360000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (1090491093557950485622685696 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt55 : (174478574969272077699629711360000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt56 : ((-142321054709723042375177177594727 : Int) * 1090491093557950485622685696 + (429445549166942679386640625 : Int) * 174478574969272077699629711360000) * (174478574969272077699629711360000 : Int) = (-73609766843012213673314677594727 : Int) * 174478574969272077699629711360000 * 1090491093557950485622685696 := rfl
  have hBridge57 : ((q11EdgeS003G016082P04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G016082P04LogValue.lo) - (1 : Rat))) + (q11EdgeS003G016082Y * q11EdgeS003G016082P04AtanValue.lo)) = N3.frac (-73609766843012213673314677594727) (174478574969272077699629711360000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt59 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt60 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt61 : ((1089819468961 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (-1109203786591 : Int) * 2199023255552 * 1 := rfl
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G016082P04LogValue.hi) - (1 : Rat)) = N3.frac (-1109203786591) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (79343669753721805000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt64 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt65 : (174478574969272077699629711360000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt66 : (128309203487699631139 : Int) * (-1109203786591 : Int) * (174478574969272077699629711360000 : Int) = (-142321054363031574551412774257149 : Int) * 79343669753721805000 * 2199023255552 := rfl
  have hBridge67 : (q11EdgeS003G016082P04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G016082P04LogValue.hi) - (1 : Rat))) = N3.frac (-142321054363031574551412774257149) (174478574969272077699629711360000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (15868733950744361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : (1090491093557950485622685696 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt71 : (4468929561250000 : Int) * (1537533472503 : Int) * (1090491093557950485622685696 : Int) = (429445549167501295581796875 : Int) * 15868733950744361 * 1099511627776 := rfl
  have hBridge72 : (q11EdgeS003G016082Y * q11EdgeS003G016082P04AtanValue.hi) = N3.frac (429445549167501295581796875) (1090491093557950485622685696) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (174478574969272077699629711360000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (1090491093557950485622685696 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (174478574969272077699629711360000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : ((-142321054363031574551412774257149 : Int) * 1090491093557950485622685696 + (429445549167501295581796875 : Int) * 174478574969272077699629711360000) * (174478574969272077699629711360000 : Int) = (-73609766496231367258325274257149 : Int) * 174478574969272077699629711360000 * 1090491093557950485622685696 := rfl
  have hBridge77 : ((q11EdgeS003G016082P04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G016082P04LogValue.hi) - (1 : Rat))) + (q11EdgeS003G016082Y * q11EdgeS003G016082P04AtanValue.hi)) = N3.frac (-73609766496231367258325274257149) (174478574969272077699629711360000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (174478574969272077699629711360000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt79 : (-463866664295 : Int) * 174478574969272077699629711360000 ≤ (-73609766843012213673314677594727 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 169129099815945709585947686862848 rfl
  have hInt80 : (-73609766843012213673314677594727 : Int) * 1099511627776 < ((-463866664295 : Int)+1) * 174478574969272077699629711360000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 5349475153326368113682024497151 rfl
  have hBridge81 : (rdn ((q11EdgeS003G016082P04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G016082P04LogValue.lo) - (1 : Rat))) + (q11EdgeS003G016082Y * q11EdgeS003G016082P04AtanValue.lo))) = N3.frac (-463866664295) 1099511627776 := root129_rdn_cert (-463866664295 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (174478574969272077699629711360000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt83 : ((-463866662108 : Int)-1) * 174478574969272077699629711360000 < (-73609766496231367258325274257149 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 48537140271236727686792663269375 rfl
  have hInt84 : (-73609766496231367258325274257149 : Int) * 1099511627776 ≤ (-463866662108 : Int) * 174478574969272077699629711360000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 125941434698035350012837048090624 rfl
  have hBridge85 : (rup ((q11EdgeS003G016082P04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G016082P04LogValue.hi) - (1 : Rat))) + (q11EdgeS003G016082Y * q11EdgeS003G016082P04AtanValue.hi))) = N3.frac (-463866662108) 1099511627776 := root129_rup_cert (-463866662108 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS003G016082P04.g.lo = N3.frac (-463866664295) (1099511627776) := rfl
  have hInt87 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (-463866664295 : Int) * 1099511627776 = (-463866664295 : Int) * 1099511627776 := rfl
  have hBridge90 : (rdn ((q11EdgeS003G016082P04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G016082P04LogValue.lo) - (1 : Rat))) + (q11EdgeS003G016082Y * q11EdgeS003G016082P04AtanValue.lo))) = q11EdgeS003G016082P04.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS003G016082P04.g.hi = N3.frac (-115966665527) (274877906944) := rfl
  have hInt92 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (-463866662108 : Int) * 274877906944 = (-115966665527 : Int) * 1099511627776 := rfl
  have hBridge95 : (rup ((q11EdgeS003G016082P04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G016082P04LogValue.hi) - (1 : Rat))) + (q11EdgeS003G016082Y * q11EdgeS003G016082P04AtanValue.hi))) = q11EdgeS003G016082P04.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS003G016082P04.l.lo = N3.frac (1089819466259) (2199023255552) := rfl
  have hInt97 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (1089819466259 : Int) * 2199023255552 = (1089819466259 : Int) * 2199023255552 := rfl
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS003G016082P04LogValue.lo) = q11EdgeS003G016082P04.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS003G016082P04.l.hi = N3.frac (1089819468961) (2199023255552) := rfl
  have hInt102 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (1089819468961 : Int) * 2199023255552 = (1089819468961 : Int) * 2199023255552 := rfl
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS003G016082P04LogValue.hi) = q11EdgeS003G016082P04.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS003G016082P04.a.lo = N3.frac (1537533472501) (1099511627776) := rfl
  have hInt107 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (1537533472501 : Int) * 1099511627776 = (1537533472501 : Int) * 1099511627776 := rfl
  have hBridge110 : q11EdgeS003G016082P04AtanValue.lo = q11EdgeS003G016082P04.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS003G016082P04.a.hi = N3.frac (1537533472503) (1099511627776) := rfl
  have hInt112 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt113 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt114 : (1537533472503 : Int) * 1099511627776 = (1537533472503 : Int) * 1099511627776 := rfl
  have hBridge115 : q11EdgeS003G016082P04AtanValue.hi = q11EdgeS003G016082P04.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS003G016082P04_exact : edge (q11EdgeS003G016082X - pinnedEdge 4) q11EdgeS003G016082Y = q11EdgeS003G016082P04 := by
  rw [q11EdgeS003G016082P04U_exact]
  exact q11EdgeS003G016082P04AtU_exact

end Li2Lean.P0.Q11Data
end
