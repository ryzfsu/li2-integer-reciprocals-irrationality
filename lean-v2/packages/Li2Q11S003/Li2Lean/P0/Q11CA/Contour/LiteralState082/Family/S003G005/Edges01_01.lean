/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
import N3IntBridge
public import Li2Lean.P0.Q11CA.Contour.LiteralState082.S003G005.Coordinates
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
def q11EdgeS003G005082P01U : Rat := ((50662588993306831807 : Rat) / 25233075031784402500)
def q11EdgeS003G005082P01LogArgument : Rat := ((2597254642859249170261385146459786885249 : Rat) / 636708075559661425235623242282006250000)
def q11EdgeS003G005082P01AtanArgument : Rat := ((7237512713329547401 : Rat) / 789687607500000000)
theorem q11EdgeS003G005082P01U_exact : q11EdgeS003G005082X - pinnedEdge 1 = q11EdgeS003G005082P01U := by
  have hBridge1 : q11EdgeS003G005082X = N3.frac (120249984260451965489) (50466150063568805000) := rfl
  have hBridge2 : pinnedEdge 1 = N3.frac (12) (32) := by simp only [pinnedEdge, pinnedEdge32Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (50466150063568805000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (32 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (25233075031784402500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((120249984260451965489 : Int) * 32 - (12 : Int) * 50466150063568805000) * (25233075031784402500 : Int) = (50662588993306831807 : Int) * 50466150063568805000 * 32 := rfl
  have hBridge7 : (q11EdgeS003G005082X - pinnedEdge 1) = N3.frac (50662588993306831807) (25233075031784402500) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS003G005082P01U = N3.frac (50662588993306831807) (25233075031784402500) := rfl
  have hInt9 : (25233075031784402500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (25233075031784402500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (50662588993306831807 : Int) * 25233075031784402500 = (50662588993306831807 : Int) * 25233075031784402500 := rfl
  have hBridge12 : (q11EdgeS003G005082X - pinnedEdge 1) = q11EdgeS003G005082P01U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS003G005082P01LogArgument_exact : q11EdgeS003G005082P01U ^ 2 + q11EdgeS003G005082Y ^ 2 = q11EdgeS003G005082P01LogArgument := by
  have hBridge1 : q11EdgeS003G005082P01U = N3.frac (50662588993306831807) (25233075031784402500) := rfl
  have hInt2 : (25233075031784402500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (25233075031784402500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (636708075559661425235623242282006250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (50662588993306831807 : Int) * (50662588993306831807 : Int) * (636708075559661425235623242282006250000 : Int) = (2566697923504734541505135146459786885249 : Int) * 25233075031784402500 * 25233075031784402500 := rfl
  have hBridge6 : (q11EdgeS003G005082P01U * q11EdgeS003G005082P01U) = N3.frac (2566697923504734541505135146459786885249) (636708075559661425235623242282006250000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G005082P01U ^ 2) = (q11EdgeS003G005082P01U * q11EdgeS003G005082P01U) := pow_two q11EdgeS003G005082P01U
  have hBridge8 : (q11EdgeS003G005082P01U ^ 2) = N3.frac (2566697923504734541505135146459786885249) (636708075559661425235623242282006250000) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G005082Y = N3.frac (2211125301000000) (10093230012713761) := rfl
  have hInt10 : (10093230012713761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (10093230012713761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (101873292089545828037699718765121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2211125301000000 : Int) * (2211125301000000 : Int) * (101873292089545828037699718765121 : Int) = (4889075096722340601000000000000 : Int) * 10093230012713761 * 10093230012713761 := rfl
  have hBridge14 : (q11EdgeS003G005082Y * q11EdgeS003G005082Y) = N3.frac (4889075096722340601000000000000) (101873292089545828037699718765121) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge9).trans (N3.mul hInt10 hInt11 hInt12 hInt13)
  have hBridge15 : (q11EdgeS003G005082Y ^ 2) = (q11EdgeS003G005082Y * q11EdgeS003G005082Y) := pow_two q11EdgeS003G005082Y
  have hBridge16 : (q11EdgeS003G005082Y ^ 2) = N3.frac (4889075096722340601000000000000) (101873292089545828037699718765121) := hBridge15.trans hBridge14
  have hInt17 : (636708075559661425235623242282006250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (101873292089545828037699718765121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (636708075559661425235623242282006250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : ((2566697923504734541505135146459786885249 : Int) * 101873292089545828037699718765121 + (4889075096722340601000000000000 : Int) * 636708075559661425235623242282006250000) * (636708075559661425235623242282006250000 : Int) = (2597254642859249170261385146459786885249 : Int) * 636708075559661425235623242282006250000 * 101873292089545828037699718765121 := rfl
  have hBridge21 : ((q11EdgeS003G005082P01U ^ 2) + (q11EdgeS003G005082Y ^ 2)) = N3.frac (2597254642859249170261385146459786885249) (636708075559661425235623242282006250000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS003G005082P01LogArgument = N3.frac (2597254642859249170261385146459786885249) (636708075559661425235623242282006250000) := rfl
  have hInt23 : (636708075559661425235623242282006250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (636708075559661425235623242282006250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (2597254642859249170261385146459786885249 : Int) * 636708075559661425235623242282006250000 = (2597254642859249170261385146459786885249 : Int) * 636708075559661425235623242282006250000 := rfl
  have hBridge26 : ((q11EdgeS003G005082P01U ^ 2) + (q11EdgeS003G005082Y ^ 2)) = q11EdgeS003G005082P01LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS003G005082P01AtanArgument_exact : q11EdgeS003G005082P01U / q11EdgeS003G005082Y = q11EdgeS003G005082P01AtanArgument := by
  have hBridge1 : q11EdgeS003G005082P01U = N3.frac (50662588993306831807) (25233075031784402500) := rfl
  have hBridge2 : q11EdgeS003G005082Y = N3.frac (2211125301000000) (10093230012713761) := rfl
  have hInt3 : (25233075031784402500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (10093230012713761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (789687607500000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (2211125301000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (50662588993306831807 : Int) * 10093230012713761 * (789687607500000000 : Int) = (7237512713329547401 : Int) * 25233075031784402500 * (2211125301000000 : Int) := rfl
  have hBridge8 : (q11EdgeS003G005082P01U / q11EdgeS003G005082Y) = N3.frac (7237512713329547401) (789687607500000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS003G005082P01AtanArgument = N3.frac (7237512713329547401) (789687607500000000) := rfl
  have hInt10 : (789687607500000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (789687607500000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (7237512713329547401 : Int) * 789687607500000000 = (7237512713329547401 : Int) * 789687607500000000 := rfl
  have hBridge13 : (q11EdgeS003G005082P01U / q11EdgeS003G005082Y) = q11EdgeS003G005082P01AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS003G005082P01LogK : Int := 2
def q11EdgeS003G005082P01LogDown : Rat := ((1121279825769 : Rat) / 1099511627776)
def q11EdgeS003G005082P01LogUp : Rat := ((560639912885 : Rat) / 549755813888)
def q11EdgeS003G005082P01LogY : Rat := ((21768197993 : Rat) / 2220791453545)
theorem q11EdgeS003G005082P01LogK_exact : logRed q11EdgeS003G005082P01LogArgument = q11EdgeS003G005082P01LogK := by
  have hBridge1 : q11EdgeS003G005082P01LogArgument = N3.frac (2597254642859249170261385146459786885249) (636708075559661425235623242282006250000) := rfl
  have hInt2 : (636708075559661425235623242282006250000 : Nat) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.natNe0 _ rfl
  have hInt3 : (98268953568633485943629427179104927249 : Int) * 2597254642859249170261385146459786885249 + (-400857953121936721815218741525989980873 : Int) * 636708075559661425235623242282006250000 = 1 := rfl
  have hBridge4 : q11EdgeS003G005082P01LogArgument.num = (2597254642859249170261385146459786885249 : Int) ∧ q11EdgeS003G005082P01LogArgument.den = (636708075559661425235623242282006250000 : Nat) := N3.canonical hInt2 (98268953568633485943629427179104927249) (-400857953121936721815218741525989980873) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 130 ≤ 2597254642859249170261385146459786885249 := Nat.le_of_ble_eq_true rfl
  have hInt6 : (2597254642859249170261385146459786885249 : Nat) < 2 ^ (130 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge7 : Nat.log2 2597254642859249170261385146459786885249 = 130 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 128 ≤ 636708075559661425235623242282006250000 := Nat.le_of_ble_eq_true rfl
  have hInt9 : (636708075559661425235623242282006250000 : Nat) < 2 ^ (128 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge10 : Nat.log2 636708075559661425235623242282006250000 = 128 := N3.log2 hInt8 hInt9
  have hBridge11 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt12 : 0 ≤ (2 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hInt13 : ((2 : Int) ^ 2) = 4 := rfl
  have hBridge14 : pow2z (2 : Int) = (4 : Rat) := by rw [root129_pow2z_nonneg _ hInt12]; exact_mod_cast hInt13
  have hBridge15 : pow2z (2 : Int) = (4 : Rat) := hBridge14
  have hBridge16 : pow2z (2 : Int) = N3.frac (4) (1) := hBridge15.trans hBridge11
  have hInt17 : (636708075559661425235623242282006250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (2546832302238645700942492969128025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (2597254642859249170261385146459786885249 : Int) * 1 * (2546832302238645700942492969128025000000 : Int) = (2597254642859249170261385146459786885249 : Int) * 636708075559661425235623242282006250000 * (4 : Int) := rfl
  have hBridge22 : (q11EdgeS003G005082P01LogArgument / pow2z (2 : Int)) = N3.frac (2597254642859249170261385146459786885249) (2546832302238645700942492969128025000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt39 : 0 < (2546832302238645700942492969128025000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2546832302238645700942492969128024999999 rfl
  have hInt40 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt41 : (2597254642859249170261385146459786885249 : Int) * 3 ≤ (4 : Int) * 2546832302238645700942492969128025000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2395565280376835292985816437132739344253 rfl
  have hBridge42 : (q11EdgeS003G005082P01LogArgument / pow2z (2 : Int)) ≤ ((4 : Rat) / (3 : Rat)) := by simpa only [hBridge22, hBridge30] using N3.le hInt39 hInt40 hInt41
  have hInt43 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt44 : 0 < (2546832302238645700942492969128025000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2546832302238645700942492969128024999999 rfl
  have hInt45 : (2 : Int) * 2546832302238645700942492969128025000000 ≤ (2597254642859249170261385146459786885249 : Int) * 3 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2698099324100456108899169501123310655747 rfl
  have hBridge46 : ((2 : Rat) / (3 : Rat)) ≤ (q11EdgeS003G005082P01LogArgument / pow2z (2 : Int)) := by simpa only [hBridge38, hBridge22] using N3.le hInt43 hInt44 hInt45
  have hInt47 : (130 : Int) - 128 = 2 := rfl
  have he : (Nat.log2 q11EdgeS003G005082P01LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS003G005082P01LogArgument.den : Int) = 2 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 2597254642859249170261385146459786885249 : Int) - (Nat.log2 636708075559661425235623242282006250000 : Int)) = 2
    rw [hBridge7, hBridge10]
    exact hInt47
  exact root129_logRed_middle q11EdgeS003G005082P01LogArgument (2) he hBridge42 hBridge46
theorem q11EdgeS003G005082P01LogDown_exact : rdn (q11EdgeS003G005082P01LogArgument / pow2z q11EdgeS003G005082P01LogK) = q11EdgeS003G005082P01LogDown := by
  have hBridge1 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt2 : 0 ≤ (2 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hInt3 : ((2 : Int) ^ 2) = 4 := rfl
  have hBridge4 : pow2z (2 : Int) = (4 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (2 : Int) = (4 : Rat) := hBridge4
  have hBridge6 : pow2z (2 : Int) = N3.frac (4) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS003G005082P01LogK = pow2z (2 : Int) := by simp only [q11EdgeS003G005082P01LogK]
  have hBridge8 : pow2z q11EdgeS003G005082P01LogK = N3.frac (4) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G005082P01LogArgument = N3.frac (2597254642859249170261385146459786885249) (636708075559661425235623242282006250000) := rfl
  have hInt10 : (636708075559661425235623242282006250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (2546832302238645700942492969128025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (2597254642859249170261385146459786885249 : Int) * 1 * (2546832302238645700942492969128025000000 : Int) = (2597254642859249170261385146459786885249 : Int) * 636708075559661425235623242282006250000 * (4 : Int) := rfl
  have hBridge15 : (q11EdgeS003G005082P01LogArgument / pow2z q11EdgeS003G005082P01LogK) = N3.frac (2597254642859249170261385146459786885249) (2546832302238645700942492969128025000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (2546832302238645700942492969128025000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : (1121279825769 : Int) * 2546832302238645700942492969128025000000 ≤ (2597254642859249170261385146459786885249 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1936789839953558268089074071108688076224 rfl
  have hInt18 : (2597254642859249170261385146459786885249 : Int) * 1099511627776 < ((1121279825769 : Int)+1) * 2546832302238645700942492969128025000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 610042462285087432853418898019336923775 rfl
  have hBridge19 : (rdn (q11EdgeS003G005082P01LogArgument / pow2z q11EdgeS003G005082P01LogK)) = N3.frac (1121279825769) 1099511627776 := root129_rdn_cert (1121279825769 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS003G005082P01LogDown = N3.frac (1121279825769) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1121279825769 : Int) * 1099511627776 = (1121279825769 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn (q11EdgeS003G005082P01LogArgument / pow2z q11EdgeS003G005082P01LogK)) = q11EdgeS003G005082P01LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS003G005082P01LogUp_exact : rup (q11EdgeS003G005082P01LogArgument / pow2z q11EdgeS003G005082P01LogK) = q11EdgeS003G005082P01LogUp := by
  have hBridge1 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt2 : 0 ≤ (2 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hInt3 : ((2 : Int) ^ 2) = 4 := rfl
  have hBridge4 : pow2z (2 : Int) = (4 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (2 : Int) = (4 : Rat) := hBridge4
  have hBridge6 : pow2z (2 : Int) = N3.frac (4) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS003G005082P01LogK = pow2z (2 : Int) := by simp only [q11EdgeS003G005082P01LogK]
  have hBridge8 : pow2z q11EdgeS003G005082P01LogK = N3.frac (4) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G005082P01LogArgument = N3.frac (2597254642859249170261385146459786885249) (636708075559661425235623242282006250000) := rfl
  have hInt10 : (636708075559661425235623242282006250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (2546832302238645700942492969128025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (2597254642859249170261385146459786885249 : Int) * 1 * (2546832302238645700942492969128025000000 : Int) = (2597254642859249170261385146459786885249 : Int) * 636708075559661425235623242282006250000 * (4 : Int) := rfl
  have hBridge15 : (q11EdgeS003G005082P01LogArgument / pow2z q11EdgeS003G005082P01LogK) = N3.frac (2597254642859249170261385146459786885249) (2546832302238645700942492969128025000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (2546832302238645700942492969128025000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : ((1121279825770 : Int)-1) * 2546832302238645700942492969128025000000 < (2597254642859249170261385146459786885249 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1936789839953558268089074071108688076223 rfl
  have hInt18 : (2597254642859249170261385146459786885249 : Int) * 1099511627776 ≤ (1121279825770 : Int) * 2546832302238645700942492969128025000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 610042462285087432853418898019336923776 rfl
  have hBridge19 : (rup (q11EdgeS003G005082P01LogArgument / pow2z q11EdgeS003G005082P01LogK)) = N3.frac (1121279825770) 1099511627776 := root129_rup_cert (1121279825770 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS003G005082P01LogUp = N3.frac (560639912885) (549755813888) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1121279825770 : Int) * 549755813888 = (560639912885 : Int) * 1099511627776 := rfl
  have hBridge24 : (rup (q11EdgeS003G005082P01LogArgument / pow2z q11EdgeS003G005082P01LogK)) = q11EdgeS003G005082P01LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS003G005082P01LogY_exact : logCoordinate q11EdgeS003G005082P01LogDown = q11EdgeS003G005082P01LogY := by
  have hBridge1 : q11EdgeS003G005082P01LogDown = N3.frac (1121279825769) (1099511627776) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((1121279825769 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (21768197993 : Int) * 1099511627776 * 1 := rfl
  have hBridge7 : (q11EdgeS003G005082P01LogDown - (1 : Rat)) = N3.frac (21768197993) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : ((1121279825769 : Int) * 1 + (1 : Int) * 1099511627776) * (1099511627776 : Int) = (2220791453545 : Int) * 1099511627776 * 1 := rfl
  have hBridge13 : (q11EdgeS003G005082P01LogDown + (1 : Rat)) = N3.frac (2220791453545) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (2220791453545 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (2220791453545 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (21768197993 : Int) * 1099511627776 * (2220791453545 : Int) = (21768197993 : Int) * 1099511627776 * (2220791453545 : Int) := rfl
  have hBridge19 : ((q11EdgeS003G005082P01LogDown - (1 : Rat)) / (q11EdgeS003G005082P01LogDown + (1 : Rat))) = N3.frac (21768197993) (2220791453545) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS003G005082P01LogDown = ((q11EdgeS003G005082P01LogDown - (1 : Rat)) / (q11EdgeS003G005082P01LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS003G005082P01LogDown = N3.frac (21768197993) (2220791453545) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS003G005082P01LogY = N3.frac (21768197993) (2220791453545) := rfl
  have hInt23 : (2220791453545 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (2220791453545 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (21768197993 : Int) * 2220791453545 = (21768197993 : Int) * 2220791453545 := rfl
  have hBridge26 : logCoordinate q11EdgeS003G005082P01LogDown = q11EdgeS003G005082P01LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS003G005082P01LogH0 : Rat := ((288886254744633204704355699731704267898945619116574812388781794324859775108397792260326880523418649506956534882655818010124516 : Rat) / 288877002520300292450557686078795524308373088679413397644791546738796988841334766839864460746554650398363392575775221669921875)
def q11EdgeS003G005082P01LogH1 : Rat := ((19525456504103178597284019401858408640886614865152782245538216436386224879051808532402483359539239809 : Rat) / 58572992692604146834940518183806555990478907639776943342814833909532924643137741262199080093351171875)
def q11EdgeS003G005082P01LogH2 : Rat := ((2375426848987676548985565002788440365599746632242280742002294620328476579616 : Rat) / 11876319135950484779293385909040563953294953602307075057335605184618388421875)
def q11EdgeS003G005082P01LogH3 : Rat := ((344033488956611323604677856380864179160838596617209 : Rat) / 2408054458804412200716939166401231740399753092711875)
def q11EdgeS003G005082P01LogH4 : Rat := ((54255326171518414866789716 : Rat) / 488259553333712875413635475)
def q11EdgeS003G005082P01LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS003G005082P01LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS003G005082P01LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS003G005082P01LogP1 : Rat := ((473854443862449228049 : Rat) / 4931914680138513893067025)
def q11EdgeS003G005082P01LogP2 : Rat := ((224538033968191046889696414376316008346401 : Rat) / 24323782412165779805221607741426583236361142350625)
def q11EdgeS003G005082P01LogP3 : Rat := ((106398345211964902305010485484358249557784164096477583437401649 : Rat) / 119962819555055401811044302111520848013080339417243182397329345299175640625)
def q11EdgeS003G005082P01LogP4 : Rat := ((50417328698300516411040304979788157507494303587432831505679817149796547094409652801 : Rat) / 591646390834385321565055739230369252429079875149262053967826605146797218617552942042414950437890625)
def q11EdgeS003G005082P01LogP5 : Rat := ((23890475251363492466707837163667410644553808541986372234283058001570535046546257880820523824596560615249 : Rat) / 2917949520407073661116744303826217417256293825044579774189813603422191806478128957978428896429844953518822147230052744140625)
def q11EdgeS003G005082P01LogP6 : Rat := ((11320607863844454651608721535537121702450667910365712231745952892206289756106756682368290092755776345293668982788936547919201 : Rat) / 14391078075598782712947658709991228942182894795023241501608215553877310970664641473264277264793374106260092426914524928398485248479345193379150390625)
theorem q11EdgeS003G005082P01LogH6_exact : hsum (q11EdgeS003G005082P01LogY ^ 2) 6 0 = q11EdgeS003G005082P01LogH6 := by
  have hBridge1 : q11EdgeS003G005082P01LogY = N3.frac (21768197993) (2220791453545) := rfl
  have hInt2 : (2220791453545 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2220791453545 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4931914680138513893067025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (21768197993 : Int) * (21768197993 : Int) * (4931914680138513893067025 : Int) = (473854443862449228049 : Int) * 2220791453545 * 2220791453545 := rfl
  have hBridge6 : (q11EdgeS003G005082P01LogY * q11EdgeS003G005082P01LogY) = N3.frac (473854443862449228049) (4931914680138513893067025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G005082P01LogY ^ 2) = (q11EdgeS003G005082P01LogY * q11EdgeS003G005082P01LogY) := pow_two q11EdgeS003G005082P01LogY
  have hBridge8 : (q11EdgeS003G005082P01LogY ^ 2) = N3.frac (473854443862449228049) (4931914680138513893067025) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G005082P01LogH6 = N3.frac (0) (1) := rfl
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge14 : (0 : Rat) = q11EdgeS003G005082P01LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS003G005082P01LogH5_exact : hsum (q11EdgeS003G005082P01LogY ^ 2) 5 1 = q11EdgeS003G005082P01LogH5 := by
  have hBridge1 : q11EdgeS003G005082P01LogY = N3.frac (21768197993) (2220791453545) := rfl
  have hInt2 : (2220791453545 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2220791453545 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4931914680138513893067025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (21768197993 : Int) * (21768197993 : Int) * (4931914680138513893067025 : Int) = (473854443862449228049 : Int) * 2220791453545 * 2220791453545 := rfl
  have hBridge6 : (q11EdgeS003G005082P01LogY * q11EdgeS003G005082P01LogY) = N3.frac (473854443862449228049) (4931914680138513893067025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G005082P01LogY ^ 2) = (q11EdgeS003G005082P01LogY * q11EdgeS003G005082P01LogY) := pow_two q11EdgeS003G005082P01LogY
  have hBridge8 : (q11EdgeS003G005082P01LogY ^ 2) = N3.frac (473854443862449228049) (4931914680138513893067025) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G005082P01LogH5 = N3.frac (1) (11) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G005082P01LogH6 = N3.frac (0) (1) := rfl
  have hInt19 : (4931914680138513893067025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (473854443862449228049 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 4931914680138513893067025 * 1 := rfl
  have hBridge23 : ((q11EdgeS003G005082P01LogY ^ 2) * q11EdgeS003G005082P01LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS003G005082P01LogY ^ 2) * q11EdgeS003G005082P01LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS003G005082P01LogY ^ 2) * q11EdgeS003G005082P01LogH6)) = q11EdgeS003G005082P01LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G005082P01LogY ^ 2) 5 0 q11EdgeS003G005082P01LogH6 q11EdgeS003G005082P01LogH5 q11EdgeS003G005082P01LogH6_exact hBridge32
theorem q11EdgeS003G005082P01LogH4_exact : hsum (q11EdgeS003G005082P01LogY ^ 2) 4 2 = q11EdgeS003G005082P01LogH4 := by
  have hBridge1 : q11EdgeS003G005082P01LogY = N3.frac (21768197993) (2220791453545) := rfl
  have hInt2 : (2220791453545 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2220791453545 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4931914680138513893067025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (21768197993 : Int) * (21768197993 : Int) * (4931914680138513893067025 : Int) = (473854443862449228049 : Int) * 2220791453545 * 2220791453545 := rfl
  have hBridge6 : (q11EdgeS003G005082P01LogY * q11EdgeS003G005082P01LogY) = N3.frac (473854443862449228049) (4931914680138513893067025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G005082P01LogY ^ 2) = (q11EdgeS003G005082P01LogY * q11EdgeS003G005082P01LogY) := pow_two q11EdgeS003G005082P01LogY
  have hBridge8 : (q11EdgeS003G005082P01LogY ^ 2) = N3.frac (473854443862449228049) (4931914680138513893067025) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G005082P01LogH4 = N3.frac (54255326171518414866789716) (488259553333712875413635475) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G005082P01LogH5 = N3.frac (1) (11) := rfl
  have hInt19 : (4931914680138513893067025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (54251061481523652823737275 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (473854443862449228049 : Int) * (1 : Int) * (54251061481523652823737275 : Int) = (473854443862449228049 : Int) * 4931914680138513893067025 * 11 := rfl
  have hBridge23 : ((q11EdgeS003G005082P01LogY ^ 2) * q11EdgeS003G005082P01LogH5) = N3.frac (473854443862449228049) (54251061481523652823737275) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (54251061481523652823737275 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (488259553333712875413635475 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 54251061481523652823737275 + (473854443862449228049 : Int) * 9) * (488259553333712875413635475 : Int) = (54255326171518414866789716 : Int) * 9 * 54251061481523652823737275 := rfl
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS003G005082P01LogY ^ 2) * q11EdgeS003G005082P01LogH5)) = N3.frac (54255326171518414866789716) (488259553333712875413635475) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (488259553333712875413635475 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (488259553333712875413635475 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (54255326171518414866789716 : Int) * 488259553333712875413635475 = (54255326171518414866789716 : Int) * 488259553333712875413635475 := rfl
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS003G005082P01LogY ^ 2) * q11EdgeS003G005082P01LogH5)) = q11EdgeS003G005082P01LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G005082P01LogY ^ 2) 4 1 q11EdgeS003G005082P01LogH5 q11EdgeS003G005082P01LogH4 q11EdgeS003G005082P01LogH5_exact hBridge32
theorem q11EdgeS003G005082P01LogH3_exact : hsum (q11EdgeS003G005082P01LogY ^ 2) 3 3 = q11EdgeS003G005082P01LogH3 := by
  have hBridge1 : q11EdgeS003G005082P01LogY = N3.frac (21768197993) (2220791453545) := rfl
  have hInt2 : (2220791453545 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2220791453545 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4931914680138513893067025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (21768197993 : Int) * (21768197993 : Int) * (4931914680138513893067025 : Int) = (473854443862449228049 : Int) * 2220791453545 * 2220791453545 := rfl
  have hBridge6 : (q11EdgeS003G005082P01LogY * q11EdgeS003G005082P01LogY) = N3.frac (473854443862449228049) (4931914680138513893067025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G005082P01LogY ^ 2) = (q11EdgeS003G005082P01LogY * q11EdgeS003G005082P01LogY) := pow_two q11EdgeS003G005082P01LogY
  have hBridge8 : (q11EdgeS003G005082P01LogY ^ 2) = N3.frac (473854443862449228049) (4931914680138513893067025) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G005082P01LogH3 = N3.frac (344033488956611323604677856380864179160838596617209) (2408054458804412200716939166401231740399753092711875) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G005082P01LogH4 = N3.frac (54255326171518414866789716) (488259553333712875413635475) := rfl
  have hInt19 : (4931914680138513893067025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (488259553333712875413635475 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (2408054458804412200716939166401231740399753092711875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (473854443862449228049 : Int) * (54255326171518414866789716 : Int) * (2408054458804412200716939166401231740399753092711875 : Int) = (25709127409580645115118323545359103731011944084 : Int) * 4931914680138513893067025 * 488259553333712875413635475 := rfl
  have hBridge23 : ((q11EdgeS003G005082P01LogY ^ 2) * q11EdgeS003G005082P01LogH4) = N3.frac (25709127409580645115118323545359103731011944084) (2408054458804412200716939166401231740399753092711875) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (2408054458804412200716939166401231740399753092711875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (2408054458804412200716939166401231740399753092711875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 2408054458804412200716939166401231740399753092711875 + (25709127409580645115118323545359103731011944084 : Int) * 7) * (2408054458804412200716939166401231740399753092711875 : Int) = (344033488956611323604677856380864179160838596617209 : Int) * 7 * 2408054458804412200716939166401231740399753092711875 := rfl
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS003G005082P01LogY ^ 2) * q11EdgeS003G005082P01LogH4)) = N3.frac (344033488956611323604677856380864179160838596617209) (2408054458804412200716939166401231740399753092711875) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (2408054458804412200716939166401231740399753092711875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (2408054458804412200716939166401231740399753092711875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (344033488956611323604677856380864179160838596617209 : Int) * 2408054458804412200716939166401231740399753092711875 = (344033488956611323604677856380864179160838596617209 : Int) * 2408054458804412200716939166401231740399753092711875 := rfl
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS003G005082P01LogY ^ 2) * q11EdgeS003G005082P01LogH4)) = q11EdgeS003G005082P01LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G005082P01LogY ^ 2) 3 2 q11EdgeS003G005082P01LogH4 q11EdgeS003G005082P01LogH3 q11EdgeS003G005082P01LogH4_exact hBridge32
theorem q11EdgeS003G005082P01LogH2_exact : hsum (q11EdgeS003G005082P01LogY ^ 2) 2 4 = q11EdgeS003G005082P01LogH2 := by
  have hBridge1 : q11EdgeS003G005082P01LogY = N3.frac (21768197993) (2220791453545) := rfl
  have hInt2 : (2220791453545 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2220791453545 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4931914680138513893067025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (21768197993 : Int) * (21768197993 : Int) * (4931914680138513893067025 : Int) = (473854443862449228049 : Int) * 2220791453545 * 2220791453545 := rfl
  have hBridge6 : (q11EdgeS003G005082P01LogY * q11EdgeS003G005082P01LogY) = N3.frac (473854443862449228049) (4931914680138513893067025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G005082P01LogY ^ 2) = (q11EdgeS003G005082P01LogY * q11EdgeS003G005082P01LogY) := pow_two q11EdgeS003G005082P01LogY
  have hBridge8 : (q11EdgeS003G005082P01LogY ^ 2) = N3.frac (473854443862449228049) (4931914680138513893067025) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G005082P01LogH2 = N3.frac (2375426848987676548985565002788440365599746632242280742002294620328476579616) (11876319135950484779293385909040563953294953602307075057335605184618388421875) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G005082P01LogH3 = N3.frac (344033488956611323604677856380864179160838596617209) (2408054458804412200716939166401231740399753092711875) := rfl
  have hInt19 : (4931914680138513893067025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (2408054458804412200716939166401231740399753092711875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (11876319135950484779293385909040563953294953602307075057335605184618388421875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (473854443862449228049 : Int) * (344033488956611323604677856380864179160838596617209 : Int) * (11876319135950484779293385909040563953294953602307075057335605184618388421875 : Int) = (163021797579593126887820980327574940755911780865730535173583404798895241 : Int) * 4931914680138513893067025 * 2408054458804412200716939166401231740399753092711875 := rfl
  have hBridge23 : ((q11EdgeS003G005082P01LogY ^ 2) * q11EdgeS003G005082P01LogH3) = N3.frac (163021797579593126887820980327574940755911780865730535173583404798895241) (11876319135950484779293385909040563953294953602307075057335605184618388421875) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (11876319135950484779293385909040563953294953602307075057335605184618388421875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11876319135950484779293385909040563953294953602307075057335605184618388421875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 11876319135950484779293385909040563953294953602307075057335605184618388421875 + (163021797579593126887820980327574940755911780865730535173583404798895241 : Int) * 5) * (11876319135950484779293385909040563953294953602307075057335605184618388421875 : Int) = (2375426848987676548985565002788440365599746632242280742002294620328476579616 : Int) * 5 * 11876319135950484779293385909040563953294953602307075057335605184618388421875 := rfl
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS003G005082P01LogY ^ 2) * q11EdgeS003G005082P01LogH3)) = N3.frac (2375426848987676548985565002788440365599746632242280742002294620328476579616) (11876319135950484779293385909040563953294953602307075057335605184618388421875) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11876319135950484779293385909040563953294953602307075057335605184618388421875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11876319135950484779293385909040563953294953602307075057335605184618388421875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (2375426848987676548985565002788440365599746632242280742002294620328476579616 : Int) * 11876319135950484779293385909040563953294953602307075057335605184618388421875 = (2375426848987676548985565002788440365599746632242280742002294620328476579616 : Int) * 11876319135950484779293385909040563953294953602307075057335605184618388421875 := rfl
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS003G005082P01LogY ^ 2) * q11EdgeS003G005082P01LogH3)) = q11EdgeS003G005082P01LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G005082P01LogY ^ 2) 2 3 q11EdgeS003G005082P01LogH3 q11EdgeS003G005082P01LogH2 q11EdgeS003G005082P01LogH3_exact hBridge32
theorem q11EdgeS003G005082P01LogH1_exact : hsum (q11EdgeS003G005082P01LogY ^ 2) 1 5 = q11EdgeS003G005082P01LogH1 := by
  have hBridge1 : q11EdgeS003G005082P01LogY = N3.frac (21768197993) (2220791453545) := rfl
  have hInt2 : (2220791453545 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2220791453545 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4931914680138513893067025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (21768197993 : Int) * (21768197993 : Int) * (4931914680138513893067025 : Int) = (473854443862449228049 : Int) * 2220791453545 * 2220791453545 := rfl
  have hBridge6 : (q11EdgeS003G005082P01LogY * q11EdgeS003G005082P01LogY) = N3.frac (473854443862449228049) (4931914680138513893067025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G005082P01LogY ^ 2) = (q11EdgeS003G005082P01LogY * q11EdgeS003G005082P01LogY) := pow_two q11EdgeS003G005082P01LogY
  have hBridge8 : (q11EdgeS003G005082P01LogY ^ 2) = N3.frac (473854443862449228049) (4931914680138513893067025) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G005082P01LogH1 = N3.frac (19525456504103178597284019401858408640886614865152782245538216436386224879051808532402483359539239809) (58572992692604146834940518183806555990478907639776943342814833909532924643137741262199080093351171875) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G005082P01LogH2 = N3.frac (2375426848987676548985565002788440365599746632242280742002294620328476579616) (11876319135950484779293385909040563953294953602307075057335605184618388421875) := rfl
  have hInt19 : (4931914680138513893067025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11876319135950484779293385909040563953294953602307075057335605184618388421875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (58572992692604146834940518183806555990478907639776943342814833909532924643137741262199080093351171875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (473854443862449228049 : Int) * (2375426848987676548985565002788440365599746632242280742002294620328476579616 : Int) * (58572992692604146834940518183806555990478907639776943342814833909532924643137741262199080093351171875 : Int) = (1125606568462985637180007256223310726978985227134464599938466541916664672561445002789995088849184 : Int) * 4931914680138513893067025 * 11876319135950484779293385909040563953294953602307075057335605184618388421875 := rfl
  have hBridge23 : ((q11EdgeS003G005082P01LogY ^ 2) * q11EdgeS003G005082P01LogH2) = N3.frac (1125606568462985637180007256223310726978985227134464599938466541916664672561445002789995088849184) (58572992692604146834940518183806555990478907639776943342814833909532924643137741262199080093351171875) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (58572992692604146834940518183806555990478907639776943342814833909532924643137741262199080093351171875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (58572992692604146834940518183806555990478907639776943342814833909532924643137741262199080093351171875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 58572992692604146834940518183806555990478907639776943342814833909532924643137741262199080093351171875 + (1125606568462985637180007256223310726978985227134464599938466541916664672561445002789995088849184 : Int) * 3) * (58572992692604146834940518183806555990478907639776943342814833909532924643137741262199080093351171875 : Int) = (19525456504103178597284019401858408640886614865152782245538216436386224879051808532402483359539239809 : Int) * 3 * 58572992692604146834940518183806555990478907639776943342814833909532924643137741262199080093351171875 := rfl
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS003G005082P01LogY ^ 2) * q11EdgeS003G005082P01LogH2)) = N3.frac (19525456504103178597284019401858408640886614865152782245538216436386224879051808532402483359539239809) (58572992692604146834940518183806555990478907639776943342814833909532924643137741262199080093351171875) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (58572992692604146834940518183806555990478907639776943342814833909532924643137741262199080093351171875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (58572992692604146834940518183806555990478907639776943342814833909532924643137741262199080093351171875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (19525456504103178597284019401858408640886614865152782245538216436386224879051808532402483359539239809 : Int) * 58572992692604146834940518183806555990478907639776943342814833909532924643137741262199080093351171875 = (19525456504103178597284019401858408640886614865152782245538216436386224879051808532402483359539239809 : Int) * 58572992692604146834940518183806555990478907639776943342814833909532924643137741262199080093351171875 := rfl
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS003G005082P01LogY ^ 2) * q11EdgeS003G005082P01LogH2)) = q11EdgeS003G005082P01LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G005082P01LogY ^ 2) 1 4 q11EdgeS003G005082P01LogH2 q11EdgeS003G005082P01LogH1 q11EdgeS003G005082P01LogH2_exact hBridge32
theorem q11EdgeS003G005082P01LogH0_exact : hsum (q11EdgeS003G005082P01LogY ^ 2) 0 6 = q11EdgeS003G005082P01LogH0 := by
  have hBridge1 : q11EdgeS003G005082P01LogY = N3.frac (21768197993) (2220791453545) := rfl
  have hInt2 : (2220791453545 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2220791453545 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4931914680138513893067025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (21768197993 : Int) * (21768197993 : Int) * (4931914680138513893067025 : Int) = (473854443862449228049 : Int) * 2220791453545 * 2220791453545 := rfl
  have hBridge6 : (q11EdgeS003G005082P01LogY * q11EdgeS003G005082P01LogY) = N3.frac (473854443862449228049) (4931914680138513893067025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G005082P01LogY ^ 2) = (q11EdgeS003G005082P01LogY * q11EdgeS003G005082P01LogY) := pow_two q11EdgeS003G005082P01LogY
  have hBridge8 : (q11EdgeS003G005082P01LogY ^ 2) = N3.frac (473854443862449228049) (4931914680138513893067025) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G005082P01LogH0 = N3.frac (288886254744633204704355699731704267898945619116574812388781794324859775108397792260326880523418649506956534882655818010124516) (288877002520300292450557686078795524308373088679413397644791546738796988841334766839864460746554650398363392575775221669921875) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G005082P01LogH1 = N3.frac (19525456504103178597284019401858408640886614865152782245538216436386224879051808532402483359539239809) (58572992692604146834940518183806555990478907639776943342814833909532924643137741262199080093351171875) := rfl
  have hInt19 : (4931914680138513893067025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (58572992692604146834940518183806555990478907639776943342814833909532924643137741262199080093351171875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (288877002520300292450557686078795524308373088679413397644791546738796988841334766839864460746554650398363392575775221669921875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (473854443862449228049 : Int) * (19525456504103178597284019401858408640886614865152782245538216436386224879051808532402483359539239809 : Int) * (288877002520300292450557686078795524308373088679413397644791546738796988841334766839864460746554650398363392575775221669921875 : Int) = (9252224332912253798013652908743590572530437161414743990247586062786267063025420462419776863999108593142306880596340202641 : Int) * 4931914680138513893067025 * 58572992692604146834940518183806555990478907639776943342814833909532924643137741262199080093351171875 := rfl
  have hBridge23 : ((q11EdgeS003G005082P01LogY ^ 2) * q11EdgeS003G005082P01LogH1) = N3.frac (9252224332912253798013652908743590572530437161414743990247586062786267063025420462419776863999108593142306880596340202641) (288877002520300292450557686078795524308373088679413397644791546738796988841334766839864460746554650398363392575775221669921875) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (288877002520300292450557686078795524308373088679413397644791546738796988841334766839864460746554650398363392575775221669921875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (288877002520300292450557686078795524308373088679413397644791546738796988841334766839864460746554650398363392575775221669921875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 288877002520300292450557686078795524308373088679413397644791546738796988841334766839864460746554650398363392575775221669921875 + (9252224332912253798013652908743590572530437161414743990247586062786267063025420462419776863999108593142306880596340202641 : Int) * 1) * (288877002520300292450557686078795524308373088679413397644791546738796988841334766839864460746554650398363392575775221669921875 : Int) = (288886254744633204704355699731704267898945619116574812388781794324859775108397792260326880523418649506956534882655818010124516 : Int) * 1 * 288877002520300292450557686078795524308373088679413397644791546738796988841334766839864460746554650398363392575775221669921875 := rfl
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS003G005082P01LogY ^ 2) * q11EdgeS003G005082P01LogH1)) = N3.frac (288886254744633204704355699731704267898945619116574812388781794324859775108397792260326880523418649506956534882655818010124516) (288877002520300292450557686078795524308373088679413397644791546738796988841334766839864460746554650398363392575775221669921875) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (288877002520300292450557686078795524308373088679413397644791546738796988841334766839864460746554650398363392575775221669921875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (288877002520300292450557686078795524308373088679413397644791546738796988841334766839864460746554650398363392575775221669921875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (288886254744633204704355699731704267898945619116574812388781794324859775108397792260326880523418649506956534882655818010124516 : Int) * 288877002520300292450557686078795524308373088679413397644791546738796988841334766839864460746554650398363392575775221669921875 = (288886254744633204704355699731704267898945619116574812388781794324859775108397792260326880523418649506956534882655818010124516 : Int) * 288877002520300292450557686078795524308373088679413397644791546738796988841334766839864460746554650398363392575775221669921875 := rfl
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS003G005082P01LogY ^ 2) * q11EdgeS003G005082P01LogH1)) = q11EdgeS003G005082P01LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G005082P01LogY ^ 2) 0 5 q11EdgeS003G005082P01LogH1 q11EdgeS003G005082P01LogH0 q11EdgeS003G005082P01LogH1_exact hBridge32
theorem q11EdgeS003G005082P01LogP0_exact : (q11EdgeS003G005082P01LogY ^ 2) ^ (0 : Nat) = q11EdgeS003G005082P01LogP0 := by
  have hBridge1 : q11EdgeS003G005082P01LogP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS003G005082P01LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS003G005082P01LogP1_exact : (q11EdgeS003G005082P01LogY ^ 2) ^ (1 : Nat) = q11EdgeS003G005082P01LogP1 := by
  have hBridge1 : q11EdgeS003G005082P01LogP1 = N3.frac (473854443862449228049) (4931914680138513893067025) := rfl
  have hBridge2 : q11EdgeS003G005082P01LogP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS003G005082P01LogY = N3.frac (21768197993) (2220791453545) := rfl
  have hInt4 : (2220791453545 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2220791453545 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4931914680138513893067025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (21768197993 : Int) * (21768197993 : Int) * (4931914680138513893067025 : Int) = (473854443862449228049 : Int) * 2220791453545 * 2220791453545 := rfl
  have hBridge8 : (q11EdgeS003G005082P01LogY * q11EdgeS003G005082P01LogY) = N3.frac (473854443862449228049) (4931914680138513893067025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G005082P01LogY ^ 2) = (q11EdgeS003G005082P01LogY * q11EdgeS003G005082P01LogY) := pow_two q11EdgeS003G005082P01LogY
  have hBridge10 : (q11EdgeS003G005082P01LogY ^ 2) = N3.frac (473854443862449228049) (4931914680138513893067025) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4931914680138513893067025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4931914680138513893067025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) * (473854443862449228049 : Int) * (4931914680138513893067025 : Int) = (473854443862449228049 : Int) * 1 * 4931914680138513893067025 := rfl
  have hBridge15 : (q11EdgeS003G005082P01LogP0 * (q11EdgeS003G005082P01LogY ^ 2)) = N3.frac (473854443862449228049) (4931914680138513893067025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (4931914680138513893067025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (4931914680138513893067025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (473854443862449228049 : Int) * 4931914680138513893067025 = (473854443862449228049 : Int) * 4931914680138513893067025 := rfl
  have hBridge19 : (q11EdgeS003G005082P01LogP0 * (q11EdgeS003G005082P01LogY ^ 2)) = q11EdgeS003G005082P01LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G005082P01LogY ^ 2) 0 q11EdgeS003G005082P01LogP0 q11EdgeS003G005082P01LogP1 q11EdgeS003G005082P01LogP0_exact hBridge19
theorem q11EdgeS003G005082P01LogP2_exact : (q11EdgeS003G005082P01LogY ^ 2) ^ (2 : Nat) = q11EdgeS003G005082P01LogP2 := by
  have hBridge1 : q11EdgeS003G005082P01LogP2 = N3.frac (224538033968191046889696414376316008346401) (24323782412165779805221607741426583236361142350625) := rfl
  have hBridge2 : q11EdgeS003G005082P01LogP1 = N3.frac (473854443862449228049) (4931914680138513893067025) := rfl
  have hBridge3 : q11EdgeS003G005082P01LogY = N3.frac (21768197993) (2220791453545) := rfl
  have hInt4 : (2220791453545 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2220791453545 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4931914680138513893067025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (21768197993 : Int) * (21768197993 : Int) * (4931914680138513893067025 : Int) = (473854443862449228049 : Int) * 2220791453545 * 2220791453545 := rfl
  have hBridge8 : (q11EdgeS003G005082P01LogY * q11EdgeS003G005082P01LogY) = N3.frac (473854443862449228049) (4931914680138513893067025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G005082P01LogY ^ 2) = (q11EdgeS003G005082P01LogY * q11EdgeS003G005082P01LogY) := pow_two q11EdgeS003G005082P01LogY
  have hBridge10 : (q11EdgeS003G005082P01LogY ^ 2) = N3.frac (473854443862449228049) (4931914680138513893067025) := hBridge9.trans hBridge8
  have hInt11 : (4931914680138513893067025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4931914680138513893067025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (24323782412165779805221607741426583236361142350625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (473854443862449228049 : Int) * (473854443862449228049 : Int) * (24323782412165779805221607741426583236361142350625 : Int) = (224538033968191046889696414376316008346401 : Int) * 4931914680138513893067025 * 4931914680138513893067025 := rfl
  have hBridge15 : (q11EdgeS003G005082P01LogP1 * (q11EdgeS003G005082P01LogY ^ 2)) = N3.frac (224538033968191046889696414376316008346401) (24323782412165779805221607741426583236361142350625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (24323782412165779805221607741426583236361142350625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (24323782412165779805221607741426583236361142350625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (224538033968191046889696414376316008346401 : Int) * 24323782412165779805221607741426583236361142350625 = (224538033968191046889696414376316008346401 : Int) * 24323782412165779805221607741426583236361142350625 := rfl
  have hBridge19 : (q11EdgeS003G005082P01LogP1 * (q11EdgeS003G005082P01LogY ^ 2)) = q11EdgeS003G005082P01LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G005082P01LogY ^ 2) 1 q11EdgeS003G005082P01LogP1 q11EdgeS003G005082P01LogP2 q11EdgeS003G005082P01LogP1_exact hBridge19
theorem q11EdgeS003G005082P01LogP3_exact : (q11EdgeS003G005082P01LogY ^ 2) ^ (3 : Nat) = q11EdgeS003G005082P01LogP3 := by
  have hBridge1 : q11EdgeS003G005082P01LogP3 = N3.frac (106398345211964902305010485484358249557784164096477583437401649) (119962819555055401811044302111520848013080339417243182397329345299175640625) := rfl
  have hBridge2 : q11EdgeS003G005082P01LogP2 = N3.frac (224538033968191046889696414376316008346401) (24323782412165779805221607741426583236361142350625) := rfl
  have hBridge3 : q11EdgeS003G005082P01LogY = N3.frac (21768197993) (2220791453545) := rfl
  have hInt4 : (2220791453545 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2220791453545 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4931914680138513893067025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (21768197993 : Int) * (21768197993 : Int) * (4931914680138513893067025 : Int) = (473854443862449228049 : Int) * 2220791453545 * 2220791453545 := rfl
  have hBridge8 : (q11EdgeS003G005082P01LogY * q11EdgeS003G005082P01LogY) = N3.frac (473854443862449228049) (4931914680138513893067025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G005082P01LogY ^ 2) = (q11EdgeS003G005082P01LogY * q11EdgeS003G005082P01LogY) := pow_two q11EdgeS003G005082P01LogY
  have hBridge10 : (q11EdgeS003G005082P01LogY ^ 2) = N3.frac (473854443862449228049) (4931914680138513893067025) := hBridge9.trans hBridge8
  have hInt11 : (24323782412165779805221607741426583236361142350625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4931914680138513893067025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (119962819555055401811044302111520848013080339417243182397329345299175640625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (224538033968191046889696414376316008346401 : Int) * (473854443862449228049 : Int) * (119962819555055401811044302111520848013080339417243182397329345299175640625 : Int) = (106398345211964902305010485484358249557784164096477583437401649 : Int) * 24323782412165779805221607741426583236361142350625 * 4931914680138513893067025 := rfl
  have hBridge15 : (q11EdgeS003G005082P01LogP2 * (q11EdgeS003G005082P01LogY ^ 2)) = N3.frac (106398345211964902305010485484358249557784164096477583437401649) (119962819555055401811044302111520848013080339417243182397329345299175640625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (119962819555055401811044302111520848013080339417243182397329345299175640625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (119962819555055401811044302111520848013080339417243182397329345299175640625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (106398345211964902305010485484358249557784164096477583437401649 : Int) * 119962819555055401811044302111520848013080339417243182397329345299175640625 = (106398345211964902305010485484358249557784164096477583437401649 : Int) * 119962819555055401811044302111520848013080339417243182397329345299175640625 := rfl
  have hBridge19 : (q11EdgeS003G005082P01LogP2 * (q11EdgeS003G005082P01LogY ^ 2)) = q11EdgeS003G005082P01LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G005082P01LogY ^ 2) 2 q11EdgeS003G005082P01LogP2 q11EdgeS003G005082P01LogP3 q11EdgeS003G005082P01LogP2_exact hBridge19
theorem q11EdgeS003G005082P01LogP4_exact : (q11EdgeS003G005082P01LogY ^ 2) ^ (4 : Nat) = q11EdgeS003G005082P01LogP4 := by
  have hBridge1 : q11EdgeS003G005082P01LogP4 = N3.frac (50417328698300516411040304979788157507494303587432831505679817149796547094409652801) (591646390834385321565055739230369252429079875149262053967826605146797218617552942042414950437890625) := rfl
  have hBridge2 : q11EdgeS003G005082P01LogP3 = N3.frac (106398345211964902305010485484358249557784164096477583437401649) (119962819555055401811044302111520848013080339417243182397329345299175640625) := rfl
  have hBridge3 : q11EdgeS003G005082P01LogY = N3.frac (21768197993) (2220791453545) := rfl
  have hInt4 : (2220791453545 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2220791453545 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4931914680138513893067025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (21768197993 : Int) * (21768197993 : Int) * (4931914680138513893067025 : Int) = (473854443862449228049 : Int) * 2220791453545 * 2220791453545 := rfl
  have hBridge8 : (q11EdgeS003G005082P01LogY * q11EdgeS003G005082P01LogY) = N3.frac (473854443862449228049) (4931914680138513893067025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G005082P01LogY ^ 2) = (q11EdgeS003G005082P01LogY * q11EdgeS003G005082P01LogY) := pow_two q11EdgeS003G005082P01LogY
  have hBridge10 : (q11EdgeS003G005082P01LogY ^ 2) = N3.frac (473854443862449228049) (4931914680138513893067025) := hBridge9.trans hBridge8
  have hInt11 : (119962819555055401811044302111520848013080339417243182397329345299175640625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4931914680138513893067025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (591646390834385321565055739230369252429079875149262053967826605146797218617552942042414950437890625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (106398345211964902305010485484358249557784164096477583437401649 : Int) * (473854443862449228049 : Int) * (591646390834385321565055739230369252429079875149262053967826605146797218617552942042414950437890625 : Int) = (50417328698300516411040304979788157507494303587432831505679817149796547094409652801 : Int) * 119962819555055401811044302111520848013080339417243182397329345299175640625 * 4931914680138513893067025 := rfl
  have hBridge15 : (q11EdgeS003G005082P01LogP3 * (q11EdgeS003G005082P01LogY ^ 2)) = N3.frac (50417328698300516411040304979788157507494303587432831505679817149796547094409652801) (591646390834385321565055739230369252429079875149262053967826605146797218617552942042414950437890625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (591646390834385321565055739230369252429079875149262053967826605146797218617552942042414950437890625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (591646390834385321565055739230369252429079875149262053967826605146797218617552942042414950437890625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (50417328698300516411040304979788157507494303587432831505679817149796547094409652801 : Int) * 591646390834385321565055739230369252429079875149262053967826605146797218617552942042414950437890625 = (50417328698300516411040304979788157507494303587432831505679817149796547094409652801 : Int) * 591646390834385321565055739230369252429079875149262053967826605146797218617552942042414950437890625 := rfl
  have hBridge19 : (q11EdgeS003G005082P01LogP3 * (q11EdgeS003G005082P01LogY ^ 2)) = q11EdgeS003G005082P01LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G005082P01LogY ^ 2) 3 q11EdgeS003G005082P01LogP3 q11EdgeS003G005082P01LogP4 q11EdgeS003G005082P01LogP3_exact hBridge19
theorem q11EdgeS003G005082P01LogP5_exact : (q11EdgeS003G005082P01LogY ^ 2) ^ (5 : Nat) = q11EdgeS003G005082P01LogP5 := by
  have hBridge1 : q11EdgeS003G005082P01LogP5 = N3.frac (23890475251363492466707837163667410644553808541986372234283058001570535046546257880820523824596560615249) (2917949520407073661116744303826217417256293825044579774189813603422191806478128957978428896429844953518822147230052744140625) := rfl
  have hBridge2 : q11EdgeS003G005082P01LogP4 = N3.frac (50417328698300516411040304979788157507494303587432831505679817149796547094409652801) (591646390834385321565055739230369252429079875149262053967826605146797218617552942042414950437890625) := rfl
  have hBridge3 : q11EdgeS003G005082P01LogY = N3.frac (21768197993) (2220791453545) := rfl
  have hInt4 : (2220791453545 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2220791453545 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4931914680138513893067025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (21768197993 : Int) * (21768197993 : Int) * (4931914680138513893067025 : Int) = (473854443862449228049 : Int) * 2220791453545 * 2220791453545 := rfl
  have hBridge8 : (q11EdgeS003G005082P01LogY * q11EdgeS003G005082P01LogY) = N3.frac (473854443862449228049) (4931914680138513893067025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G005082P01LogY ^ 2) = (q11EdgeS003G005082P01LogY * q11EdgeS003G005082P01LogY) := pow_two q11EdgeS003G005082P01LogY
  have hBridge10 : (q11EdgeS003G005082P01LogY ^ 2) = N3.frac (473854443862449228049) (4931914680138513893067025) := hBridge9.trans hBridge8
  have hInt11 : (591646390834385321565055739230369252429079875149262053967826605146797218617552942042414950437890625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4931914680138513893067025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2917949520407073661116744303826217417256293825044579774189813603422191806478128957978428896429844953518822147230052744140625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (50417328698300516411040304979788157507494303587432831505679817149796547094409652801 : Int) * (473854443862449228049 : Int) * (2917949520407073661116744303826217417256293825044579774189813603422191806478128957978428896429844953518822147230052744140625 : Int) = (23890475251363492466707837163667410644553808541986372234283058001570535046546257880820523824596560615249 : Int) * 591646390834385321565055739230369252429079875149262053967826605146797218617552942042414950437890625 * 4931914680138513893067025 := rfl
  have hBridge15 : (q11EdgeS003G005082P01LogP4 * (q11EdgeS003G005082P01LogY ^ 2)) = N3.frac (23890475251363492466707837163667410644553808541986372234283058001570535046546257880820523824596560615249) (2917949520407073661116744303826217417256293825044579774189813603422191806478128957978428896429844953518822147230052744140625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (2917949520407073661116744303826217417256293825044579774189813603422191806478128957978428896429844953518822147230052744140625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (2917949520407073661116744303826217417256293825044579774189813603422191806478128957978428896429844953518822147230052744140625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (23890475251363492466707837163667410644553808541986372234283058001570535046546257880820523824596560615249 : Int) * 2917949520407073661116744303826217417256293825044579774189813603422191806478128957978428896429844953518822147230052744140625 = (23890475251363492466707837163667410644553808541986372234283058001570535046546257880820523824596560615249 : Int) * 2917949520407073661116744303826217417256293825044579774189813603422191806478128957978428896429844953518822147230052744140625 := rfl
  have hBridge19 : (q11EdgeS003G005082P01LogP4 * (q11EdgeS003G005082P01LogY ^ 2)) = q11EdgeS003G005082P01LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G005082P01LogY ^ 2) 4 q11EdgeS003G005082P01LogP4 q11EdgeS003G005082P01LogP5 q11EdgeS003G005082P01LogP4_exact hBridge19
theorem q11EdgeS003G005082P01LogP6_exact : (q11EdgeS003G005082P01LogY ^ 2) ^ (6 : Nat) = q11EdgeS003G005082P01LogP6 := by
  have hBridge1 : q11EdgeS003G005082P01LogP6 = N3.frac (11320607863844454651608721535537121702450667910365712231745952892206289756106756682368290092755776345293668982788936547919201) (14391078075598782712947658709991228942182894795023241501608215553877310970664641473264277264793374106260092426914524928398485248479345193379150390625) := rfl
  have hBridge2 : q11EdgeS003G005082P01LogP5 = N3.frac (23890475251363492466707837163667410644553808541986372234283058001570535046546257880820523824596560615249) (2917949520407073661116744303826217417256293825044579774189813603422191806478128957978428896429844953518822147230052744140625) := rfl
  have hBridge3 : q11EdgeS003G005082P01LogY = N3.frac (21768197993) (2220791453545) := rfl
  have hInt4 : (2220791453545 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2220791453545 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4931914680138513893067025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (21768197993 : Int) * (21768197993 : Int) * (4931914680138513893067025 : Int) = (473854443862449228049 : Int) * 2220791453545 * 2220791453545 := rfl
  have hBridge8 : (q11EdgeS003G005082P01LogY * q11EdgeS003G005082P01LogY) = N3.frac (473854443862449228049) (4931914680138513893067025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G005082P01LogY ^ 2) = (q11EdgeS003G005082P01LogY * q11EdgeS003G005082P01LogY) := pow_two q11EdgeS003G005082P01LogY
  have hBridge10 : (q11EdgeS003G005082P01LogY ^ 2) = N3.frac (473854443862449228049) (4931914680138513893067025) := hBridge9.trans hBridge8
  have hInt11 : (2917949520407073661116744303826217417256293825044579774189813603422191806478128957978428896429844953518822147230052744140625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4931914680138513893067025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (14391078075598782712947658709991228942182894795023241501608215553877310970664641473264277264793374106260092426914524928398485248479345193379150390625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (23890475251363492466707837163667410644553808541986372234283058001570535046546257880820523824596560615249 : Int) * (473854443862449228049 : Int) * (14391078075598782712947658709991228942182894795023241501608215553877310970664641473264277264793374106260092426914524928398485248479345193379150390625 : Int) = (11320607863844454651608721535537121702450667910365712231745952892206289756106756682368290092755776345293668982788936547919201 : Int) * 2917949520407073661116744303826217417256293825044579774189813603422191806478128957978428896429844953518822147230052744140625 * 4931914680138513893067025 := rfl
  have hBridge15 : (q11EdgeS003G005082P01LogP5 * (q11EdgeS003G005082P01LogY ^ 2)) = N3.frac (11320607863844454651608721535537121702450667910365712231745952892206289756106756682368290092755776345293668982788936547919201) (14391078075598782712947658709991228942182894795023241501608215553877310970664641473264277264793374106260092426914524928398485248479345193379150390625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (14391078075598782712947658709991228942182894795023241501608215553877310970664641473264277264793374106260092426914524928398485248479345193379150390625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (14391078075598782712947658709991228942182894795023241501608215553877310970664641473264277264793374106260092426914524928398485248479345193379150390625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (11320607863844454651608721535537121702450667910365712231745952892206289756106756682368290092755776345293668982788936547919201 : Int) * 14391078075598782712947658709991228942182894795023241501608215553877310970664641473264277264793374106260092426914524928398485248479345193379150390625 = (11320607863844454651608721535537121702450667910365712231745952892206289756106756682368290092755776345293668982788936547919201 : Int) * 14391078075598782712947658709991228942182894795023241501608215553877310970664641473264277264793374106260092426914524928398485248479345193379150390625 := rfl
  have hBridge19 : (q11EdgeS003G005082P01LogP5 * (q11EdgeS003G005082P01LogY ^ 2)) = q11EdgeS003G005082P01LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G005082P01LogY ^ 2) 5 q11EdgeS003G005082P01LogP5 q11EdgeS003G005082P01LogP6 q11EdgeS003G005082P01LogP5_exact hBridge19
def q11EdgeS003G005082P01LogPositive : QI := ⟨((1545802286049 : Rat) / 1099511627776), ((1545802286051 : Rat) / 1099511627776)⟩
theorem q11EdgeS003G005082P01LogPositive_exact : logPos q11EdgeS003G005082P01LogArgument q11EdgeS003G005082P01LogK = q11EdgeS003G005082P01LogPositive := by
  refine q11LogPos082_exact q11EdgeS003G005082P01LogArgument q11EdgeS003G005082P01LogK q11EdgeS003G005082P01LogDown q11EdgeS003G005082P01LogUp q11EdgeS003G005082P01LogY q11EdgeS003G005082P01LogH0 q11EdgeS003G005082P01LogP6 q11EdgeS003G005082P01LogPositive
    q11EdgeS003G005082P01LogDown_exact q11EdgeS003G005082P01LogUp_exact q11EdgeS003G005082P01LogY_exact q11EdgeS003G005082P01LogH0_exact q11EdgeS003G005082P01LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G005082P01LogDown = N3.frac (1121279825769) (1099511627776) := rfl
  have hBridge5 : q11EdgeS003G005082P01LogUp = N3.frac (560639912885) (549755813888) := rfl
  have hBridge6 : q11EdgeS003G005082P01LogY = N3.frac (21768197993) (2220791453545) := rfl
  have hBridge7 : q11EdgeS003G005082P01LogH0 = N3.frac (288886254744633204704355699731704267898945619116574812388781794324859775108397792260326880523418649506956534882655818010124516) (288877002520300292450557686078795524308373088679413397644791546738796988841334766839864460746554650398363392575775221669921875) := rfl
  have hBridge8 : q11EdgeS003G005082P01LogP6 = N3.frac (11320607863844454651608721535537121702450667910365712231745952892206289756106756682368290092755776345293668982788936547919201) (14391078075598782712947658709991228942182894795023241501608215553877310970664641473264277264793374106260092426914524928398485248479345193379150390625) := rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt11 : (0 : Int) * 1099511627776 < (1121279825769 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1121279825768 rfl
  have hBridge12 : (0 : Rat) < q11EdgeS003G005082P01LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt14 : 0 < (2220791453545 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2220791453544 rfl
  have hInt15 : (0 : Int) * 2220791453545 ≤ (21768197993 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 21768197993 rfl
  have hBridge16 : (0 : Rat) ≤ q11EdgeS003G005082P01LogY := by simpa only [hBridge1, hBridge6] using N3.le hInt13 hInt14 hInt15
  have hInt17 : (2220791453545 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (288877002520300292450557686078795524308373088679413397644791546738796988841334766839864460746554650398363392575775221669921875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (641535578322780314841162593712800123831632252422515663873523698680581769293616982228246262032128697908960751887473316087540382987841796875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (21768197993 : Int) * (288886254744633204704355699731704267898945619116574812388781794324859775108397792260326880523418649506956534882655818010124516 : Int) * (641535578322780314841162593712800123831632252422515663873523698680581769293616982228246262032128697908960751887473316087540382987841796875 : Int) = (6288533190737411254166513901257795482947362352869566264075831390937351346521056178926878534133832635696101682170862868117765742871296388 : Int) * 2220791453545 * 288877002520300292450557686078795524308373088679413397644791546738796988841334766839864460746554650398363392575775221669921875 := rfl
  have hBridge21 : (q11EdgeS003G005082P01LogY * q11EdgeS003G005082P01LogH0) = N3.frac (6288533190737411254166513901257795482947362352869566264075831390937351346521056178926878534133832635696101682170862868117765742871296388) (641535578322780314841162593712800123831632252422515663873523698680581769293616982228246262032128697908960751887473316087540382987841796875) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (641535578322780314841162593712800123831632252422515663873523698680581769293616982228246262032128697908960751887473316087540382987841796875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (641535578322780314841162593712800123831632252422515663873523698680581769293616982228246262032128697908960751887473316087540382987841796875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (2 : Int) * (6288533190737411254166513901257795482947362352869566264075831390937351346521056178926878534133832635696101682170862868117765742871296388 : Int) * (641535578322780314841162593712800123831632252422515663873523698680581769293616982228246262032128697908960751887473316087540382987841796875 : Int) = (12577066381474822508333027802515590965894724705739132528151662781874702693042112357853757068267665271392203364341725736235531485742592776 : Int) * 1 * 641535578322780314841162593712800123831632252422515663873523698680581769293616982228246262032128697908960751887473316087540382987841796875 := rfl
  have hBridge26 : ((2 : Rat) * (q11EdgeS003G005082P01LogY * q11EdgeS003G005082P01LogH0)) = N3.frac (12577066381474822508333027802515590965894724705739132528151662781874702693042112357853757068267665271392203364341725736235531485742592776) (641535578322780314841162593712800123831632252422515663873523698680581769293616982228246262032128697908960751887473316087540382987841796875) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge21).trans (N3.mul hInt22 hInt23 hInt24 hInt25)
  have hInt27 : (2220791453545 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (14391078075598782712947658709991228942182894795023241501608215553877310970664641473264277264793374106260092426914524928398485248479345193379150390625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (31959583197588602057319649478066000936711223697075479326414077475008870691138303992146864562804374135526315944593554495211209103946685512914292506293248291015625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (21768197993 : Int) * (11320607863844454651608721535537121702450667910365712231745952892206289756106756682368290092755776345293668982788936547919201 : Int) * (31959583197588602057319649478066000936711223697075479326414077475008870691138303992146864562804374135526315944593554495211209103946685512914292506293248291015625 : Int) = (246429233381278875011328486351175050820283372387932400899107802633997502010859560306868750883968074478778520146752480105019099534363593 : Int) * 2220791453545 * 14391078075598782712947658709991228942182894795023241501608215553877310970664641473264277264793374106260092426914524928398485248479345193379150390625 := rfl
  have hBridge31 : (q11EdgeS003G005082P01LogY * q11EdgeS003G005082P01LogP6) = N3.frac (246429233381278875011328486351175050820283372387932400899107802633997502010859560306868750883968074478778520146752480105019099534363593) (31959583197588602057319649478066000936711223697075479326414077475008870691138303992146864562804374135526315944593554495211209103946685512914292506293248291015625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge8).trans (N3.mul hInt27 hInt28 hInt29 hInt30)
  have hInt32 : (2220791453545 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (2220791453545 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (4931914680138513893067025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (21768197993 : Int) * (21768197993 : Int) * (4931914680138513893067025 : Int) = (473854443862449228049 : Int) * 2220791453545 * 2220791453545 := rfl
  have hBridge36 : (q11EdgeS003G005082P01LogY * q11EdgeS003G005082P01LogY) = N3.frac (473854443862449228049) (4931914680138513893067025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt32 hInt33 hInt34 hInt35)
  have hBridge37 : (q11EdgeS003G005082P01LogY ^ 2) = (q11EdgeS003G005082P01LogY * q11EdgeS003G005082P01LogY) := pow_two q11EdgeS003G005082P01LogY
  have hBridge38 : (q11EdgeS003G005082P01LogY ^ 2) = N3.frac (473854443862449228049) (4931914680138513893067025) := hBridge37.trans hBridge36
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (4931914680138513893067025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (4931914680138513893067025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((1 : Int) * 4931914680138513893067025 - (473854443862449228049 : Int) * 1) * (4931914680138513893067025 : Int) = (4931440825694651443838976 : Int) * 1 * 4931914680138513893067025 := rfl
  have hBridge43 : ((1 : Rat) - (q11EdgeS003G005082P01LogY ^ 2)) = N3.frac (4931440825694651443838976) (4931914680138513893067025) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge38).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (31959583197588602057319649478066000936711223697075479326414077475008870691138303992146864562804374135526315944593554495211209103946685512914292506293248291015625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (4931914680138513893067025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (31956512546228156443131862868015471764371366442384960847578592489764629093357484230476939218261870152366067004842622145839318049718468383352218766540800000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (4931440825694651443838976 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt48 : (246429233381278875011328486351175050820283372387932400899107802633997502010859560306868750883968074478778520146752480105019099534363593 : Int) * 4931914680138513893067025 * (31956512546228156443131862868015471764371366442384960847578592489764629093357484230476939218261870152366067004842622145839318049718468383352218766540800000000000 : Int) = (246429233381278875011328486351175050820283372387932400899107802633997502010859560306868750883968074478778520146752480105019099534363593 : Int) * 31959583197588602057319649478066000936711223697075479326414077475008870691138303992146864562804374135526315944593554495211209103946685512914292506293248291015625 * (4931440825694651443838976 : Int) := rfl
  have hBridge49 : ((q11EdgeS003G005082P01LogY * q11EdgeS003G005082P01LogP6) / ((1 : Rat) - (q11EdgeS003G005082P01LogY ^ 2))) = N3.frac (246429233381278875011328486351175050820283372387932400899107802633997502010859560306868750883968074478778520146752480105019099534363593) (31956512546228156443131862868015471764371366442384960847578592489764629093357484230476939218261870152366067004842622145839318049718468383352218766540800000000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge31 hBridge43).trans (N3.div hInt44 hInt47 hInt45 hInt46 hInt48)
  have hInt50 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (31956512546228156443131862868015471764371366442384960847578592489764629093357484230476939218261870152366067004842622145839318049718468383352218766540800000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt52 : (15978256273114078221565931434007735882185683221192480423789296244882314546678742115238469609130935076183033502421311072919659024859234191676109383270400000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt53 : (2 : Int) * (246429233381278875011328486351175050820283372387932400899107802633997502010859560306868750883968074478778520146752480105019099534363593 : Int) * (15978256273114078221565931434007735882185683221192480423789296244882314546678742115238469609130935076183033502421311072919659024859234191676109383270400000000000 : Int) = (246429233381278875011328486351175050820283372387932400899107802633997502010859560306868750883968074478778520146752480105019099534363593 : Int) * 1 * 31956512546228156443131862868015471764371366442384960847578592489764629093357484230476939218261870152366067004842622145839318049718468383352218766540800000000000 := rfl
  have hBridge54 : ((2 : Rat) * ((q11EdgeS003G005082P01LogY * q11EdgeS003G005082P01LogP6) / ((1 : Rat) - (q11EdgeS003G005082P01LogY ^ 2)))) = N3.frac (246429233381278875011328486351175050820283372387932400899107802633997502010859560306868750883968074478778520146752480105019099534363593) (15978256273114078221565931434007735882185683221192480423789296244882314546678742115238469609130935076183033502421311072919659024859234191676109383270400000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge49).trans (N3.mul hInt50 hInt51 hInt52 hInt53)
  have hInt55 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge56 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt55
  have hBridge57 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge56, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge58 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge56, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge60 : (q11EdgeS003G005082P01LogK : Rat) = (2 : Rat) := by simp only [q11EdgeS003G005082P01LogK, Int.cast_ofNat]
  have hBridge61 : (q11EdgeS003G005082P01LogK : Rat) = N3.frac (2) (1) := hBridge60.trans hBridge59
  have hInt62 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt63 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt64 : (0 : Int) * 1 ≤ (2 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hBridge65 : (0 : Rat) ≤ (q11EdgeS003G005082P01LogK : Rat) := by simpa only [hBridge1, hBridge61] using N3.le hInt62 hInt63 hInt64
  have hInt66 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt67 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt68 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : ((560639912885 : Int) * 1099511627776 - (1121279825769 : Int) * 549755813888) * (1099511627776 : Int) = (1 : Int) * 549755813888 * 1099511627776 := rfl
  have hBridge70 : (q11EdgeS003G005082P01LogUp - q11EdgeS003G005082P01LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt66 hInt67 hInt68 hInt69)
  have hInt71 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt72 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt73 : (1121279825769 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (1121279825769 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (1 : Int) * 1099511627776 * (1121279825769 : Int) = (1 : Int) * 1099511627776 * (1121279825769 : Int) := rfl
  have hBridge76 : ((q11EdgeS003G005082P01LogUp - q11EdgeS003G005082P01LogDown) / q11EdgeS003G005082P01LogDown) = N3.frac (1) (1121279825769) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge70 hBridge4).trans (N3.div hInt71 hInt74 hInt72 hInt73 hInt75)
  have hInt77 : (641535578322780314841162593712800123831632252422515663873523698680581769293616982228246262032128697908960751887473316087540382987841796875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt78 : (15978256273114078221565931434007735882185683221192480423789296244882314546678742115238469609130935076183033502421311072919659024859234191676109383270400000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt79 : (527282457012764581311675737322255284112127546299351853985046776081116380040398489802869497101320857514040105579903265406348747820354728325311609647923200000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt80 : ((12577066381474822508333027802515590965894724705739132528151662781874702693042112357853757068267665271392203364341725736235531485742592776 : Int) * 15978256273114078221565931434007735882185683221192480423789296244882314546678742115238469609130935076183033502421311072919659024859234191676109383270400000000000 - (246429233381278875011328486351175050820283372387932400899107802633997502010859560306868750883968074478778520146752480105019099534363593 : Int) * 641535578322780314841162593712800123831632252422515663873523698680581769293616982228246262032128697908960751887473316087540382987841796875) * (527282457012764581311675737322255284112127546299351853985046776081116380040398489802869497101320857514040105579903265406348747820354728325311609647923200000000000 : Int) = (10337176436846106791395412996040641911887493408512937860980740094172205201801194034569317571721837064095262063120828990944552453967525237608731111401740913474327 : Int) * 641535578322780314841162593712800123831632252422515663873523698680581769293616982228246262032128697908960751887473316087540382987841796875 * 15978256273114078221565931434007735882185683221192480423789296244882314546678742115238469609130935076183033502421311072919659024859234191676109383270400000000000 := rfl
  have hBridge81 : (((2 : Rat) * (q11EdgeS003G005082P01LogY * q11EdgeS003G005082P01LogH0)) - ((2 : Rat) * ((q11EdgeS003G005082P01LogY * q11EdgeS003G005082P01LogP6) / ((1 : Rat) - (q11EdgeS003G005082P01LogY ^ 2))))) = N3.frac (10337176436846106791395412996040641911887493408512937860980740094172205201801194034569317571721837064095262063120828990944552453967525237608731111401740913474327) (527282457012764581311675737322255284112127546299351853985046776081116380040398489802869497101320857514040105579903265406348747820354728325311609647923200000000000) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge26 hBridge54).trans (N3.sub hInt77 hInt78 hInt79 hInt80)
  have hInt82 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt83 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt84 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt85 : (2 : Int) * (693147180559945309417 : Int) * (500000000000000000000 : Int) = (693147180559945309417 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge86 : ((q11EdgeS003G005082P01LogK : Rat) * L2.lo) = N3.frac (693147180559945309417) (500000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge61 hBridge57).trans (N3.mul hInt82 hInt83 hInt84 hInt85)
  have hInt87 : (527282457012764581311675737322255284112127546299351853985046776081116380040398489802869497101320857514040105579903265406348747820354728325311609647923200000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (5149242744265279114371833372287649258907495569329607949072722422667152148832016501981147432630086499160547906053742826233874490433151643801871187968000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt90 : ((10337176436846106791395412996040641911887493408512937860980740094172205201801194034569317571721837064095262063120828990944552453967525237608731111401740913474327 : Int) * 500000000000000000000 + (693147180559945309417 : Int) * 527282457012764581311675737322255284112127546299351853985046776081116380040398489802869497101320857514040105579903265406348747820354728325311609647923200000000000) * (5149242744265279114371833372287649258907495569329607949072722422667152148832016501981147432630086499160547906053742826233874490433151643801871187968000000000000000000000 : Int) = (7239315169053542685115916208955215797422765807117190339506970160976816293001369578377154334810682130506965484009132498542202090626570527180454357172562751768785979598687 : Int) * 527282457012764581311675737322255284112127546299351853985046776081116380040398489802869497101320857514040105579903265406348747820354728325311609647923200000000000 * 500000000000000000000 := rfl
  have hBridge91 : ((((2 : Rat) * (q11EdgeS003G005082P01LogY * q11EdgeS003G005082P01LogH0)) - ((2 : Rat) * ((q11EdgeS003G005082P01LogY * q11EdgeS003G005082P01LogP6) / ((1 : Rat) - (q11EdgeS003G005082P01LogY ^ 2))))) + ((q11EdgeS003G005082P01LogK : Rat) * L2.lo)) = N3.frac (7239315169053542685115916208955215797422765807117190339506970160976816293001369578377154334810682130506965484009132498542202090626570527180454357172562751768785979598687) (5149242744265279114371833372287649258907495569329607949072722422667152148832016501981147432630086499160547906053742826233874490433151643801871187968000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge81 hBridge86).trans (N3.add hInt87 hInt88 hInt89 hInt90)
  have hInt92 : (641535578322780314841162593712800123831632252422515663873523698680581769293616982228246262032128697908960751887473316087540382987841796875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (15978256273114078221565931434007735882185683221192480423789296244882314546678742115238469609130935076183033502421311072919659024859234191676109383270400000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (105456491402552916262335147464451056822425509259870370797009355216223276008079697960573899420264171502808021115980653081269749564070945665062321929584640000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt95 : ((12577066381474822508333027802515590965894724705739132528151662781874702693042112357853757068267665271392203364341725736235531485742592776 : Int) * 15978256273114078221565931434007735882185683221192480423789296244882314546678742115238469609130935076183033502421311072919659024859234191676109383270400000000000 + (246429233381278875011328486351175050820283372387932400899107802633997502010859560306868750883968074478778520146752480105019099534363593 : Int) * 641535578322780314841162593712800123831632252422515663873523698680581769293616982228246262032128697908960751887473316087540382987841796875) * (105456491402552916262335147464451056822425509259870370797009355216223276008079697960573899420264171502808021115980653081269749564070945665062321929584640000000000 : Int) = (2067435287369221358279085852074009015258648831238607407706818846574956561067930675136858283111393956165248463291677466567493610669970984654483608532462036294293 : Int) * 641535578322780314841162593712800123831632252422515663873523698680581769293616982228246262032128697908960751887473316087540382987841796875 * 15978256273114078221565931434007735882185683221192480423789296244882314546678742115238469609130935076183033502421311072919659024859234191676109383270400000000000 := rfl
  have hBridge96 : (((2 : Rat) * (q11EdgeS003G005082P01LogY * q11EdgeS003G005082P01LogH0)) + ((2 : Rat) * ((q11EdgeS003G005082P01LogY * q11EdgeS003G005082P01LogP6) / ((1 : Rat) - (q11EdgeS003G005082P01LogY ^ 2))))) = N3.frac (2067435287369221358279085852074009015258648831238607407706818846574956561067930675136858283111393956165248463291677466567493610669970984654483608532462036294293) (105456491402552916262335147464451056822425509259870370797009355216223276008079697960573899420264171502808021115980653081269749564070945665062321929584640000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge26 hBridge54).trans (N3.add hInt92 hInt93 hInt94 hInt95)
  have hInt97 : (105456491402552916262335147464451056822425509259870370797009355216223276008079697960573899420264171502808021115980653081269749564070945665062321929584640000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (1121279825769 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (105456491402552916262335147464451056822425509259870370797009355216223276008079697960573899420264171502808021115980653081269749564070945665062321929584640000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt100 : ((2067435287369221358279085852074009015258648831238607407706818846574956561067930675136858283111393956165248463291677466567493610669970984654483608532462036294293 : Int) * 1121279825769 + (1 : Int) * 105456491402552916262335147464451056822425509259870370797009355216223276008079697960573899420264171502808021115980653081269749564070945665062321929584640000000000) * (105456491402552916262335147464451056822425509259870370797009355216223276008079697960573899420264171502808021115980653081269749564070945665062321929584640000000000 : Int) = (2067435287463271468678805548595749875832174565585414387442832382161414603644623822422017603353588077649612896658104773736065964023994463882629794199022036294293 : Int) * 105456491402552916262335147464451056822425509259870370797009355216223276008079697960573899420264171502808021115980653081269749564070945665062321929584640000000000 * 1121279825769 := rfl
  have hBridge101 : ((((2 : Rat) * (q11EdgeS003G005082P01LogY * q11EdgeS003G005082P01LogH0)) + ((2 : Rat) * ((q11EdgeS003G005082P01LogY * q11EdgeS003G005082P01LogP6) / ((1 : Rat) - (q11EdgeS003G005082P01LogY ^ 2))))) + ((q11EdgeS003G005082P01LogUp - q11EdgeS003G005082P01LogDown) / q11EdgeS003G005082P01LogDown)) = N3.frac (2067435287463271468678805548595749875832174565585414387442832382161414603644623822422017603353588077649612896658104773736065964023994463882629794199022036294293) (105456491402552916262335147464451056822425509259870370797009355216223276008079697960573899420264171502808021115980653081269749564070945665062321929584640000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge96 hBridge76).trans (N3.add hInt97 hInt98 hInt99 hInt100)
  have hInt102 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (250000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt105 : (2 : Int) * (693147180559945309418 : Int) * (250000000000000000000 : Int) = (346573590279972654709 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge106 : ((q11EdgeS003G005082P01LogK : Rat) * L2.hi) = N3.frac (346573590279972654709) (250000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge61 hBridge58).trans (N3.mul hInt102 hInt103 hInt104 hInt105)
  have hInt107 : (105456491402552916262335147464451056822425509259870370797009355216223276008079697960573899420264171502808021115980653081269749564070945665062321929584640000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (250000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (5149242744265279114371833372287649258907495569329607949072722422667152148832016501981147432630086499160547906053742826233874490433151643801871187968000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt110 : ((2067435287463271468678805548595749875832174565585414387442832382161414603644623822422017603353588077649612896658104773736065964023994463882629794199022036294293 : Int) * 250000000000000000000 + (346573590279972654709 : Int) * 105456491402552916262335147464451056822425509259870370797009355216223276008079697960573899420264171502808021115980653081269749564070945665062321929584640000000000) * (5149242744265279114371833372287649258907495569329607949072722422667152148832016501981147432630086499160547906053742826233874490433151643801871187968000000000000000000000 : Int) = (7239315169058134975673076166581813811386601069754481791113002162043550389919260385307847725485749516285857490008862348080911637280010503866168374313520551814174272755873 : Int) * 105456491402552916262335147464451056822425509259870370797009355216223276008079697960573899420264171502808021115980653081269749564070945665062321929584640000000000 * 250000000000000000000 := rfl
  have hBridge111 : (((((2 : Rat) * (q11EdgeS003G005082P01LogY * q11EdgeS003G005082P01LogH0)) + ((2 : Rat) * ((q11EdgeS003G005082P01LogY * q11EdgeS003G005082P01LogP6) / ((1 : Rat) - (q11EdgeS003G005082P01LogY ^ 2))))) + ((q11EdgeS003G005082P01LogUp - q11EdgeS003G005082P01LogDown) / q11EdgeS003G005082P01LogDown)) + ((q11EdgeS003G005082P01LogK : Rat) * L2.hi)) = N3.frac (7239315169058134975673076166581813811386601069754481791113002162043550389919260385307847725485749516285857490008862348080911637280010503866168374313520551814174272755873) (5149242744265279114371833372287649258907495569329607949072722422667152148832016501981147432630086499160547906053742826233874490433151643801871187968000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge101 hBridge106).trans (N3.add hInt107 hInt108 hInt109 hInt110)
  have hInt112 : 0 < (5149242744265279114371833372287649258907495569329607949072722422667152148832016501981147432630086499160547906053742826233874490433151643801871187968000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt113 : (1545802286049 : Int) * 5149242744265279114371833372287649258907495569329607949072722422667152148832016501981147432630086499160547906053742826233874490433151643801871187968000000000000000000000 ≤ (7239315169053542685115916208955215797422765807117190339506970160976816293001369578377154334810682130506965484009132498542202090626570527180454357172562751768785979598687 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3054599118264680656415160482147770932409658125394152286574629031020227673881736258772683127643014779873224876741211262260040891833177961314389064371695615919070602330112 rfl
  have hInt114 : (7239315169053542685115916208955215797422765807117190339506970160976816293001369578377154334810682130506965484009132498542202090626570527180454357172562751768785979598687 : Int) * 1099511627776 < ((1545802286049 : Int)+1) * 5149242744265279114371833372287649258907495569329607949072722422667152148832016501981147432630086499160547906053742826233874490433151643801871187968000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2094643626000598457956672890139878326497837443935455662498093391646924474950280243208464304987071719287323029312531563973833598599973682487482123596304384080929397669887 rfl
  have hBridge115 : (rdn ((((2 : Rat) * (q11EdgeS003G005082P01LogY * q11EdgeS003G005082P01LogH0)) - ((2 : Rat) * ((q11EdgeS003G005082P01LogY * q11EdgeS003G005082P01LogP6) / ((1 : Rat) - (q11EdgeS003G005082P01LogY ^ 2))))) + ((q11EdgeS003G005082P01LogK : Rat) * L2.lo))) = N3.frac (1545802286049) 1099511627776 := root129_rdn_cert (1545802286049 : Int) hInt112 hBridge91 hInt113 hInt114
  have hInt116 : 0 < (5149242744265279114371833372287649258907495569329607949072722422667152148832016501981147432630086499160547906053742826233874490433151643801871187968000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt117 : ((1545802286051 : Int)-1) * 5149242744265279114371833372287649258907495569329607949072722422667152148832016501981147432630086499160547906053742826233874490433151643801871187968000000000000000000000 < (7239315169058134975673076166581813811386601069754481791113002162043550389919260385307847725485749516285857490008862348080911637280010503866168374313520551814174272755873 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2954633239722700523671295036445409291738961191142719290733281914704541270042552154299576531251431419189602053249564799420968517020934868986994244032504507150931693928447 rfl
  have hInt118 : (7239315169058134975673076166581813811386601069754481791113002162043550389919260385307847725485749516285857490008862348080911637280010503866168374313520551814174272755873 : Int) * 1099511627776 ≤ (1545802286051 : Int) * 5149242744265279114371833372287649258907495569329607949072722422667152148832016501981147432630086499160547906053742826233874490433151643801871187968000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2194609504542578590700538335842239967168534378186888658339440507962610878789464347681570901378655079970945852804178026812905973412216774814876943935495492849068306071552 rfl
  have hBridge119 : (rup (((((2 : Rat) * (q11EdgeS003G005082P01LogY * q11EdgeS003G005082P01LogH0)) + ((2 : Rat) * ((q11EdgeS003G005082P01LogY * q11EdgeS003G005082P01LogP6) / ((1 : Rat) - (q11EdgeS003G005082P01LogY ^ 2))))) + ((q11EdgeS003G005082P01LogUp - q11EdgeS003G005082P01LogDown) / q11EdgeS003G005082P01LogDown)) + ((q11EdgeS003G005082P01LogK : Rat) * L2.hi))) = N3.frac (1545802286051) 1099511627776 := root129_rup_cert (1545802286051 : Int) hInt116 hBridge111 hInt117 hInt118
  have hBridge120 : q11EdgeS003G005082P01LogPositive.lo = N3.frac (1545802286049) (1099511627776) := rfl
  have hBridge121 : q11EdgeS003G005082P01LogPositive.hi = N3.frac (1545802286051) (1099511627776) := rfl
  have hInt122 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt123 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt124 : (1545802286049 : Int) * 1099511627776 = (1545802286049 : Int) * 1099511627776 := rfl
  have hBridge125 : (rdn ((((2 : Rat) * (q11EdgeS003G005082P01LogY * q11EdgeS003G005082P01LogH0)) - ((2 : Rat) * ((q11EdgeS003G005082P01LogY * q11EdgeS003G005082P01LogP6) / ((1 : Rat) - (q11EdgeS003G005082P01LogY ^ 2))))) + ((q11EdgeS003G005082P01LogK : Rat) * L2.lo))) = q11EdgeS003G005082P01LogPositive.lo := by simpa only [hBridge115, hBridge120] using N3.eq hInt122 hInt123 hInt124
  have hInt126 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt127 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt128 : (1545802286051 : Int) * 1099511627776 = (1545802286051 : Int) * 1099511627776 := rfl
  have hBridge129 : (rup (((((2 : Rat) * (q11EdgeS003G005082P01LogY * q11EdgeS003G005082P01LogH0)) + ((2 : Rat) * ((q11EdgeS003G005082P01LogY * q11EdgeS003G005082P01LogP6) / ((1 : Rat) - (q11EdgeS003G005082P01LogY ^ 2))))) + ((q11EdgeS003G005082P01LogUp - q11EdgeS003G005082P01LogDown) / q11EdgeS003G005082P01LogDown)) + ((q11EdgeS003G005082P01LogK : Rat) * L2.hi))) = q11EdgeS003G005082P01LogPositive.hi := by simpa only [hBridge119, hBridge121] using N3.eq hInt126 hInt127 hInt128
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge65, abs_of_nonneg hBridge16]
  exact ⟨hBridge125, hBridge129⟩
def q11EdgeS003G005082P01LogValue : QI := ⟨((1545802286049 : Rat) / 1099511627776), ((1545802286051 : Rat) / 1099511627776)⟩
theorem q11EdgeS003G005082P01LogValue_exact : logI q11EdgeS003G005082P01LogArgument = q11EdgeS003G005082P01LogValue := by
  refine q11LogI082_exact q11EdgeS003G005082P01LogArgument q11EdgeS003G005082P01LogK q11EdgeS003G005082P01LogPositive q11EdgeS003G005082P01LogValue q11EdgeS003G005082P01LogK_exact q11EdgeS003G005082P01LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G005082P01LogArgument = N3.frac (2597254642859249170261385146459786885249) (636708075559661425235623242282006250000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (636708075559661425235623242282006250000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 636708075559661425235623242282006249999 rfl
  have hInt7 : (0 : Int) * 636708075559661425235623242282006250000 < (2597254642859249170261385146459786885249 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2597254642859249170261385146459786885248 rfl
  have hBridge8 : (0 : Rat) < q11EdgeS003G005082P01LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS003G005082P01LogPositive.lo = N3.frac (1545802286049) (1099511627776) := rfl
  have hBridge10 : q11EdgeS003G005082P01LogPositive.hi = N3.frac (1545802286051) (1099511627776) := rfl
  have hBridge11 : q11EdgeS003G005082P01LogValue.lo = N3.frac (1545802286049) (1099511627776) := rfl
  have hBridge12 : q11EdgeS003G005082P01LogValue.hi = N3.frac (1545802286051) (1099511627776) := rfl
  have hInt13 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1545802286049 : Int) * 1099511627776 = (1545802286049 : Int) * 1099511627776 := rfl
  have hBridge16 : q11EdgeS003G005082P01LogPositive.lo = q11EdgeS003G005082P01LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1545802286051 : Int) * 1099511627776 = (1545802286051 : Int) * 1099511627776 := rfl
  have hBridge20 : q11EdgeS003G005082P01LogPositive.hi = q11EdgeS003G005082P01LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS003G005082P01AtanMagnitude : Rat := ((7237512713329547401 : Rat) / 789687607500000000)
def q11EdgeS003G005082P01AtanReduced : Rat := ((789687607500000000 : Rat) / 7237512713329547401)
def q11EdgeS003G005082P01AtanRatio : Rat := ((789687607500000000 : Rat) / 7237512713329547401)
def q11EdgeS003G005082P01AtanDown : Rat := ((119968107987 : Rat) / 1099511627776)
def q11EdgeS003G005082P01AtanUp : Rat := ((29992026997 : Rat) / 274877906944)
def q11EdgeS003G005082P01AtanIndex : Nat := 0
theorem q11EdgeS003G005082P01AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS003G005082P01AtanArgument = q11EdgeS003G005082P01AtanMagnitude := by
  have hBridge1 : q11EdgeS003G005082P01AtanArgument = N3.frac (7237512713329547401) (789687607500000000) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (789687607500000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 789687607499999999 rfl
  have hInt5 : (0 : Int) * 789687607500000000 ≤ (7237512713329547401 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 7237512713329547401 rfl
  have hBridge6 : (0 : Rat) ≤ q11EdgeS003G005082P01AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS003G005082P01AtanMagnitude = N3.frac (7237512713329547401) (789687607500000000) := rfl
  have hInt8 : (789687607500000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (789687607500000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (7237512713329547401 : Int) * 789687607500000000 = (7237512713329547401 : Int) * 789687607500000000 := rfl
  have hBridge11 : q11EdgeS003G005082P01AtanArgument = q11EdgeS003G005082P01AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS003G005082P01AtanReduced_exact : q11AtanPArg082 q11EdgeS003G005082P01AtanMagnitude = q11EdgeS003G005082P01AtanReduced := by
  have hBridge1 : q11EdgeS003G005082P01AtanMagnitude = N3.frac (7237512713329547401) (789687607500000000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (789687607500000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 789687607499999999 rfl
  have hInt5 : (1 : Int) * 789687607500000000 < (7237512713329547401 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 6447825105829547400 rfl
  have hBridge6 : (1 : Rat) < q11EdgeS003G005082P01AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (789687607500000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (7237512713329547401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (7237512713329547401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) * 789687607500000000 * (7237512713329547401 : Int) = (789687607500000000 : Int) * 1 * (7237512713329547401 : Int) := rfl
  have hBridge12 : ((1 : Rat) / q11EdgeS003G005082P01AtanMagnitude) = N3.frac (789687607500000000) (7237512713329547401) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS003G005082P01AtanReduced = N3.frac (789687607500000000) (7237512713329547401) := rfl
  have hInt14 : (7237512713329547401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7237512713329547401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (789687607500000000 : Int) * 7237512713329547401 = (789687607500000000 : Int) * 7237512713329547401 := rfl
  have hBridge17 : ((1 : Rat) / q11EdgeS003G005082P01AtanMagnitude) = q11EdgeS003G005082P01AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS003G005082P01AtanIndex_exact : atIdx q11EdgeS003G005082P01AtanReduced = q11EdgeS003G005082P01AtanIndex := by
  have hBridge1 : q11EdgeS003G005082P01AtanReduced = N3.frac (789687607500000000) (7237512713329547401) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (7237512713329547401 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7237512713329547400 rfl
  have hInt11 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt12 : (789687607500000000 : Int) * 8 < (1 : Int) * 7237512713329547401 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 920011853329547400 rfl
  have hBridge13 : q11EdgeS003G005082P01AtanReduced < ((1 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge9] using N3.lt hInt10 hInt11 hInt12
  simp only [atIdx, if_pos hBridge13, q11EdgeS003G005082P01AtanIndex]
theorem q11EdgeS003G005082P01AtanRatio_exact : (q11EdgeS003G005082P01AtanReduced - (q11EdgeS003G005082P01AtanIndex : Rat) / 4) / (1 + q11EdgeS003G005082P01AtanReduced * ((q11EdgeS003G005082P01AtanIndex : Rat) / 4)) = q11EdgeS003G005082P01AtanRatio := by
  have hBridge1 : q11EdgeS003G005082P01AtanReduced = N3.frac (789687607500000000) (7237512713329547401) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge3 : (q11EdgeS003G005082P01AtanIndex : Rat) = (0 : Rat) := by simp only [q11EdgeS003G005082P01AtanIndex, Nat.cast_zero]
  have hBridge4 : (q11EdgeS003G005082P01AtanIndex : Rat) = N3.frac (0) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (0 : Int) * 1 * (1 : Int) = (0 : Int) * 1 * (4 : Int) := rfl
  have hBridge11 : ((q11EdgeS003G005082P01AtanIndex : Rat) / (4 : Rat)) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (7237512713329547401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7237512713329547401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : ((789687607500000000 : Int) * 1 - (0 : Int) * 7237512713329547401) * (7237512713329547401 : Int) = (789687607500000000 : Int) * 7237512713329547401 * 1 := rfl
  have hBridge16 : (q11EdgeS003G005082P01AtanReduced - ((q11EdgeS003G005082P01AtanIndex : Rat) / (4 : Rat))) = N3.frac (789687607500000000) (7237512713329547401) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (7237512713329547401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (789687607500000000 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 7237512713329547401 * 1 := rfl
  have hBridge22 : (q11EdgeS003G005082P01AtanReduced * ((q11EdgeS003G005082P01AtanIndex : Rat) / (4 : Rat))) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : ((1 : Int) * 1 + (0 : Int) * 1) * (1 : Int) = (1 : Int) * 1 * 1 := rfl
  have hBridge27 : ((1 : Rat) + (q11EdgeS003G005082P01AtanReduced * ((q11EdgeS003G005082P01AtanIndex : Rat) / (4 : Rat)))) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (7237512713329547401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (7237512713329547401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (789687607500000000 : Int) * 1 * (7237512713329547401 : Int) = (789687607500000000 : Int) * 7237512713329547401 * (1 : Int) := rfl
  have hBridge33 : ((q11EdgeS003G005082P01AtanReduced - ((q11EdgeS003G005082P01AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS003G005082P01AtanReduced * ((q11EdgeS003G005082P01AtanIndex : Rat) / (4 : Rat))))) = N3.frac (789687607500000000) (7237512713329547401) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS003G005082P01AtanRatio = N3.frac (789687607500000000) (7237512713329547401) := rfl
  have hInt35 : (7237512713329547401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (7237512713329547401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (789687607500000000 : Int) * 7237512713329547401 = (789687607500000000 : Int) * 7237512713329547401 := rfl
  have hBridge38 : ((q11EdgeS003G005082P01AtanReduced - ((q11EdgeS003G005082P01AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS003G005082P01AtanReduced * ((q11EdgeS003G005082P01AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS003G005082P01AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS003G005082P01AtanDown_exact : rdn q11EdgeS003G005082P01AtanRatio = q11EdgeS003G005082P01AtanDown := by
  have hBridge1 : q11EdgeS003G005082P01AtanRatio = N3.frac (789687607500000000) (7237512713329547401) := rfl
  have hInt2 : 0 < (7237512713329547401 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : (119968107987 : Int) * 7237512713329547401 ≤ (789687607500000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 6855468998996808213 rfl
  have hInt4 : (789687607500000000 : Int) * 1099511627776 < ((119968107987 : Int)+1) * 7237512713329547401 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 382043714332739187 rfl
  have hBridge5 : (rdn q11EdgeS003G005082P01AtanRatio) = N3.frac (119968107987) 1099511627776 := root129_rdn_cert (119968107987 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS003G005082P01AtanDown = N3.frac (119968107987) (1099511627776) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (119968107987 : Int) * 1099511627776 = (119968107987 : Int) * 1099511627776 := rfl
  have hBridge10 : (rdn q11EdgeS003G005082P01AtanRatio) = q11EdgeS003G005082P01AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS003G005082P01AtanUp_exact : rup q11EdgeS003G005082P01AtanRatio = q11EdgeS003G005082P01AtanUp := by
  have hBridge1 : q11EdgeS003G005082P01AtanRatio = N3.frac (789687607500000000) (7237512713329547401) := rfl
  have hInt2 : 0 < (7237512713329547401 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : ((119968107988 : Int)-1) * 7237512713329547401 < (789687607500000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 6855468998996808212 rfl
  have hInt4 : (789687607500000000 : Int) * 1099511627776 ≤ (119968107988 : Int) * 7237512713329547401 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 382043714332739188 rfl
  have hBridge5 : (rup q11EdgeS003G005082P01AtanRatio) = N3.frac (119968107988) 1099511627776 := root129_rup_cert (119968107988 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS003G005082P01AtanUp = N3.frac (29992026997) (274877906944) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (119968107988 : Int) * 274877906944 = (29992026997 : Int) * 1099511627776 := rfl
  have hBridge10 : (rup q11EdgeS003G005082P01AtanRatio) = q11EdgeS003G005082P01AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS003G005082P01AtanH0 : Rat := ((141464134314267940356434224689327678495356688340907844077207758873764994420724085179712007460286997651913909946843365495251 : Rat) / (55 * 2 ^ 400))
def q11EdgeS003G005082P01AtanH1 : Rat := ((116647197933532779748241674561026252234255540249529336606701330819187867076859851791981266534800623 : Rat) / (165 * 2 ^ 320))
def q11EdgeS003G005082P01AtanH2 : Rat := ((19271562540243828808324875390714763466225550940307272802925092805256415651 : Rat) / (55 * 2 ^ 240))
def q11EdgeS003G005082P01AtanH3 : Rat := ((15929107483122117876438662263670367259569343616631 : Rat) / (77 * 2 ^ 160))
def q11EdgeS003G005082P01AtanH4 : Rat := ((13168652893355096483038415 : Rat) / (99 * 2 ^ 80))
def q11EdgeS003G005082P01AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS003G005082P01AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS003G005082P01AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS003G005082P01AtanP1 : Rat := ((14392346933980493192169 : Rat) / (1 * 2 ^ 80))
def q11EdgeS003G005082P01AtanP2 : Rat := ((207139650268057702864243140435243755562924561 : Rat) / (1 * 2 ^ 160))
def q11EdgeS003G005082P01AtanP3 : Rat := ((2981225710441271924601313231226319801696972503942237267360222962809 : Rat) / (1 * 2 ^ 240))
def q11EdgeS003G005082P01AtanP4 : Rat := ((42906834713173257574061575314169343519565140725354308577663551120041904739617171377042721 : Rat) / (1 * 2 ^ 320))
def q11EdgeS003G005082P01AtanP5 : Rat := ((617530051030946927677451040660389753560791487296404036732609952399275015800077562553710443316807647996375651849 : Rat) / (1 * 2 ^ 400))
def q11EdgeS003G005082P01AtanP6 : Rat := ((8887706736596066513639953920831505912303599754547428779774850594949716030000517149265156107466807232074589570959350188940894197170481 : Rat) / (1 * 2 ^ 480))
theorem q11EdgeS003G005082P01AtanH6_exact : hsum (-q11EdgeS003G005082P01AtanDown ^ 2) 6 0 = q11EdgeS003G005082P01AtanH6 := by
  have hBridge1 : q11EdgeS003G005082P01AtanDown = N3.frac (119968107987) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (119968107987 : Int) * (119968107987 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (14392346933980493192169 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS003G005082P01AtanDown * q11EdgeS003G005082P01AtanDown) = N3.frac (14392346933980493192169) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G005082P01AtanDown ^ 2) = (q11EdgeS003G005082P01AtanDown * q11EdgeS003G005082P01AtanDown) := pow_two q11EdgeS003G005082P01AtanDown
  have hBridge8 : (q11EdgeS003G005082P01AtanDown ^ 2) = N3.frac (14392346933980493192169) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G005082P01AtanDown ^ 2)) = N3.frac (-14392346933980493192169) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (14392346933980493192169) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G005082P01AtanH6 = N3.frac (0) (1) := rfl
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge15 : (0 : Rat) = q11EdgeS003G005082P01AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS003G005082P01AtanH5_exact : hsum (-q11EdgeS003G005082P01AtanDown ^ 2) 5 1 = q11EdgeS003G005082P01AtanH5 := by
  have hBridge1 : q11EdgeS003G005082P01AtanDown = N3.frac (119968107987) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (119968107987 : Int) * (119968107987 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (14392346933980493192169 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS003G005082P01AtanDown * q11EdgeS003G005082P01AtanDown) = N3.frac (14392346933980493192169) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G005082P01AtanDown ^ 2) = (q11EdgeS003G005082P01AtanDown * q11EdgeS003G005082P01AtanDown) := pow_two q11EdgeS003G005082P01AtanDown
  have hBridge8 : (q11EdgeS003G005082P01AtanDown ^ 2) = N3.frac (14392346933980493192169) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G005082P01AtanDown ^ 2)) = N3.frac (-14392346933980493192169) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (14392346933980493192169) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G005082P01AtanH5 = N3.frac (1) (11) := rfl
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G005082P01AtanH6 = N3.frac (0) (1) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (-14392346933980493192169 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS003G005082P01AtanDown ^ 2)) * q11EdgeS003G005082P01AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS003G005082P01AtanDown ^ 2)) * q11EdgeS003G005082P01AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS003G005082P01AtanDown ^ 2)) * q11EdgeS003G005082P01AtanH6)) = q11EdgeS003G005082P01AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G005082P01AtanDown ^ 2) 5 0 q11EdgeS003G005082P01AtanH6 q11EdgeS003G005082P01AtanH5 q11EdgeS003G005082P01AtanH6_exact hBridge33
private theorem root158SharedFracBridge_0610aafa780f54f3 : q11EdgeS003G005082P01AtanH4 = N3.frac (13168652893355096483038415) (((99 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS003G005082P01AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G005082P01AtanH4_exact : hsum (-q11EdgeS003G005082P01AtanDown ^ 2) 4 2 = q11EdgeS003G005082P01AtanH4 := by
  have hBridge1 : q11EdgeS003G005082P01AtanDown = N3.frac (119968107987) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (119968107987 : Int) * (119968107987 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (14392346933980493192169 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS003G005082P01AtanDown * q11EdgeS003G005082P01AtanDown) = N3.frac (14392346933980493192169) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G005082P01AtanDown ^ 2) = (q11EdgeS003G005082P01AtanDown * q11EdgeS003G005082P01AtanDown) := pow_two q11EdgeS003G005082P01AtanDown
  have hBridge8 : (q11EdgeS003G005082P01AtanDown ^ 2) = N3.frac (14392346933980493192169) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G005082P01AtanDown ^ 2)) = N3.frac (-14392346933980493192169) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (14392346933980493192169) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G005082P01AtanH4 = N3.frac (13168652893355096483038415) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_0610aafa780f54f3
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G005082P01AtanH5 = N3.frac (1) (11) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-14392346933980493192169 : Int) * (1 : Int) * (((11 * 2 ^ 80 : Nat) : Int) : Int) = (-14392346933980493192169 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS003G005082P01AtanDown ^ 2)) * q11EdgeS003G005082P01AtanH5) = N3.frac (-14392346933980493192169) (((11 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 80 : Nat) : Int) + (-14392346933980493192169 : Int) * 9) * (((99 * 2 ^ 80 : Nat) : Int) : Int) = (13168652893355096483038415 : Int) * 9 * ((11 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS003G005082P01AtanDown ^ 2)) * q11EdgeS003G005082P01AtanH5)) = N3.frac (13168652893355096483038415) (((99 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (13168652893355096483038415 : Int) * ((99 * 2 ^ 80 : Nat) : Int) = (13168652893355096483038415 : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS003G005082P01AtanDown ^ 2)) * q11EdgeS003G005082P01AtanH5)) = q11EdgeS003G005082P01AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G005082P01AtanDown ^ 2) 4 1 q11EdgeS003G005082P01AtanH5 q11EdgeS003G005082P01AtanH4 q11EdgeS003G005082P01AtanH5_exact hBridge33
private theorem root158SharedFracBridge_7c0670da444a88a3 : q11EdgeS003G005082P01AtanH3 = N3.frac (15929107483122117876438662263670367259569343616631) (((77 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS003G005082P01AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G005082P01AtanH3_exact : hsum (-q11EdgeS003G005082P01AtanDown ^ 2) 3 3 = q11EdgeS003G005082P01AtanH3 := by
  have hBridge1 : q11EdgeS003G005082P01AtanDown = N3.frac (119968107987) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (119968107987 : Int) * (119968107987 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (14392346933980493192169 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS003G005082P01AtanDown * q11EdgeS003G005082P01AtanDown) = N3.frac (14392346933980493192169) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G005082P01AtanDown ^ 2) = (q11EdgeS003G005082P01AtanDown * q11EdgeS003G005082P01AtanDown) := pow_two q11EdgeS003G005082P01AtanDown
  have hBridge8 : (q11EdgeS003G005082P01AtanDown ^ 2) = N3.frac (14392346933980493192169) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G005082P01AtanDown ^ 2)) = N3.frac (-14392346933980493192169) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (14392346933980493192169) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G005082P01AtanH3 = N3.frac (15929107483122117876438662263670367259569343616631) (((77 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_7c0670da444a88a3
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G005082P01AtanH4 = N3.frac (13168652893355096483038415) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_0610aafa780f54f3
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((11 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-14392346933980493192169 : Int) * (13168652893355096483038415 : Int) * (((11 * 2 ^ 160 : Nat) : Int) : Int) = (-21058646788259174828838699458392279520844908015 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS003G005082P01AtanDown ^ 2)) * q11EdgeS003G005082P01AtanH4) = N3.frac (-21058646788259174828838699458392279520844908015) (((11 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((77 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 160 : Nat) : Int) + (-21058646788259174828838699458392279520844908015 : Int) * 7) * (((77 * 2 ^ 160 : Nat) : Int) : Int) = (15929107483122117876438662263670367259569343616631 : Int) * 7 * ((11 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS003G005082P01AtanDown ^ 2)) * q11EdgeS003G005082P01AtanH4)) = N3.frac (15929107483122117876438662263670367259569343616631) (((77 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((77 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt31 : (((77 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt32 : (15929107483122117876438662263670367259569343616631 : Int) * ((77 * 2 ^ 160 : Nat) : Int) = (15929107483122117876438662263670367259569343616631 : Int) * ((77 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS003G005082P01AtanDown ^ 2)) * q11EdgeS003G005082P01AtanH4)) = q11EdgeS003G005082P01AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G005082P01AtanDown ^ 2) 3 2 q11EdgeS003G005082P01AtanH4 q11EdgeS003G005082P01AtanH3 q11EdgeS003G005082P01AtanH4_exact hBridge33
private theorem root158SharedFracBridge_0b85aa73ee25620f : q11EdgeS003G005082P01AtanH2 = N3.frac (19271562540243828808324875390714763466225550940307272802925092805256415651) (((55 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS003G005082P01AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G005082P01AtanH2_exact : hsum (-q11EdgeS003G005082P01AtanDown ^ 2) 2 4 = q11EdgeS003G005082P01AtanH2 := by
  have hBridge1 : q11EdgeS003G005082P01AtanDown = N3.frac (119968107987) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (119968107987 : Int) * (119968107987 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (14392346933980493192169 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS003G005082P01AtanDown * q11EdgeS003G005082P01AtanDown) = N3.frac (14392346933980493192169) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G005082P01AtanDown ^ 2) = (q11EdgeS003G005082P01AtanDown * q11EdgeS003G005082P01AtanDown) := pow_two q11EdgeS003G005082P01AtanDown
  have hBridge8 : (q11EdgeS003G005082P01AtanDown ^ 2) = N3.frac (14392346933980493192169) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G005082P01AtanDown ^ 2)) = N3.frac (-14392346933980493192169) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (14392346933980493192169) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G005082P01AtanH2 = N3.frac (19271562540243828808324875390714763466225550940307272802925092805256415651) (((55 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_0b85aa73ee25620f
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G005082P01AtanH3 = N3.frac (15929107483122117876438662263670367259569343616631) (((77 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_7c0670da444a88a3
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((77 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt22 : (((11 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-14392346933980493192169 : Int) * (15929107483122117876438662263670367259569343616631 : Int) * (((11 * 2 ^ 240 : Nat) : Int) : Int) = (-32751034463679763418279423491468041575354385064907147282515081792480377 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((77 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS003G005082P01AtanDown ^ 2)) * q11EdgeS003G005082P01AtanH3) = N3.frac (-32751034463679763418279423491468041575354385064907147282515081792480377) (((11 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((55 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 55 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 54)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 240 : Nat) : Int) + (-32751034463679763418279423491468041575354385064907147282515081792480377 : Int) * 5) * (((55 * 2 ^ 240 : Nat) : Int) : Int) = (19271562540243828808324875390714763466225550940307272802925092805256415651 : Int) * 5 * ((11 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS003G005082P01AtanDown ^ 2)) * q11EdgeS003G005082P01AtanH3)) = N3.frac (19271562540243828808324875390714763466225550940307272802925092805256415651) (((55 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((55 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 55 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 54)
  have hInt31 : (((55 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 55 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 54)
  have hInt32 : (19271562540243828808324875390714763466225550940307272802925092805256415651 : Int) * ((55 * 2 ^ 240 : Nat) : Int) = (19271562540243828808324875390714763466225550940307272802925092805256415651 : Int) * ((55 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS003G005082P01AtanDown ^ 2)) * q11EdgeS003G005082P01AtanH3)) = q11EdgeS003G005082P01AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G005082P01AtanDown ^ 2) 2 3 q11EdgeS003G005082P01AtanH3 q11EdgeS003G005082P01AtanH2 q11EdgeS003G005082P01AtanH3_exact hBridge33
private theorem root158SharedFracBridge_957ac3f14fe40fc5 : q11EdgeS003G005082P01AtanH1 = N3.frac (116647197933532779748241674561026252234255540249529336606701330819187867076859851791981266534800623) (((165 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS003G005082P01AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G005082P01AtanH1_exact : hsum (-q11EdgeS003G005082P01AtanDown ^ 2) 1 5 = q11EdgeS003G005082P01AtanH1 := by
  have hBridge1 : q11EdgeS003G005082P01AtanDown = N3.frac (119968107987) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (119968107987 : Int) * (119968107987 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (14392346933980493192169 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS003G005082P01AtanDown * q11EdgeS003G005082P01AtanDown) = N3.frac (14392346933980493192169) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G005082P01AtanDown ^ 2) = (q11EdgeS003G005082P01AtanDown * q11EdgeS003G005082P01AtanDown) := pow_two q11EdgeS003G005082P01AtanDown
  have hBridge8 : (q11EdgeS003G005082P01AtanDown ^ 2) = N3.frac (14392346933980493192169) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G005082P01AtanDown ^ 2)) = N3.frac (-14392346933980493192169) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (14392346933980493192169) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G005082P01AtanH1 = N3.frac (116647197933532779748241674561026252234255540249529336606701330819187867076859851791981266534800623) (((165 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_957ac3f14fe40fc5
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G005082P01AtanH2 = N3.frac (19271562540243828808324875390714763466225550940307272802925092805256415651) (((55 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_0b85aa73ee25620f
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((55 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 55 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 54)
  have hInt22 : (((55 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 55 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 54)
  have hInt23 : (-14392346933980493192169 : Int) * (19271562540243828808324875390714763466225550940307272802925092805256415651 : Int) * (((55 * 2 ^ 320 : Nat) : Int) : Int) = (-277363014039091594494839759433038022964402826695521913461985870344739280358459486427216082237019 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((55 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS003G005082P01AtanDown ^ 2)) * q11EdgeS003G005082P01AtanH2) = N3.frac (-277363014039091594494839759433038022964402826695521913461985870344739280358459486427216082237019) (((55 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((55 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 55 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 54)
  have hInt27 : (((165 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 165 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 164)
  have hInt28 : ((1 : Int) * ((55 * 2 ^ 320 : Nat) : Int) + (-277363014039091594494839759433038022964402826695521913461985870344739280358459486427216082237019 : Int) * 3) * (((165 * 2 ^ 320 : Nat) : Int) : Int) = (116647197933532779748241674561026252234255540249529336606701330819187867076859851791981266534800623 : Int) * 3 * ((55 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS003G005082P01AtanDown ^ 2)) * q11EdgeS003G005082P01AtanH2)) = N3.frac (116647197933532779748241674561026252234255540249529336606701330819187867076859851791981266534800623) (((165 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((165 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 165 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 164)
  have hInt31 : (((165 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 165 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 164)
  have hInt32 : (116647197933532779748241674561026252234255540249529336606701330819187867076859851791981266534800623 : Int) * ((165 * 2 ^ 320 : Nat) : Int) = (116647197933532779748241674561026252234255540249529336606701330819187867076859851791981266534800623 : Int) * ((165 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS003G005082P01AtanDown ^ 2)) * q11EdgeS003G005082P01AtanH2)) = q11EdgeS003G005082P01AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G005082P01AtanDown ^ 2) 1 4 q11EdgeS003G005082P01AtanH2 q11EdgeS003G005082P01AtanH1 q11EdgeS003G005082P01AtanH2_exact hBridge33
private theorem root158SharedFracBridge_42d98e534338a428 : q11EdgeS003G005082P01AtanH0 = N3.frac (141464134314267940356434224689327678495356688340907844077207758873764994420724085179712007460286997651913909946843365495251) (((55 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS003G005082P01AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G005082P01AtanH0_exact : hsum (-q11EdgeS003G005082P01AtanDown ^ 2) 0 6 = q11EdgeS003G005082P01AtanH0 := by
  have hBridge1 : q11EdgeS003G005082P01AtanDown = N3.frac (119968107987) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (119968107987 : Int) * (119968107987 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (14392346933980493192169 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS003G005082P01AtanDown * q11EdgeS003G005082P01AtanDown) = N3.frac (14392346933980493192169) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G005082P01AtanDown ^ 2) = (q11EdgeS003G005082P01AtanDown * q11EdgeS003G005082P01AtanDown) := pow_two q11EdgeS003G005082P01AtanDown
  have hBridge8 : (q11EdgeS003G005082P01AtanDown ^ 2) = N3.frac (14392346933980493192169) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G005082P01AtanDown ^ 2)) = N3.frac (-14392346933980493192169) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (14392346933980493192169) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G005082P01AtanH0 = N3.frac (141464134314267940356434224689327678495356688340907844077207758873764994420724085179712007460286997651913909946843365495251) (((55 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_42d98e534338a428
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G005082P01AtanH1 = N3.frac (116647197933532779748241674561026252234255540249529336606701330819187867076859851791981266534800623) (((165 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_957ac3f14fe40fc5
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((165 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 165 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 164)
  have hInt22 : (((55 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 55 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 54)
  have hInt23 : (-14392346933980493192169 : Int) * (116647197933532779748241674561026252234255540249529336606701330819187867076859851791981266534800623 : Int) * (((55 * 2 ^ 400 : Nat) : Int) : Int) = (-559608980512032074641329770837974592777130264699449128478505735970624790202180524918486970120583077060764511657746640429 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((165 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS003G005082P01AtanDown ^ 2)) * q11EdgeS003G005082P01AtanH1) = N3.frac (-559608980512032074641329770837974592777130264699449128478505735970624790202180524918486970120583077060764511657746640429) (((55 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((55 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 55 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 54)
  have hInt27 : (((55 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 55 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 54)
  have hInt28 : ((1 : Int) * ((55 * 2 ^ 400 : Nat) : Int) + (-559608980512032074641329770837974592777130264699449128478505735970624790202180524918486970120583077060764511657746640429 : Int) * 1) * (((55 * 2 ^ 400 : Nat) : Int) : Int) = (141464134314267940356434224689327678495356688340907844077207758873764994420724085179712007460286997651913909946843365495251 : Int) * 1 * ((55 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS003G005082P01AtanDown ^ 2)) * q11EdgeS003G005082P01AtanH1)) = N3.frac (141464134314267940356434224689327678495356688340907844077207758873764994420724085179712007460286997651913909946843365495251) (((55 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((55 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 55 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 54)
  have hInt31 : (((55 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 55 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 54)
  have hInt32 : (141464134314267940356434224689327678495356688340907844077207758873764994420724085179712007460286997651913909946843365495251 : Int) * ((55 * 2 ^ 400 : Nat) : Int) = (141464134314267940356434224689327678495356688340907844077207758873764994420724085179712007460286997651913909946843365495251 : Int) * ((55 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS003G005082P01AtanDown ^ 2)) * q11EdgeS003G005082P01AtanH1)) = q11EdgeS003G005082P01AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G005082P01AtanDown ^ 2) 0 5 q11EdgeS003G005082P01AtanH1 q11EdgeS003G005082P01AtanH0 q11EdgeS003G005082P01AtanH1_exact hBridge33
theorem q11EdgeS003G005082P01AtanP0_exact : (q11EdgeS003G005082P01AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS003G005082P01AtanP0 := by
  have hBridge1 : q11EdgeS003G005082P01AtanP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS003G005082P01AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_3b0aa050ebc30e00 : q11EdgeS003G005082P01AtanP1 = N3.frac (14392346933980493192169) (((1 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS003G005082P01AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G005082P01AtanP1_exact : (q11EdgeS003G005082P01AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS003G005082P01AtanP1 := by
  have hBridge1 : q11EdgeS003G005082P01AtanP1 = N3.frac (14392346933980493192169) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_3b0aa050ebc30e00
  have hBridge2 : q11EdgeS003G005082P01AtanP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS003G005082P01AtanDown = N3.frac (119968107987) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (119968107987 : Int) * (119968107987 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (14392346933980493192169 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS003G005082P01AtanDown * q11EdgeS003G005082P01AtanDown) = N3.frac (14392346933980493192169) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G005082P01AtanDown ^ 2) = (q11EdgeS003G005082P01AtanDown * q11EdgeS003G005082P01AtanDown) := pow_two q11EdgeS003G005082P01AtanDown
  have hBridge10 : (q11EdgeS003G005082P01AtanDown ^ 2) = N3.frac (14392346933980493192169) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (14392346933980493192169 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (14392346933980493192169 : Int) * 1 * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G005082P01AtanP0 * (q11EdgeS003G005082P01AtanDown ^ 2)) = N3.frac (14392346933980493192169) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (14392346933980493192169 : Int) * ((1 * 2 ^ 80 : Nat) : Int) = (14392346933980493192169 : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G005082P01AtanP0 * (q11EdgeS003G005082P01AtanDown ^ 2)) = q11EdgeS003G005082P01AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G005082P01AtanDown ^ 2) 0 q11EdgeS003G005082P01AtanP0 q11EdgeS003G005082P01AtanP1 q11EdgeS003G005082P01AtanP0_exact hBridge19
private theorem root158SharedFracBridge_5505e06137fa2931 : q11EdgeS003G005082P01AtanP2 = N3.frac (207139650268057702864243140435243755562924561) (((1 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS003G005082P01AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G005082P01AtanP2_exact : (q11EdgeS003G005082P01AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS003G005082P01AtanP2 := by
  have hBridge1 : q11EdgeS003G005082P01AtanP2 = N3.frac (207139650268057702864243140435243755562924561) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_5505e06137fa2931
  have hBridge2 : q11EdgeS003G005082P01AtanP1 = N3.frac (14392346933980493192169) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_3b0aa050ebc30e00
  have hBridge3 : q11EdgeS003G005082P01AtanDown = N3.frac (119968107987) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (119968107987 : Int) * (119968107987 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (14392346933980493192169 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS003G005082P01AtanDown * q11EdgeS003G005082P01AtanDown) = N3.frac (14392346933980493192169) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G005082P01AtanDown ^ 2) = (q11EdgeS003G005082P01AtanDown * q11EdgeS003G005082P01AtanDown) := pow_two q11EdgeS003G005082P01AtanDown
  have hBridge10 : (q11EdgeS003G005082P01AtanDown ^ 2) = N3.frac (14392346933980493192169) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (14392346933980493192169 : Int) * (14392346933980493192169 : Int) * (((1 * 2 ^ 160 : Nat) : Int) : Int) = (207139650268057702864243140435243755562924561 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G005082P01AtanP1 * (q11EdgeS003G005082P01AtanDown ^ 2)) = N3.frac (207139650268057702864243140435243755562924561) (((1 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (207139650268057702864243140435243755562924561 : Int) * ((1 * 2 ^ 160 : Nat) : Int) = (207139650268057702864243140435243755562924561 : Int) * ((1 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G005082P01AtanP1 * (q11EdgeS003G005082P01AtanDown ^ 2)) = q11EdgeS003G005082P01AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G005082P01AtanDown ^ 2) 1 q11EdgeS003G005082P01AtanP1 q11EdgeS003G005082P01AtanP2 q11EdgeS003G005082P01AtanP1_exact hBridge19
private theorem root158SharedFracBridge_c673c4d407092893 : q11EdgeS003G005082P01AtanP3 = N3.frac (2981225710441271924601313231226319801696972503942237267360222962809) (((1 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS003G005082P01AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G005082P01AtanP3_exact : (q11EdgeS003G005082P01AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS003G005082P01AtanP3 := by
  have hBridge1 : q11EdgeS003G005082P01AtanP3 = N3.frac (2981225710441271924601313231226319801696972503942237267360222962809) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_c673c4d407092893
  have hBridge2 : q11EdgeS003G005082P01AtanP2 = N3.frac (207139650268057702864243140435243755562924561) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_5505e06137fa2931
  have hBridge3 : q11EdgeS003G005082P01AtanDown = N3.frac (119968107987) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (119968107987 : Int) * (119968107987 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (14392346933980493192169 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS003G005082P01AtanDown * q11EdgeS003G005082P01AtanDown) = N3.frac (14392346933980493192169) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G005082P01AtanDown ^ 2) = (q11EdgeS003G005082P01AtanDown * q11EdgeS003G005082P01AtanDown) := pow_two q11EdgeS003G005082P01AtanDown
  have hBridge10 : (q11EdgeS003G005082P01AtanDown ^ 2) = N3.frac (14392346933980493192169) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (207139650268057702864243140435243755562924561 : Int) * (14392346933980493192169 : Int) * (((1 * 2 ^ 240 : Nat) : Int) : Int) = (2981225710441271924601313231226319801696972503942237267360222962809 : Int) * ((1 * 2 ^ 160 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G005082P01AtanP2 * (q11EdgeS003G005082P01AtanDown ^ 2)) = N3.frac (2981225710441271924601313231226319801696972503942237267360222962809) (((1 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (2981225710441271924601313231226319801696972503942237267360222962809 : Int) * ((1 * 2 ^ 240 : Nat) : Int) = (2981225710441271924601313231226319801696972503942237267360222962809 : Int) * ((1 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G005082P01AtanP2 * (q11EdgeS003G005082P01AtanDown ^ 2)) = q11EdgeS003G005082P01AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G005082P01AtanDown ^ 2) 2 q11EdgeS003G005082P01AtanP2 q11EdgeS003G005082P01AtanP3 q11EdgeS003G005082P01AtanP2_exact hBridge19
private theorem root158SharedFracBridge_8f4ee8e33efafdf0 : q11EdgeS003G005082P01AtanP4 = N3.frac (42906834713173257574061575314169343519565140725354308577663551120041904739617171377042721) (((1 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS003G005082P01AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G005082P01AtanP4_exact : (q11EdgeS003G005082P01AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS003G005082P01AtanP4 := by
  have hBridge1 : q11EdgeS003G005082P01AtanP4 = N3.frac (42906834713173257574061575314169343519565140725354308577663551120041904739617171377042721) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_8f4ee8e33efafdf0
  have hBridge2 : q11EdgeS003G005082P01AtanP3 = N3.frac (2981225710441271924601313231226319801696972503942237267360222962809) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_c673c4d407092893
  have hBridge3 : q11EdgeS003G005082P01AtanDown = N3.frac (119968107987) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (119968107987 : Int) * (119968107987 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (14392346933980493192169 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS003G005082P01AtanDown * q11EdgeS003G005082P01AtanDown) = N3.frac (14392346933980493192169) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G005082P01AtanDown ^ 2) = (q11EdgeS003G005082P01AtanDown * q11EdgeS003G005082P01AtanDown) := pow_two q11EdgeS003G005082P01AtanDown
  have hBridge10 : (q11EdgeS003G005082P01AtanDown ^ 2) = N3.frac (14392346933980493192169) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (2981225710441271924601313231226319801696972503942237267360222962809 : Int) * (14392346933980493192169 : Int) * (((1 * 2 ^ 320 : Nat) : Int) : Int) = (42906834713173257574061575314169343519565140725354308577663551120041904739617171377042721 : Int) * ((1 * 2 ^ 240 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G005082P01AtanP3 * (q11EdgeS003G005082P01AtanDown ^ 2)) = N3.frac (42906834713173257574061575314169343519565140725354308577663551120041904739617171377042721) (((1 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (42906834713173257574061575314169343519565140725354308577663551120041904739617171377042721 : Int) * ((1 * 2 ^ 320 : Nat) : Int) = (42906834713173257574061575314169343519565140725354308577663551120041904739617171377042721 : Int) * ((1 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G005082P01AtanP3 * (q11EdgeS003G005082P01AtanDown ^ 2)) = q11EdgeS003G005082P01AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G005082P01AtanDown ^ 2) 3 q11EdgeS003G005082P01AtanP3 q11EdgeS003G005082P01AtanP4 q11EdgeS003G005082P01AtanP3_exact hBridge19
private theorem root158SharedFracBridge_2848d6259a50453f : q11EdgeS003G005082P01AtanP5 = N3.frac (617530051030946927677451040660389753560791487296404036732609952399275015800077562553710443316807647996375651849) (((1 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS003G005082P01AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G005082P01AtanP5_exact : (q11EdgeS003G005082P01AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS003G005082P01AtanP5 := by
  have hBridge1 : q11EdgeS003G005082P01AtanP5 = N3.frac (617530051030946927677451040660389753560791487296404036732609952399275015800077562553710443316807647996375651849) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_2848d6259a50453f
  have hBridge2 : q11EdgeS003G005082P01AtanP4 = N3.frac (42906834713173257574061575314169343519565140725354308577663551120041904739617171377042721) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_8f4ee8e33efafdf0
  have hBridge3 : q11EdgeS003G005082P01AtanDown = N3.frac (119968107987) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (119968107987 : Int) * (119968107987 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (14392346933980493192169 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS003G005082P01AtanDown * q11EdgeS003G005082P01AtanDown) = N3.frac (14392346933980493192169) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G005082P01AtanDown ^ 2) = (q11EdgeS003G005082P01AtanDown * q11EdgeS003G005082P01AtanDown) := pow_two q11EdgeS003G005082P01AtanDown
  have hBridge10 : (q11EdgeS003G005082P01AtanDown ^ 2) = N3.frac (14392346933980493192169) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (42906834713173257574061575314169343519565140725354308577663551120041904739617171377042721 : Int) * (14392346933980493192169 : Int) * (((1 * 2 ^ 400 : Nat) : Int) : Int) = (617530051030946927677451040660389753560791487296404036732609952399275015800077562553710443316807647996375651849 : Int) * ((1 * 2 ^ 320 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G005082P01AtanP4 * (q11EdgeS003G005082P01AtanDown ^ 2)) = N3.frac (617530051030946927677451040660389753560791487296404036732609952399275015800077562553710443316807647996375651849) (((1 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (617530051030946927677451040660389753560791487296404036732609952399275015800077562553710443316807647996375651849 : Int) * ((1 * 2 ^ 400 : Nat) : Int) = (617530051030946927677451040660389753560791487296404036732609952399275015800077562553710443316807647996375651849 : Int) * ((1 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G005082P01AtanP4 * (q11EdgeS003G005082P01AtanDown ^ 2)) = q11EdgeS003G005082P01AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G005082P01AtanDown ^ 2) 4 q11EdgeS003G005082P01AtanP4 q11EdgeS003G005082P01AtanP5 q11EdgeS003G005082P01AtanP4_exact hBridge19
private theorem root158SharedFracBridge_47492e9689524035 : q11EdgeS003G005082P01AtanP6 = N3.frac (8887706736596066513639953920831505912303599754547428779774850594949716030000517149265156107466807232074589570959350188940894197170481) (((1 * 2 ^ 480 : Nat) : Int)) := by simp only [q11EdgeS003G005082P01AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G005082P01AtanP6_exact : (q11EdgeS003G005082P01AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS003G005082P01AtanP6 := by
  have hBridge1 : q11EdgeS003G005082P01AtanP6 = N3.frac (8887706736596066513639953920831505912303599754547428779774850594949716030000517149265156107466807232074589570959350188940894197170481) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_47492e9689524035
  have hBridge2 : q11EdgeS003G005082P01AtanP5 = N3.frac (617530051030946927677451040660389753560791487296404036732609952399275015800077562553710443316807647996375651849) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_2848d6259a50453f
  have hBridge3 : q11EdgeS003G005082P01AtanDown = N3.frac (119968107987) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (119968107987 : Int) * (119968107987 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (14392346933980493192169 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS003G005082P01AtanDown * q11EdgeS003G005082P01AtanDown) = N3.frac (14392346933980493192169) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G005082P01AtanDown ^ 2) = (q11EdgeS003G005082P01AtanDown * q11EdgeS003G005082P01AtanDown) := pow_two q11EdgeS003G005082P01AtanDown
  have hBridge10 : (q11EdgeS003G005082P01AtanDown ^ 2) = N3.frac (14392346933980493192169) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (617530051030946927677451040660389753560791487296404036732609952399275015800077562553710443316807647996375651849 : Int) * (14392346933980493192169 : Int) * (((1 * 2 ^ 480 : Nat) : Int) : Int) = (8887706736596066513639953920831505912303599754547428779774850594949716030000517149265156107466807232074589570959350188940894197170481 : Int) * ((1 * 2 ^ 400 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G005082P01AtanP5 * (q11EdgeS003G005082P01AtanDown ^ 2)) = N3.frac (8887706736596066513639953920831505912303599754547428779774850594949716030000517149265156107466807232074589570959350188940894197170481) (((1 * 2 ^ 480 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (8887706736596066513639953920831505912303599754547428779774850594949716030000517149265156107466807232074589570959350188940894197170481 : Int) * ((1 * 2 ^ 480 : Nat) : Int) = (8887706736596066513639953920831505912303599754547428779774850594949716030000517149265156107466807232074589570959350188940894197170481 : Int) * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G005082P01AtanP5 * (q11EdgeS003G005082P01AtanDown ^ 2)) = q11EdgeS003G005082P01AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G005082P01AtanDown ^ 2) 5 q11EdgeS003G005082P01AtanP5 q11EdgeS003G005082P01AtanP6 q11EdgeS003G005082P01AtanP5_exact hBridge19
def q11EdgeS003G005082P01AtanSeries : QI := ⟨((20516903181903182435868233835907664780661419328943801155996796268656106883616641369202678277157251234947226246145003845389443210430578112905530345909062792167 : Rat) / (55 * 2 ^ 520)), ((20516903182083900648425505860168564719534299013953289237904989758054758539545989819472183045266420196847692839618326639100015273573824913514253808738619558937 : Rat) / (55 * 2 ^ 520))⟩
def q11EdgeS003G005082P01AtanShifted : QI := ⟨((20516903181903182435868233835907664780661419328943801155996796268656106883616641369202678277157251234947226246145003845389443210430578112905530345909062792167 : Rat) / (55 * 2 ^ 520)), ((20516903182083900648425505860168564719534299013953289237904989758054758539545989819472183045266420196847692839618326639100015273573824913514253808738619558937 : Rat) / (55 * 2 ^ 520))⟩
def q11EdgeS003G005082P01AtanPositive : QI := ⟨((5264684065014049116825687520695497142955555957300167394360767168827169015597379811108988527572323787570591833636940350510875356980256901848571054896575965414002653313627403 : Rat) / (1049041748046875 * 2 ^ 520)), ((5264684065017496043200145484687212741532729019527095717139139758761868191426715732890671819118694230324713967732404538037958759727593774303954884703466792693937134531775221 : Rat) / (1049041748046875 * 2 ^ 520))⟩
def q11EdgeS003G005082P01AtanValue : QI := ⟨((1607613422465 : Rat) / 1099511627776), ((1607613422467 : Rat) / 1099511627776)⟩
private theorem root158SharedFracBridge_df678d88a8790a57 : q11EdgeS003G005082P01AtanSeries.lo = N3.frac (20516903181903182435868233835907664780661419328943801155996796268656106883616641369202678277157251234947226246145003845389443210430578112905530345909062792167) (((55 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS003G005082P01AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_bef9c561361e3b26 : q11EdgeS003G005082P01AtanSeries.hi = N3.frac (20516903182083900648425505860168564719534299013953289237904989758054758539545989819472183045266420196847692839618326639100015273573824913514253808738619558937) (((55 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS003G005082P01AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G005082P01AtanSeries_exact : atser q11EdgeS003G005082P01AtanRatio = q11EdgeS003G005082P01AtanSeries := by
  refine q11Atser082_exact q11EdgeS003G005082P01AtanRatio q11EdgeS003G005082P01AtanDown q11EdgeS003G005082P01AtanUp q11EdgeS003G005082P01AtanH0 q11EdgeS003G005082P01AtanP6 q11EdgeS003G005082P01AtanSeries
    q11EdgeS003G005082P01AtanDown_exact q11EdgeS003G005082P01AtanUp_exact q11EdgeS003G005082P01AtanH0_exact q11EdgeS003G005082P01AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G005082P01AtanDown = N3.frac (119968107987) (1099511627776) := rfl
  have hBridge5 : q11EdgeS003G005082P01AtanUp = N3.frac (29992026997) (274877906944) := rfl
  have hBridge6 : q11EdgeS003G005082P01AtanH0 = N3.frac (141464134314267940356434224689327678495356688340907844077207758873764994420724085179712007460286997651913909946843365495251) (((55 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_42d98e534338a428
  have hBridge7 : q11EdgeS003G005082P01AtanP6 = N3.frac (8887706736596066513639953920831505912303599754547428779774850594949716030000517149265156107466807232074589570959350188940894197170481) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_47492e9689524035
  have hInt8 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt9 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt10 : (0 : Int) * 1099511627776 ≤ (119968107987 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 119968107987 rfl
  have hBridge11 : (0 : Rat) ≤ q11EdgeS003G005082P01AtanDown := by simpa only [hBridge1, hBridge4] using N3.le hInt8 hInt9 hInt10
  have hInt12 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((55 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 55 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 54)
  have hInt14 : (((55 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 55 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 54)
  have hInt15 : (119968107987 : Int) * (141464134314267940356434224689327678495356688340907844077207758873764994420724085179712007460286997651913909946843365495251 : Int) * (((55 * 2 ^ 440 : Nat) : Int) : Int) = (16971184541701568463532776337791884460158968864964736107869818782002096351925879561571476412556260148316823385730298301508781703669737 : Int) * 1099511627776 * ((55 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS003G005082P01AtanDown * q11EdgeS003G005082P01AtanH0) = N3.frac (16971184541701568463532776337791884460158968864964736107869818782002096351925879561571476412556260148316823385730298301508781703669737) (((55 * 2 ^ 440 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hInt17 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt19 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (119968107987 : Int) * (8887706736596066513639953920831505912303599754547428779774850594949716030000517149265156107466807232074589570959350188940894197170481 : Int) * (((1 * 2 ^ 520 : Nat) : Int) : Int) = (1066241361532744272307792600412018150119067207282372630165220917721718729522086973028887645596990507035636931687555322654210048206489934456731747 : Int) * 1099511627776 * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge21 : (q11EdgeS003G005082P01AtanDown * q11EdgeS003G005082P01AtanP6) = N3.frac (1066241361532744272307792600412018150119067207282372630165220917721718729522086973028887645596990507035636931687555322654210048206489934456731747) (((1 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt23 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt26 : (13 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1066241361532744272307792600412018150119067207282372630165220917721718729522086973028887645596990507035636931687555322654210048206489934456731747 : Int) * 1 * (((1 * 2 ^ 520 : Nat) : Int) : Int) = (82018566271749559408291738493232165393774400560182510012709301363209133040160536386837511199768500541202840899042717127246926785114610342825519 : Int) * ((1 * 2 ^ 520 : Nat) : Int) * (13 : Int) := rfl
  have hBridge28 : ((q11EdgeS003G005082P01AtanDown * q11EdgeS003G005082P01AtanP6) / (13 : Rat)) = N3.frac (82018566271749559408291738493232165393774400560182510012709301363209133040160536386837511199768500541202840899042717127246926785114610342825519) (((1 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge21 hBridge22).trans (N3.div hInt23 hInt26 hInt24 hInt25 hInt27)
  have hInt29 : (((55 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 55 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 54)
  have hInt30 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt31 : (((55 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 55 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 54)
  have hInt32 : ((16971184541701568463532776337791884460158968864964736107869818782002096351925879561571476412556260148316823385730298301508781703669737 : Int) * ((1 * 2 ^ 520 : Nat) : Int) - (82018566271749559408291738493232165393774400560182510012709301363209133040160536386837511199768500541202840899042717127246926785114610342825519 : Int) * ((55 * 2 ^ 440 : Nat) : Int)) * (((55 * 2 ^ 520 : Nat) : Int) : Int) = (20516903181903182435868233835907664780661419328943801155996796268656106883616641369202678277157251234947226246145003845389443210430578112905530345909062792167 : Int) * ((55 * 2 ^ 440 : Nat) : Int) * ((1 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge33 : ((q11EdgeS003G005082P01AtanDown * q11EdgeS003G005082P01AtanH0) - ((q11EdgeS003G005082P01AtanDown * q11EdgeS003G005082P01AtanP6) / (13 : Rat))) = N3.frac (20516903181903182435868233835907664780661419328943801155996796268656106883616641369202678277157251234947226246145003845389443210430578112905530345909062792167) (((55 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge28).trans (N3.sub hInt29 hInt30 hInt31 hInt32)
  have hInt34 : (((55 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 55 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 54)
  have hInt35 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt36 : (((55 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 55 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 54)
  have hInt37 : ((16971184541701568463532776337791884460158968864964736107869818782002096351925879561571476412556260148316823385730298301508781703669737 : Int) * ((1 * 2 ^ 520 : Nat) : Int) + (82018566271749559408291738493232165393774400560182510012709301363209133040160536386837511199768500541202840899042717127246926785114610342825519 : Int) * ((55 * 2 ^ 440 : Nat) : Int)) * (((55 * 2 ^ 520 : Nat) : Int) : Int) = (20516903181912204478158126287442576871895674867137116340058416344757504906766594373837095936159803361179200781204536157888337909314575274851892953046773599257 : Int) * ((55 * 2 ^ 440 : Nat) : Int) * ((1 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge38 : ((q11EdgeS003G005082P01AtanDown * q11EdgeS003G005082P01AtanH0) + ((q11EdgeS003G005082P01AtanDown * q11EdgeS003G005082P01AtanP6) / (13 : Rat))) = N3.frac (20516903181912204478158126287442576871895674867137116340058416344757504906766594373837095936159803361179200781204536157888337909314575274851892953046773599257) (((55 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge28).trans (N3.add hInt34 hInt35 hInt36 hInt37)
  have hInt39 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((29992026997 : Int) * 1099511627776 - (119968107987 : Int) * 274877906944) * (1099511627776 : Int) = (1 : Int) * 274877906944 * 1099511627776 := rfl
  have hBridge43 : (q11EdgeS003G005082P01AtanUp - q11EdgeS003G005082P01AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (((55 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 55 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 54)
  have hInt45 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (((55 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 55 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 54)
  have hInt47 : ((20516903181912204478158126287442576871895674867137116340058416344757504906766594373837095936159803361179200781204536157888337909314575274851892953046773599257 : Int) * 1099511627776 + (1 : Int) * ((55 * 2 ^ 520 : Nat) : Int)) * (((55 * 2 ^ 520 : Nat) : Int) : Int) = (20516903182083900648425505860168564719534299013953289237904989758054758539545989819472183045266420196847692839618326639100015273573824913514253808738619558937 : Int) * ((55 * 2 ^ 520 : Nat) : Int) * 1099511627776 := rfl
  have hBridge48 : (((q11EdgeS003G005082P01AtanDown * q11EdgeS003G005082P01AtanH0) + ((q11EdgeS003G005082P01AtanDown * q11EdgeS003G005082P01AtanP6) / (13 : Rat))) + (q11EdgeS003G005082P01AtanUp - q11EdgeS003G005082P01AtanDown)) = N3.frac (20516903182083900648425505860168564719534299013953289237904989758054758539545989819472183045266420196847692839618326639100015273573824913514253808738619558937) (((55 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge38 hBridge43).trans (N3.add hInt44 hInt45 hInt46 hInt47)
  have hInt49 : (2 : Nat) * 6 + 1 = 13 := rfl
  have hBridge50 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt49
  have hBridge51 : q11EdgeS003G005082P01AtanSeries.lo = N3.frac (20516903181903182435868233835907664780661419328943801155996796268656106883616641369202678277157251234947226246145003845389443210430578112905530345909062792167) (((55 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_df678d88a8790a57
  have hBridge52 : q11EdgeS003G005082P01AtanSeries.hi = N3.frac (20516903182083900648425505860168564719534299013953289237904989758054758539545989819472183045266420196847692839618326639100015273573824913514253808738619558937) (((55 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_bef9c561361e3b26
  have hInt53 : (((55 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 55 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 54)
  have hInt54 : (((55 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 55 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 54)
  have hInt55 : (20516903181903182435868233835907664780661419328943801155996796268656106883616641369202678277157251234947226246145003845389443210430578112905530345909062792167 : Int) * ((55 * 2 ^ 520 : Nat) : Int) = (20516903181903182435868233835907664780661419328943801155996796268656106883616641369202678277157251234947226246145003845389443210430578112905530345909062792167 : Int) * ((55 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge56 : ((q11EdgeS003G005082P01AtanDown * q11EdgeS003G005082P01AtanH0) - ((q11EdgeS003G005082P01AtanDown * q11EdgeS003G005082P01AtanP6) / (13 : Rat))) = q11EdgeS003G005082P01AtanSeries.lo := by simpa only [hBridge33, hBridge51] using N3.eq hInt53 hInt54 hInt55
  have hInt57 : (((55 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 55 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 54)
  have hInt58 : (((55 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 55 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 54)
  have hInt59 : (20516903182083900648425505860168564719534299013953289237904989758054758539545989819472183045266420196847692839618326639100015273573824913514253808738619558937 : Int) * ((55 * 2 ^ 520 : Nat) : Int) = (20516903182083900648425505860168564719534299013953289237904989758054758539545989819472183045266420196847692839618326639100015273573824913514253808738619558937 : Int) * ((55 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge60 : (((q11EdgeS003G005082P01AtanDown * q11EdgeS003G005082P01AtanH0) + ((q11EdgeS003G005082P01AtanDown * q11EdgeS003G005082P01AtanP6) / (13 : Rat))) + (q11EdgeS003G005082P01AtanUp - q11EdgeS003G005082P01AtanDown)) = q11EdgeS003G005082P01AtanSeries.hi := by simpa only [hBridge48, hBridge52] using N3.eq hInt57 hInt58 hInt59
  simp only [q11QIFields082, q11AtserFinish082, abs_of_nonneg hBridge11, nAtan, hBridge50]
  exact ⟨hBridge56, hBridge60⟩
private theorem root158SharedFracBridge_718faf542382dc30 : q11EdgeS003G005082P01AtanShifted.lo = N3.frac (20516903181903182435868233835907664780661419328943801155996796268656106883616641369202678277157251234947226246145003845389443210430578112905530345909062792167) (((55 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS003G005082P01AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_8c7565a25241c535 : q11EdgeS003G005082P01AtanShifted.hi = N3.frac (20516903182083900648425505860168564719534299013953289237904989758054758539545989819472183045266420196847692839618326639100015273573824913514253808738619558937) (((55 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS003G005082P01AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G005082P01AtanShifted_exact : atanS q11EdgeS003G005082P01AtanReduced = q11EdgeS003G005082P01AtanShifted := by
  refine q11AtanS082_exact q11EdgeS003G005082P01AtanReduced q11EdgeS003G005082P01AtanRatio q11EdgeS003G005082P01AtanIndex q11EdgeS003G005082P01AtanSeries q11EdgeS003G005082P01AtanShifted
    q11EdgeS003G005082P01AtanIndex_exact q11EdgeS003G005082P01AtanRatio_exact q11EdgeS003G005082P01AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G005082P01AtanSeries.lo = N3.frac (20516903181903182435868233835907664780661419328943801155996796268656106883616641369202678277157251234947226246145003845389443210430578112905530345909062792167) (((55 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_df678d88a8790a57
  have hBridge5 : q11EdgeS003G005082P01AtanSeries.hi = N3.frac (20516903182083900648425505860168564719534299013953289237904989758054758539545989819472183045266420196847692839618326639100015273573824913514253808738619558937) (((55 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_bef9c561361e3b26
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (((55 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 55 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 54)
  have hInt8 : (((55 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 55 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 54)
  have hInt9 : ((0 : Int) * ((55 * 2 ^ 520 : Nat) : Int) + (20516903181903182435868233835907664780661419328943801155996796268656106883616641369202678277157251234947226246145003845389443210430578112905530345909062792167 : Int) * 1) * (((55 * 2 ^ 520 : Nat) : Int) : Int) = (20516903181903182435868233835907664780661419328943801155996796268656106883616641369202678277157251234947226246145003845389443210430578112905530345909062792167 : Int) * 1 * ((55 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge10 : ((0 : Rat) + q11EdgeS003G005082P01AtanSeries.lo) = N3.frac (20516903181903182435868233835907664780661419328943801155996796268656106883616641369202678277157251234947226246145003845389443210430578112905530345909062792167) (((55 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge4).trans (N3.add hInt6 hInt7 hInt8 hInt9)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((55 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 55 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 54)
  have hInt13 : (((55 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 55 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 54)
  have hInt14 : ((0 : Int) * ((55 * 2 ^ 520 : Nat) : Int) + (20516903182083900648425505860168564719534299013953289237904989758054758539545989819472183045266420196847692839618326639100015273573824913514253808738619558937 : Int) * 1) * (((55 * 2 ^ 520 : Nat) : Int) : Int) = (20516903182083900648425505860168564719534299013953289237904989758054758539545989819472183045266420196847692839618326639100015273573824913514253808738619558937 : Int) * 1 * ((55 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge15 : ((0 : Rat) + q11EdgeS003G005082P01AtanSeries.hi) = N3.frac (20516903182083900648425505860168564719534299013953289237904989758054758539545989819472183045266420196847692839618326639100015273573824913514253808738619558937) (((55 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge5).trans (N3.add hInt11 hInt12 hInt13 hInt14)
  have hBridge16 : q11EdgeS003G005082P01AtanShifted.lo = N3.frac (20516903181903182435868233835907664780661419328943801155996796268656106883616641369202678277157251234947226246145003845389443210430578112905530345909062792167) (((55 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_718faf542382dc30
  have hBridge17 : q11EdgeS003G005082P01AtanShifted.hi = N3.frac (20516903182083900648425505860168564719534299013953289237904989758054758539545989819472183045266420196847692839618326639100015273573824913514253808738619558937) (((55 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_8c7565a25241c535
  have hInt18 : (((55 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 55 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 54)
  have hInt19 : (((55 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 55 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 54)
  have hInt20 : (20516903181903182435868233835907664780661419328943801155996796268656106883616641369202678277157251234947226246145003845389443210430578112905530345909062792167 : Int) * ((55 * 2 ^ 520 : Nat) : Int) = (20516903181903182435868233835907664780661419328943801155996796268656106883616641369202678277157251234947226246145003845389443210430578112905530345909062792167 : Int) * ((55 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge21 : ((0 : Rat) + q11EdgeS003G005082P01AtanSeries.lo) = q11EdgeS003G005082P01AtanShifted.lo := by simpa only [hBridge10, hBridge16] using N3.eq hInt18 hInt19 hInt20
  have hInt22 : (((55 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 55 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 54)
  have hInt23 : (((55 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 55 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 54)
  have hInt24 : (20516903182083900648425505860168564719534299013953289237904989758054758539545989819472183045266420196847692839618326639100015273573824913514253808738619558937 : Int) * ((55 * 2 ^ 520 : Nat) : Int) = (20516903182083900648425505860168564719534299013953289237904989758054758539545989819472183045266420196847692839618326639100015273573824913514253808738619558937 : Int) * ((55 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge25 : ((0 : Rat) + q11EdgeS003G005082P01AtanSeries.hi) = q11EdgeS003G005082P01AtanShifted.hi := by simpa only [hBridge15, hBridge17] using N3.eq hInt22 hInt23 hInt24
  simp only [q11QIFields082, q11EdgeS003G005082P01AtanIndex, atTab, add, pt]
  exact ⟨hBridge21, hBridge25⟩
private theorem root158SharedFracBridge_292f683138339319 : q11EdgeS003G005082P01AtanPositive.lo = N3.frac (5264684065014049116825687520695497142955555957300167394360767168827169015597379811108988527572323787570591833636940350510875356980256901848571054896575965414002653313627403) (((1049041748046875 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS003G005082P01AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_21d3632bee0c58b2 : q11EdgeS003G005082P01AtanPositive.hi = N3.frac (5264684065017496043200145484687212741532729019527095717139139758761868191426715732890671819118694230324713967732404538037958759727593774303954884703466792693937134531775221) (((1049041748046875 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS003G005082P01AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G005082P01AtanPositive_exact : atanP q11EdgeS003G005082P01AtanMagnitude = q11EdgeS003G005082P01AtanPositive := by
  refine q11AtanP082_exact q11EdgeS003G005082P01AtanMagnitude q11EdgeS003G005082P01AtanReduced q11EdgeS003G005082P01AtanShifted q11EdgeS003G005082P01AtanPositive
    q11EdgeS003G005082P01AtanReduced_exact q11EdgeS003G005082P01AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G005082P01AtanMagnitude = N3.frac (7237512713329547401) (789687607500000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (789687607500000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 789687607499999999 rfl
  have hInt7 : (1 : Int) * 789687607500000000 < (7237512713329547401 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 6447825105829547400 rfl
  have hBridge8 : (1 : Rat) < q11EdgeS003G005082P01AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS003G005082P01AtanShifted.lo = N3.frac (20516903181903182435868233835907664780661419328943801155996796268656106883616641369202678277157251234947226246145003845389443210430578112905530345909062792167) (((55 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_718faf542382dc30
  have hBridge24 : q11EdgeS003G005082P01AtanShifted.hi = N3.frac (20516903182083900648425505860168564719534299013953289237904989758054758539545989819472183045266420196847692839618326639100015273573824913514253808738619558937) (((55 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_8c7565a25241c535
  have hInt25 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (((55 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 55 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 54)
  have hInt32 : (((1049041748046875 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1049041748046875 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1049041748046874)
  have hInt33 : ((157079632679489661923 : Int) * ((55 * 2 ^ 520 : Nat) : Int) - (20516903182083900648425505860168564719534299013953289237904989758054758539545989819472183045266420196847692839618326639100015273573824913514253808738619558937 : Int) * 100000000000000000000) * (((1049041748046875 * 2 ^ 520 : Nat) : Int) : Int) = (5264684065014049116825687520695497142955555957300167394360767168827169015597379811108988527572323787570591833636940350510875356980256901848571054896575965414002653313627403 : Int) * 100000000000000000000 * ((55 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS003G005082P01AtanShifted.hi) = N3.frac (5264684065014049116825687520695497142955555957300167394360767168827169015597379811108988527572323787570591833636940350510875356980256901848571054896575965414002653313627403) (((1049041748046875 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (((55 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 55 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 54)
  have hInt42 : (((1049041748046875 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1049041748046875 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1049041748046874)
  have hInt43 : ((314159265358979323847 : Int) * ((55 * 2 ^ 520 : Nat) : Int) - (20516903181903182435868233835907664780661419328943801155996796268656106883616641369202678277157251234947226246145003845389443210430578112905530345909062792167 : Int) * 200000000000000000000) * (((1049041748046875 * 2 ^ 520 : Nat) : Int) : Int) = (5264684065017496043200145484687212741532729019527095717139139758761868191426715732890671819118694230324713967732404538037958759727593774303954884703466792693937134531775221 : Int) * 200000000000000000000 * ((55 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS003G005082P01AtanShifted.lo) = N3.frac (5264684065017496043200145484687212741532729019527095717139139758761868191426715732890671819118694230324713967732404538037958759727593774303954884703466792693937134531775221) (((1049041748046875 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS003G005082P01AtanPositive.lo = N3.frac (5264684065014049116825687520695497142955555957300167394360767168827169015597379811108988527572323787570591833636940350510875356980256901848571054896575965414002653313627403) (((1049041748046875 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_292f683138339319
  have hBridge46 : q11EdgeS003G005082P01AtanPositive.hi = N3.frac (5264684065017496043200145484687212741532729019527095717139139758761868191426715732890671819118694230324713967732404538037958759727593774303954884703466792693937134531775221) (((1049041748046875 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_21d3632bee0c58b2
  have hInt47 : (((1049041748046875 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1049041748046875 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1049041748046874)
  have hInt48 : (((1049041748046875 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1049041748046875 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1049041748046874)
  have hInt49 : (5264684065014049116825687520695497142955555957300167394360767168827169015597379811108988527572323787570591833636940350510875356980256901848571054896575965414002653313627403 : Int) * ((1049041748046875 * 2 ^ 520 : Nat) : Int) = (5264684065014049116825687520695497142955555957300167394360767168827169015597379811108988527572323787570591833636940350510875356980256901848571054896575965414002653313627403 : Int) * ((1049041748046875 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS003G005082P01AtanShifted.hi) = q11EdgeS003G005082P01AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((1049041748046875 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1049041748046875 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1049041748046874)
  have hInt52 : (((1049041748046875 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1049041748046875 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1049041748046874)
  have hInt53 : (5264684065017496043200145484687212741532729019527095717139139758761868191426715732890671819118694230324713967732404538037958759727593774303954884703466792693937134531775221 : Int) * ((1049041748046875 * 2 ^ 520 : Nat) : Int) = (5264684065017496043200145484687212741532729019527095717139139758761868191426715732890671819118694230324713967732404538037958759727593774303954884703466792693937134531775221 : Int) * ((1049041748046875 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS003G005082P01AtanShifted.lo) = q11EdgeS003G005082P01AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS003G005082P01AtanValue_exact : atanI q11EdgeS003G005082P01AtanArgument = q11EdgeS003G005082P01AtanValue := by
  refine q11AtanI082_exact q11EdgeS003G005082P01AtanArgument q11EdgeS003G005082P01AtanMagnitude q11EdgeS003G005082P01AtanPositive q11EdgeS003G005082P01AtanValue
    q11EdgeS003G005082P01AtanMagnitude_exact q11EdgeS003G005082P01AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G005082P01AtanArgument = N3.frac (7237512713329547401) (789687607500000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (789687607500000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 789687607499999999 rfl
  have hInt7 : (0 : Int) * 789687607500000000 ≤ (7237512713329547401 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 7237512713329547401 rfl
  have hBridge8 : (0 : Rat) ≤ q11EdgeS003G005082P01AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS003G005082P01AtanPositive.lo = N3.frac (5264684065014049116825687520695497142955555957300167394360767168827169015597379811108988527572323787570591833636940350510875356980256901848571054896575965414002653313627403) (((1049041748046875 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_292f683138339319
  have hBridge10 : q11EdgeS003G005082P01AtanPositive.hi = N3.frac (5264684065017496043200145484687212741532729019527095717139139758761868191426715732890671819118694230324713967732404538037958759727593774303954884703466792693937134531775221) (((1049041748046875 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_21d3632bee0c58b2
  have hInt11 : 0 < ((1049041748046875 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 1049041748046875 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1049041748046874)
  have hInt12 : (1607613422465 : Int) * ((1049041748046875 * 2 ^ 520 : Nat) : Int) ≤ (5264684065014049116825687520695497142955555957300167394360767168827169015597379811108988527572323787570591833636940350510875356980256901848571054896575965414002653313627403 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 2791923336628928401114082504079450388138355312021980071700069223406998522529640831429539560468103262172412770921758551891734902056492481158174774083711088449466115689545728 rfl
  have hInt13 : (5264684065014049116825687520695497142955555957300167394360767168827169015597379811108988527572323787570591833636940350510875356980256901848571054896575965414002653313627403 : Int) * 1099511627776 < ((1607613422465 : Int)+1) * ((1049041748046875 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 808806332056827655900426162430908679299950938625391196731551281498748653515501178942057541090391310693562581618557526218404080143981451200486606264602511550533884310454271 rfl
  have hBridge14 : (rdn q11EdgeS003G005082P01AtanPositive.lo) = N3.frac (1607613422465) 1099511627776 := root129_rdn_cert (1607613422465 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((1049041748046875 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 1049041748046875 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1049041748046874)
  have hInt16 : ((1607613422467 : Int)-1) * ((1049041748046875 * 2 ^ 520 : Nat) : Int) < (5264684065017496043200145484687212741532729019527095717139139758761868191426715732890671819118694230324713967732404538037958759727593774303954884703466792693937134531775221 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 2981129296747474442317586208006834526288548739900594050590493079500025477772508810509288156188260882521215624598230714218951002299991194642994637819425355245272836652138495 rfl
  have hInt17 : (5264684065017496043200145484687212741532729019527095717139139758761868191426715732890671819118694230324713967732404538037958759727593774303954884703466792693937134531775221 : Int) * 1099511627776 ≤ (1607613422467 : Int) * ((1049041748046875 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 619600371938281614696922458503524541149757510746777217841127425405721698272633199862308945370233690344759727942085363891187979900482737715666742528888244754727163347861504 rfl
  have hBridge18 : (rup q11EdgeS003G005082P01AtanPositive.hi) = N3.frac (1607613422467) 1099511627776 := root129_rup_cert (1607613422467 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS003G005082P01AtanValue.lo = N3.frac (1607613422465) (1099511627776) := rfl
  have hBridge20 : q11EdgeS003G005082P01AtanValue.hi = N3.frac (1607613422467) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1607613422465 : Int) * 1099511627776 = (1607613422465 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn q11EdgeS003G005082P01AtanPositive.lo) = q11EdgeS003G005082P01AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1607613422467 : Int) * 1099511627776 = (1607613422467 : Int) * 1099511627776 := rfl
  have hBridge28 : (rup q11EdgeS003G005082P01AtanPositive.hi) = q11EdgeS003G005082P01AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS003G005082P01 : EV := ⟨⟨((-18973970569 : Rat) / 68719476736), ((-75895882275 : Rat) / 274877906944)⟩, ⟨((1545802286049 : Rat) / 2199023255552), ((1545802286051 : Rat) / 2199023255552)⟩, ⟨((1607613422465 : Rat) / 1099511627776), ((1607613422467 : Rat) / 1099511627776)⟩⟩
theorem q11EdgeS003G005082P01AtU_exact : edge q11EdgeS003G005082P01U q11EdgeS003G005082Y = q11EdgeS003G005082P01 := by
  refine q11Edge082_exact q11EdgeS003G005082P01U q11EdgeS003G005082Y q11EdgeS003G005082P01LogArgument q11EdgeS003G005082P01AtanArgument q11EdgeS003G005082P01LogValue q11EdgeS003G005082P01AtanValue q11EdgeS003G005082P01
    q11EdgeS003G005082P01LogArgument_exact q11EdgeS003G005082P01AtanArgument_exact q11EdgeS003G005082P01LogValue_exact q11EdgeS003G005082P01AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G005082P01U = N3.frac (50662588993306831807) (25233075031784402500) := rfl
  have hBridge5 : q11EdgeS003G005082Y = N3.frac (2211125301000000) (10093230012713761) := rfl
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
  have hInt17 : 0 < (25233075031784402500 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 25233075031784402499 rfl
  have hInt18 : (0 : Int) * 25233075031784402500 ≤ (50662588993306831807 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 50662588993306831807 rfl
  have hBridge19 : (0 : Rat) ≤ q11EdgeS003G005082P01U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt21 : 0 < (10093230012713761 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 10093230012713760 rfl
  have hInt22 : (0 : Int) * 10093230012713761 ≤ (2211125301000000 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2211125301000000 rfl
  have hBridge23 : (0 : Rat) ≤ q11EdgeS003G005082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS003G005082P01LogValue.lo = N3.frac (1545802286049) (1099511627776) := rfl
  have hBridge25 : q11EdgeS003G005082P01LogValue.hi = N3.frac (1545802286051) (1099511627776) := rfl
  have hInt26 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) * (1545802286049 : Int) * (2199023255552 : Int) = (1545802286049 : Int) * 2 * 1099511627776 := rfl
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS003G005082P01LogValue.lo) = N3.frac (1545802286049) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1 : Int) * (1545802286051 : Int) * (2199023255552 : Int) = (1545802286051 : Int) * 2 * 1099511627776 := rfl
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS003G005082P01LogValue.hi) = N3.frac (1545802286051) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS003G005082P01AtanValue.lo = N3.frac (1607613422465) (1099511627776) := rfl
  have hBridge37 : q11EdgeS003G005082P01AtanValue.hi = N3.frac (1607613422467) (1099511627776) := rfl
  have hInt38 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : ((1545802286049 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (-653220969503 : Int) * 2199023255552 * 1 := rfl
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G005082P01LogValue.lo) - (1 : Rat)) = N3.frac (-653220969503) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (25233075031784402500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt44 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (55488118803982422661325127680000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (50662588993306831807 : Int) * (-653220969503 : Int) * (55488118803982422661325127680000 : Int) = (-33093865499739905450921897381921 : Int) * 25233075031784402500 * 2199023255552 := rfl
  have hBridge47 : (q11EdgeS003G005082P01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G005082P01LogValue.lo) - (1 : Rat))) = N3.frac (-33093865499739905450921897381921) (55488118803982422661325127680000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (10093230012713761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt50 : (173400371262445070816641024 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (2211125301000000 : Int) * (1607613422465 : Int) * (173400371262445070816641024 : Int) = (55541167384993176358828125 : Int) * 10093230012713761 * 1099511627776 := rfl
  have hBridge52 : (q11EdgeS003G005082Y * q11EdgeS003G005082P01AtanValue.lo) = N3.frac (55541167384993176358828125) (173400371262445070816641024) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (55488118803982422661325127680000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (173400371262445070816641024 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt55 : (55488118803982422661325127680000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt56 : ((-33093865499739905450921897381921 : Int) * 173400371262445070816641024 + (55541167384993176358828125 : Int) * 55488118803982422661325127680000) * (55488118803982422661325127680000 : Int) = (-15320691936542089016096897381921 : Int) * 55488118803982422661325127680000 * 173400371262445070816641024 := rfl
  have hBridge57 : ((q11EdgeS003G005082P01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G005082P01LogValue.lo) - (1 : Rat))) + (q11EdgeS003G005082Y * q11EdgeS003G005082P01AtanValue.lo)) = N3.frac (-15320691936542089016096897381921) (55488118803982422661325127680000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt59 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt60 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt61 : ((1545802286051 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (-653220969501 : Int) * 2199023255552 * 1 := rfl
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G005082P01LogValue.hi) - (1 : Rat)) = N3.frac (-653220969501) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (25233075031784402500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt64 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt65 : (55488118803982422661325127680000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt66 : (50662588993306831807 : Int) * (-653220969501 : Int) * (55488118803982422661325127680000 : Int) = (-33093865499638580272935283718307 : Int) * 25233075031784402500 * 2199023255552 := rfl
  have hBridge67 : (q11EdgeS003G005082P01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G005082P01LogValue.hi) - (1 : Rat))) = N3.frac (-33093865499638580272935283718307) (55488118803982422661325127680000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (10093230012713761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : (173400371262445070816641024 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt71 : (2211125301000000 : Int) * (1607613422467 : Int) * (173400371262445070816641024 : Int) = (55541167385062274024484375 : Int) * 10093230012713761 * 1099511627776 := rfl
  have hBridge72 : (q11EdgeS003G005082Y * q11EdgeS003G005082P01AtanValue.hi) = N3.frac (55541167385062274024484375) (173400371262445070816641024) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (55488118803982422661325127680000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (173400371262445070816641024 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (55488118803982422661325127680000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : ((-33093865499638580272935283718307 : Int) * 173400371262445070816641024 + (55541167385062274024484375 : Int) * 55488118803982422661325127680000) * (55488118803982422661325127680000 : Int) = (-15320691936418652585100283718307 : Int) * 55488118803982422661325127680000 * 173400371262445070816641024 := rfl
  have hBridge77 : ((q11EdgeS003G005082P01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G005082P01LogValue.hi) - (1 : Rat))) + (q11EdgeS003G005082Y * q11EdgeS003G005082P01AtanValue.hi)) = N3.frac (-15320691936418652585100283718307) (55488118803982422661325127680000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (55488118803982422661325127680000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt79 : (-303583529104 : Int) * 55488118803982422661325127680000 ≤ (-15320691936542089016096897381921 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 52977490284636127708604534882304 rfl
  have hInt80 : (-15320691936542089016096897381921 : Int) * 1099511627776 < ((-303583529104 : Int)+1) * 55488118803982422661325127680000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2510628519346294952720592797695 rfl
  have hBridge81 : (rdn ((q11EdgeS003G005082P01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G005082P01LogValue.lo) - (1 : Rat))) + (q11EdgeS003G005082Y * q11EdgeS003G005082P01AtanValue.lo))) = N3.frac (-303583529104) 1099511627776 := root129_rdn_cert (-303583529104 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (55488118803982422661325127680000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt83 : ((-303583529100 : Int)-1) * 55488118803982422661325127680000 < (-15320691936418652585100283718307 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 22232925044635450948661194784767 rfl
  have hInt84 : (-15320691936418652585100283718307 : Int) * 1099511627776 ≤ (-303583529100 : Int) * 55488118803982422661325127680000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 33255193759346971712663932895232 rfl
  have hBridge85 : (rup ((q11EdgeS003G005082P01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G005082P01LogValue.hi) - (1 : Rat))) + (q11EdgeS003G005082Y * q11EdgeS003G005082P01AtanValue.hi))) = N3.frac (-303583529100) 1099511627776 := root129_rup_cert (-303583529100 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS003G005082P01.g.lo = N3.frac (-18973970569) (68719476736) := rfl
  have hInt87 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (-303583529104 : Int) * 68719476736 = (-18973970569 : Int) * 1099511627776 := rfl
  have hBridge90 : (rdn ((q11EdgeS003G005082P01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G005082P01LogValue.lo) - (1 : Rat))) + (q11EdgeS003G005082Y * q11EdgeS003G005082P01AtanValue.lo))) = q11EdgeS003G005082P01.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS003G005082P01.g.hi = N3.frac (-75895882275) (274877906944) := rfl
  have hInt92 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (-303583529100 : Int) * 274877906944 = (-75895882275 : Int) * 1099511627776 := rfl
  have hBridge95 : (rup ((q11EdgeS003G005082P01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G005082P01LogValue.hi) - (1 : Rat))) + (q11EdgeS003G005082Y * q11EdgeS003G005082P01AtanValue.hi))) = q11EdgeS003G005082P01.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS003G005082P01.l.lo = N3.frac (1545802286049) (2199023255552) := rfl
  have hInt97 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (1545802286049 : Int) * 2199023255552 = (1545802286049 : Int) * 2199023255552 := rfl
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS003G005082P01LogValue.lo) = q11EdgeS003G005082P01.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS003G005082P01.l.hi = N3.frac (1545802286051) (2199023255552) := rfl
  have hInt102 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (1545802286051 : Int) * 2199023255552 = (1545802286051 : Int) * 2199023255552 := rfl
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS003G005082P01LogValue.hi) = q11EdgeS003G005082P01.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS003G005082P01.a.lo = N3.frac (1607613422465) (1099511627776) := rfl
  have hInt107 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (1607613422465 : Int) * 1099511627776 = (1607613422465 : Int) * 1099511627776 := rfl
  have hBridge110 : q11EdgeS003G005082P01AtanValue.lo = q11EdgeS003G005082P01.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS003G005082P01.a.hi = N3.frac (1607613422467) (1099511627776) := rfl
  have hInt112 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt113 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt114 : (1607613422467 : Int) * 1099511627776 = (1607613422467 : Int) * 1099511627776 := rfl
  have hBridge115 : q11EdgeS003G005082P01AtanValue.hi = q11EdgeS003G005082P01.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS003G005082P01_exact : edge (q11EdgeS003G005082X - pinnedEdge 1) q11EdgeS003G005082Y = q11EdgeS003G005082P01 := by
  rw [q11EdgeS003G005082P01U_exact]
  exact q11EdgeS003G005082P01AtU_exact

end Li2Lean.P0.Q11Data
end
