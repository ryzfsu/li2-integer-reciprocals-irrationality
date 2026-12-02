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
def q11EdgeS003G005082P05U : Rat := ((38046051477414630557 : Rat) / 25233075031784402500)
def q11EdgeS003G005082P05LogArgument : Rat := ((1478058752376598621316540283876798130249 : Rat) / 636708075559661425235623242282006250000)
def q11EdgeS003G005082P05AtanArgument : Rat := ((38046051477414630557 : Rat) / 5527813252500000000)
theorem q11EdgeS003G005082P05U_exact : q11EdgeS003G005082X - pinnedEdge 5 = q11EdgeS003G005082P05U := by
  have hBridge1 : q11EdgeS003G005082X = N3.frac (120249984260451965489) (50466150063568805000) := rfl
  have hBridge2 : pinnedEdge 5 = N3.frac (28) (32) := by simp only [pinnedEdge, pinnedEdge32Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (50466150063568805000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (32 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (25233075031784402500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((120249984260451965489 : Int) * 32 - (28 : Int) * 50466150063568805000) * (25233075031784402500 : Int) = (38046051477414630557 : Int) * 50466150063568805000 * 32 := rfl
  have hBridge7 : (q11EdgeS003G005082X - pinnedEdge 5) = N3.frac (38046051477414630557) (25233075031784402500) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS003G005082P05U = N3.frac (38046051477414630557) (25233075031784402500) := rfl
  have hInt9 : (25233075031784402500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (25233075031784402500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (38046051477414630557 : Int) * 25233075031784402500 = (38046051477414630557 : Int) * 25233075031784402500 := rfl
  have hBridge12 : (q11EdgeS003G005082X - pinnedEdge 5) = q11EdgeS003G005082P05U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS003G005082P05LogArgument_exact : q11EdgeS003G005082P05U ^ 2 + q11EdgeS003G005082Y ^ 2 = q11EdgeS003G005082P05LogArgument := by
  have hBridge1 : q11EdgeS003G005082P05U = N3.frac (38046051477414630557) (25233075031784402500) := rfl
  have hInt2 : (25233075031784402500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (25233075031784402500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (636708075559661425235623242282006250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (38046051477414630557 : Int) * (38046051477414630557 : Int) * (636708075559661425235623242282006250000 : Int) = (1447502033022083992560290283876798130249 : Int) * 25233075031784402500 * 25233075031784402500 := rfl
  have hBridge6 : (q11EdgeS003G005082P05U * q11EdgeS003G005082P05U) = N3.frac (1447502033022083992560290283876798130249) (636708075559661425235623242282006250000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G005082P05U ^ 2) = (q11EdgeS003G005082P05U * q11EdgeS003G005082P05U) := pow_two q11EdgeS003G005082P05U
  have hBridge8 : (q11EdgeS003G005082P05U ^ 2) = N3.frac (1447502033022083992560290283876798130249) (636708075559661425235623242282006250000) := hBridge7.trans hBridge6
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
  have hInt20 : ((1447502033022083992560290283876798130249 : Int) * 101873292089545828037699718765121 + (4889075096722340601000000000000 : Int) * 636708075559661425235623242282006250000) * (636708075559661425235623242282006250000 : Int) = (1478058752376598621316540283876798130249 : Int) * 636708075559661425235623242282006250000 * 101873292089545828037699718765121 := rfl
  have hBridge21 : ((q11EdgeS003G005082P05U ^ 2) + (q11EdgeS003G005082Y ^ 2)) = N3.frac (1478058752376598621316540283876798130249) (636708075559661425235623242282006250000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS003G005082P05LogArgument = N3.frac (1478058752376598621316540283876798130249) (636708075559661425235623242282006250000) := rfl
  have hInt23 : (636708075559661425235623242282006250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (636708075559661425235623242282006250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1478058752376598621316540283876798130249 : Int) * 636708075559661425235623242282006250000 = (1478058752376598621316540283876798130249 : Int) * 636708075559661425235623242282006250000 := rfl
  have hBridge26 : ((q11EdgeS003G005082P05U ^ 2) + (q11EdgeS003G005082Y ^ 2)) = q11EdgeS003G005082P05LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS003G005082P05AtanArgument_exact : q11EdgeS003G005082P05U / q11EdgeS003G005082Y = q11EdgeS003G005082P05AtanArgument := by
  have hBridge1 : q11EdgeS003G005082P05U = N3.frac (38046051477414630557) (25233075031784402500) := rfl
  have hBridge2 : q11EdgeS003G005082Y = N3.frac (2211125301000000) (10093230012713761) := rfl
  have hInt3 : (25233075031784402500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (10093230012713761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (5527813252500000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (2211125301000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (38046051477414630557 : Int) * 10093230012713761 * (5527813252500000000 : Int) = (38046051477414630557 : Int) * 25233075031784402500 * (2211125301000000 : Int) := rfl
  have hBridge8 : (q11EdgeS003G005082P05U / q11EdgeS003G005082Y) = N3.frac (38046051477414630557) (5527813252500000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS003G005082P05AtanArgument = N3.frac (38046051477414630557) (5527813252500000000) := rfl
  have hInt10 : (5527813252500000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (5527813252500000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (38046051477414630557 : Int) * 5527813252500000000 = (38046051477414630557 : Int) * 5527813252500000000 := rfl
  have hBridge13 : (q11EdgeS003G005082P05U / q11EdgeS003G005082Y) = q11EdgeS003G005082P05AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS003G005082P05LogK : Int := 1
def q11EdgeS003G005082P05LogDown : Rat := ((1276207140411 : Rat) / 1099511627776)
def q11EdgeS003G005082P05LogUp : Rat := ((319051785103 : Rat) / 274877906944)
def q11EdgeS003G005082P05LogY : Rat := ((176695512635 : Rat) / 2375718768187)
theorem q11EdgeS003G005082P05LogK_exact : logRed q11EdgeS003G005082P05LogArgument = q11EdgeS003G005082P05LogK := by
  have hBridge1 : q11EdgeS003G005082P05LogArgument = N3.frac (1478058752376598621316540283876798130249) (636708075559661425235623242282006250000) := rfl
  have hInt2 : (636708075559661425235623242282006250000 : Nat) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.natNe0 _ rfl
  have hInt3 : (43382805272178832139672931893733682249 : Int) * 1478058752376598621316540283876798130249 + (-100709159340928003711125700294712142573 : Int) * 636708075559661425235623242282006250000 = 1 := rfl
  have hBridge4 : q11EdgeS003G005082P05LogArgument.num = (1478058752376598621316540283876798130249 : Int) ∧ q11EdgeS003G005082P05LogArgument.den = (636708075559661425235623242282006250000 : Nat) := N3.canonical hInt2 (43382805272178832139672931893733682249) (-100709159340928003711125700294712142573) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 130 ≤ 1478058752376598621316540283876798130249 := Nat.le_of_ble_eq_true rfl
  have hInt6 : (1478058752376598621316540283876798130249 : Nat) < 2 ^ (130 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge7 : Nat.log2 1478058752376598621316540283876798130249 = 130 := N3.log2 hInt5 hInt6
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
  have hInt21 : (1478058752376598621316540283876798130249 : Int) * 1 * (2546832302238645700942492969128025000000 : Int) = (1478058752376598621316540283876798130249 : Int) * 636708075559661425235623242282006250000 * (4 : Int) := rfl
  have hBridge22 : (q11EdgeS003G005082P05LogArgument / pow2z (2 : Int)) = N3.frac (1478058752376598621316540283876798130249) (2546832302238645700942492969128025000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt41 : (1478058752376598621316540283876798130249 : Int) * 3 ≤ (4 : Int) * 2546832302238645700942492969128025000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 5753152951824786939820351024881705609253 rfl
  have hBridge42 : (q11EdgeS003G005082P05LogArgument / pow2z (2 : Int)) ≤ ((4 : Rat) / (3 : Rat)) := by simpa only [hBridge22, hBridge30] using N3.le hInt39 hInt40 hInt41
  have hInt43 : 0 < (2546832302238645700942492969128025000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2546832302238645700942492969128024999999 rfl
  have hInt44 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt45 : (1478058752376598621316540283876798130249 : Int) * 3 < (2 : Int) * 2546832302238645700942492969128025000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 659488347347495537935365086625655609252 rfl
  have hBridge46 : (q11EdgeS003G005082P05LogArgument / pow2z (2 : Int)) < ((2 : Rat) / (3 : Rat)) := by simpa only [hBridge22, hBridge38] using N3.lt hInt43 hInt44 hInt45
  have hInt47 : (130 : Int) - 128 = 2 := rfl
  have he : (Nat.log2 q11EdgeS003G005082P05LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS003G005082P05LogArgument.den : Int) = 2 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 1478058752376598621316540283876798130249 : Int) - (Nat.log2 636708075559661425235623242282006250000 : Int)) = 2
    rw [hBridge7, hBridge10]
    exact hInt47
  exact root129_logRed_lower q11EdgeS003G005082P05LogArgument 2 he hBridge42 hBridge46
theorem q11EdgeS003G005082P05LogDown_exact : rdn (q11EdgeS003G005082P05LogArgument / pow2z q11EdgeS003G005082P05LogK) = q11EdgeS003G005082P05LogDown := by
  have hBridge1 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt2 : 0 ≤ (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1 rfl
  have hInt3 : ((2 : Int) ^ 1) = 2 := rfl
  have hBridge4 : pow2z (1 : Int) = (2 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (1 : Int) = (2 : Rat) := hBridge4
  have hBridge6 : pow2z (1 : Int) = N3.frac (2) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS003G005082P05LogK = pow2z (1 : Int) := by simp only [q11EdgeS003G005082P05LogK]
  have hBridge8 : pow2z q11EdgeS003G005082P05LogK = N3.frac (2) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G005082P05LogArgument = N3.frac (1478058752376598621316540283876798130249) (636708075559661425235623242282006250000) := rfl
  have hInt10 : (636708075559661425235623242282006250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1273416151119322850471246484564012500000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1478058752376598621316540283876798130249 : Int) * 1 * (1273416151119322850471246484564012500000 : Int) = (1478058752376598621316540283876798130249 : Int) * 636708075559661425235623242282006250000 * (2 : Int) := rfl
  have hBridge15 : (q11EdgeS003G005082P05LogArgument / pow2z q11EdgeS003G005082P05LogK) = N3.frac (1478058752376598621316540283876798130249) (1273416151119322850471246484564012500000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (1273416151119322850471246484564012500000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : (1276207140411 : Int) * 1273416151119322850471246484564012500000 ≤ (1478058752376598621316540283876798130249 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 984806847347799833880595323972116696224 rfl
  have hInt18 : (1478058752376598621316540283876798130249 : Int) * 1099511627776 < ((1276207140411 : Int)+1) * 1273416151119322850471246484564012500000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 288609303771523016590651160591895803775 rfl
  have hBridge19 : (rdn (q11EdgeS003G005082P05LogArgument / pow2z q11EdgeS003G005082P05LogK)) = N3.frac (1276207140411) 1099511627776 := root129_rdn_cert (1276207140411 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS003G005082P05LogDown = N3.frac (1276207140411) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1276207140411 : Int) * 1099511627776 = (1276207140411 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn (q11EdgeS003G005082P05LogArgument / pow2z q11EdgeS003G005082P05LogK)) = q11EdgeS003G005082P05LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS003G005082P05LogUp_exact : rup (q11EdgeS003G005082P05LogArgument / pow2z q11EdgeS003G005082P05LogK) = q11EdgeS003G005082P05LogUp := by
  have hBridge1 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt2 : 0 ≤ (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1 rfl
  have hInt3 : ((2 : Int) ^ 1) = 2 := rfl
  have hBridge4 : pow2z (1 : Int) = (2 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (1 : Int) = (2 : Rat) := hBridge4
  have hBridge6 : pow2z (1 : Int) = N3.frac (2) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS003G005082P05LogK = pow2z (1 : Int) := by simp only [q11EdgeS003G005082P05LogK]
  have hBridge8 : pow2z q11EdgeS003G005082P05LogK = N3.frac (2) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G005082P05LogArgument = N3.frac (1478058752376598621316540283876798130249) (636708075559661425235623242282006250000) := rfl
  have hInt10 : (636708075559661425235623242282006250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1273416151119322850471246484564012500000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1478058752376598621316540283876798130249 : Int) * 1 * (1273416151119322850471246484564012500000 : Int) = (1478058752376598621316540283876798130249 : Int) * 636708075559661425235623242282006250000 * (2 : Int) := rfl
  have hBridge15 : (q11EdgeS003G005082P05LogArgument / pow2z q11EdgeS003G005082P05LogK) = N3.frac (1478058752376598621316540283876798130249) (1273416151119322850471246484564012500000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (1273416151119322850471246484564012500000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : ((1276207140412 : Int)-1) * 1273416151119322850471246484564012500000 < (1478058752376598621316540283876798130249 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 984806847347799833880595323972116696223 rfl
  have hInt18 : (1478058752376598621316540283876798130249 : Int) * 1099511627776 ≤ (1276207140412 : Int) * 1273416151119322850471246484564012500000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 288609303771523016590651160591895803776 rfl
  have hBridge19 : (rup (q11EdgeS003G005082P05LogArgument / pow2z q11EdgeS003G005082P05LogK)) = N3.frac (1276207140412) 1099511627776 := root129_rup_cert (1276207140412 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS003G005082P05LogUp = N3.frac (319051785103) (274877906944) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1276207140412 : Int) * 274877906944 = (319051785103 : Int) * 1099511627776 := rfl
  have hBridge24 : (rup (q11EdgeS003G005082P05LogArgument / pow2z q11EdgeS003G005082P05LogK)) = q11EdgeS003G005082P05LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS003G005082P05LogY_exact : logCoordinate q11EdgeS003G005082P05LogDown = q11EdgeS003G005082P05LogY := by
  have hBridge1 : q11EdgeS003G005082P05LogDown = N3.frac (1276207140411) (1099511627776) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((1276207140411 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (176695512635 : Int) * 1099511627776 * 1 := rfl
  have hBridge7 : (q11EdgeS003G005082P05LogDown - (1 : Rat)) = N3.frac (176695512635) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : ((1276207140411 : Int) * 1 + (1 : Int) * 1099511627776) * (1099511627776 : Int) = (2375718768187 : Int) * 1099511627776 * 1 := rfl
  have hBridge13 : (q11EdgeS003G005082P05LogDown + (1 : Rat)) = N3.frac (2375718768187) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (2375718768187 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (2375718768187 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (176695512635 : Int) * 1099511627776 * (2375718768187 : Int) = (176695512635 : Int) * 1099511627776 * (2375718768187 : Int) := rfl
  have hBridge19 : ((q11EdgeS003G005082P05LogDown - (1 : Rat)) / (q11EdgeS003G005082P05LogDown + (1 : Rat))) = N3.frac (176695512635) (2375718768187) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS003G005082P05LogDown = ((q11EdgeS003G005082P05LogDown - (1 : Rat)) / (q11EdgeS003G005082P05LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS003G005082P05LogDown = N3.frac (176695512635) (2375718768187) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS003G005082P05LogY = N3.frac (176695512635) (2375718768187) := rfl
  have hInt23 : (2375718768187 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (2375718768187 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (176695512635 : Int) * 2375718768187 = (176695512635 : Int) * 2375718768187 := rfl
  have hBridge26 : logCoordinate q11EdgeS003G005082P05LogDown = q11EdgeS003G005082P05LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS003G005082P05LogH0 : Rat := ((3976365040961683183162891416849540333116662597652917427314328075507725163769216461174881204151150138082533243440989197336274332 : Rat) / 3969022134368613379843394102026480158551259781800962814351344900786638993713318914709315820988182418583508943143753569555753357)
def q11EdgeS003G005082P05LogH1 : Rat := ((235188977035635596631140121165659766762935474814261158473520259898627603218012584713702918100816495591 : Rat) / 703223642919912128147041753613554851591690454811304710314642856956620836272252126797124462015551916053)
def q11EdgeS003G005082P05LogH2 : Rat := ((125090236092408701065919613734743975121149719203895731460809438106822717231712 : Rat) / 622979004928401842570423185722489728189131646867851939117315123798377898639185)
def q11EdgeS003G005082P05LogH3 : Rat := ((3167293100846241472656933604585157839485670831885439 : Rat) / 22075642335920807919495857514978787196835134667743973)
def q11EdgeS003G005082P05LogH4 : Rat := ((62365428058343632077725684 : Rat) / 558759926886079707683429931)
def q11EdgeS003G005082P05LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS003G005082P05LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS003G005082P05LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS003G005082P05LogP1 : Rat := ((31221304185345444643225 : Rat) / 5644039665515956643266969)
def q11EdgeS003G005082P05LogP2 : Rat := ((974769835033868978795532380794782847538400625 : Rat) / 31855183745917471745304267698382088307121406446961)
def q11EdgeS003G005082P05LogP3 : Rat := ((30433585530291422182300398354982585117524472984228367998390242015625 : Rat) / 179791920614257386023210154609665145220528613814675884305141449869661731209)
def q11EdgeS003G005082P05LogP4 : Rat := ((950176231291956142745426302853627512351397881239420021049104255940723572418033983000390625 : Rat) / 1014752731486164687080868331332690983537792864085576782560812203400607267348127167095417694106135521)
def q11EdgeS003G005082P05LogP5 : Rat := ((29665741146851311565553760489436079054997640015541710212067959166480653793362587304144609876760761279488759765625 : Rat) / 5727304667198576305690323379547590416379884245023034364143354835189955257883577077502620232306179536195539600496036896905849)
def q11EdgeS003G005082P05LogP6 : Rat := ((926203128229563424720841777867204338281619011092952416994480400568165703243966250049830858034846239701772802329839820768259062744140625 : Rat) / 32325134718163429991900372805604107831471561939307362743544344021188244677753627856683204611549515174467302263727181969884210870237090411434964601681)
theorem q11EdgeS003G005082P05LogH6_exact : hsum (q11EdgeS003G005082P05LogY ^ 2) 6 0 = q11EdgeS003G005082P05LogH6 := by
  have hBridge1 : q11EdgeS003G005082P05LogY = N3.frac (176695512635) (2375718768187) := rfl
  have hInt2 : (2375718768187 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2375718768187 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (5644039665515956643266969 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (176695512635 : Int) * (176695512635 : Int) * (5644039665515956643266969 : Int) = (31221304185345444643225 : Int) * 2375718768187 * 2375718768187 := rfl
  have hBridge6 : (q11EdgeS003G005082P05LogY * q11EdgeS003G005082P05LogY) = N3.frac (31221304185345444643225) (5644039665515956643266969) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G005082P05LogY ^ 2) = (q11EdgeS003G005082P05LogY * q11EdgeS003G005082P05LogY) := pow_two q11EdgeS003G005082P05LogY
  have hBridge8 : (q11EdgeS003G005082P05LogY ^ 2) = N3.frac (31221304185345444643225) (5644039665515956643266969) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G005082P05LogH6 = N3.frac (0) (1) := rfl
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge14 : (0 : Rat) = q11EdgeS003G005082P05LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS003G005082P05LogH5_exact : hsum (q11EdgeS003G005082P05LogY ^ 2) 5 1 = q11EdgeS003G005082P05LogH5 := by
  have hBridge1 : q11EdgeS003G005082P05LogY = N3.frac (176695512635) (2375718768187) := rfl
  have hInt2 : (2375718768187 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2375718768187 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (5644039665515956643266969 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (176695512635 : Int) * (176695512635 : Int) * (5644039665515956643266969 : Int) = (31221304185345444643225 : Int) * 2375718768187 * 2375718768187 := rfl
  have hBridge6 : (q11EdgeS003G005082P05LogY * q11EdgeS003G005082P05LogY) = N3.frac (31221304185345444643225) (5644039665515956643266969) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G005082P05LogY ^ 2) = (q11EdgeS003G005082P05LogY * q11EdgeS003G005082P05LogY) := pow_two q11EdgeS003G005082P05LogY
  have hBridge8 : (q11EdgeS003G005082P05LogY ^ 2) = N3.frac (31221304185345444643225) (5644039665515956643266969) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G005082P05LogH5 = N3.frac (1) (11) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G005082P05LogH6 = N3.frac (0) (1) := rfl
  have hInt19 : (5644039665515956643266969 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (31221304185345444643225 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 5644039665515956643266969 * 1 := rfl
  have hBridge23 : ((q11EdgeS003G005082P05LogY ^ 2) * q11EdgeS003G005082P05LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS003G005082P05LogY ^ 2) * q11EdgeS003G005082P05LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS003G005082P05LogY ^ 2) * q11EdgeS003G005082P05LogH6)) = q11EdgeS003G005082P05LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G005082P05LogY ^ 2) 5 0 q11EdgeS003G005082P05LogH6 q11EdgeS003G005082P05LogH5 q11EdgeS003G005082P05LogH6_exact hBridge32
theorem q11EdgeS003G005082P05LogH4_exact : hsum (q11EdgeS003G005082P05LogY ^ 2) 4 2 = q11EdgeS003G005082P05LogH4 := by
  have hBridge1 : q11EdgeS003G005082P05LogY = N3.frac (176695512635) (2375718768187) := rfl
  have hInt2 : (2375718768187 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2375718768187 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (5644039665515956643266969 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (176695512635 : Int) * (176695512635 : Int) * (5644039665515956643266969 : Int) = (31221304185345444643225 : Int) * 2375718768187 * 2375718768187 := rfl
  have hBridge6 : (q11EdgeS003G005082P05LogY * q11EdgeS003G005082P05LogY) = N3.frac (31221304185345444643225) (5644039665515956643266969) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G005082P05LogY ^ 2) = (q11EdgeS003G005082P05LogY * q11EdgeS003G005082P05LogY) := pow_two q11EdgeS003G005082P05LogY
  have hBridge8 : (q11EdgeS003G005082P05LogY ^ 2) = N3.frac (31221304185345444643225) (5644039665515956643266969) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G005082P05LogH4 = N3.frac (62365428058343632077725684) (558759926886079707683429931) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G005082P05LogH5 = N3.frac (1) (11) := rfl
  have hInt19 : (5644039665515956643266969 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (62084436320675523075936659 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (31221304185345444643225 : Int) * (1 : Int) * (62084436320675523075936659 : Int) = (31221304185345444643225 : Int) * 5644039665515956643266969 * 11 := rfl
  have hBridge23 : ((q11EdgeS003G005082P05LogY ^ 2) * q11EdgeS003G005082P05LogH5) = N3.frac (31221304185345444643225) (62084436320675523075936659) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (62084436320675523075936659 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (558759926886079707683429931 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 62084436320675523075936659 + (31221304185345444643225 : Int) * 9) * (558759926886079707683429931 : Int) = (62365428058343632077725684 : Int) * 9 * 62084436320675523075936659 := rfl
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS003G005082P05LogY ^ 2) * q11EdgeS003G005082P05LogH5)) = N3.frac (62365428058343632077725684) (558759926886079707683429931) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (558759926886079707683429931 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (558759926886079707683429931 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (62365428058343632077725684 : Int) * 558759926886079707683429931 = (62365428058343632077725684 : Int) * 558759926886079707683429931 := rfl
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS003G005082P05LogY ^ 2) * q11EdgeS003G005082P05LogH5)) = q11EdgeS003G005082P05LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G005082P05LogY ^ 2) 4 1 q11EdgeS003G005082P05LogH5 q11EdgeS003G005082P05LogH4 q11EdgeS003G005082P05LogH5_exact hBridge32
theorem q11EdgeS003G005082P05LogH3_exact : hsum (q11EdgeS003G005082P05LogY ^ 2) 3 3 = q11EdgeS003G005082P05LogH3 := by
  have hBridge1 : q11EdgeS003G005082P05LogY = N3.frac (176695512635) (2375718768187) := rfl
  have hInt2 : (2375718768187 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2375718768187 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (5644039665515956643266969 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (176695512635 : Int) * (176695512635 : Int) * (5644039665515956643266969 : Int) = (31221304185345444643225 : Int) * 2375718768187 * 2375718768187 := rfl
  have hBridge6 : (q11EdgeS003G005082P05LogY * q11EdgeS003G005082P05LogY) = N3.frac (31221304185345444643225) (5644039665515956643266969) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G005082P05LogY ^ 2) = (q11EdgeS003G005082P05LogY * q11EdgeS003G005082P05LogY) := pow_two q11EdgeS003G005082P05LogY
  have hBridge8 : (q11EdgeS003G005082P05LogY ^ 2) = N3.frac (31221304185345444643225) (5644039665515956643266969) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G005082P05LogH3 = N3.frac (3167293100846241472656933604585157839485670831885439) (22075642335920807919495857514978787196835134667743973) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G005082P05LogH4 = N3.frac (62365428058343632077725684) (558759926886079707683429931) := rfl
  have hInt19 : (5644039665515956643266969 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (558759926886079707683429931 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (3153663190845829702785122502139826742405019238249139 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (31221304185345444643225 : Int) * (62365428058343632077725684 : Int) * (3153663190845829702785122502139826742405019238249139 : Int) = (1947130000058824267401586063618728154378799090900 : Int) * 5644039665515956643266969 * 558759926886079707683429931 := rfl
  have hBridge23 : ((q11EdgeS003G005082P05LogY ^ 2) * q11EdgeS003G005082P05LogH4) = N3.frac (1947130000058824267401586063618728154378799090900) (3153663190845829702785122502139826742405019238249139) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (3153663190845829702785122502139826742405019238249139 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (22075642335920807919495857514978787196835134667743973 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 3153663190845829702785122502139826742405019238249139 + (1947130000058824267401586063618728154378799090900 : Int) * 7) * (22075642335920807919495857514978787196835134667743973 : Int) = (3167293100846241472656933604585157839485670831885439 : Int) * 7 * 3153663190845829702785122502139826742405019238249139 := rfl
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS003G005082P05LogY ^ 2) * q11EdgeS003G005082P05LogH4)) = N3.frac (3167293100846241472656933604585157839485670831885439) (22075642335920807919495857514978787196835134667743973) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (22075642335920807919495857514978787196835134667743973 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (22075642335920807919495857514978787196835134667743973 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (3167293100846241472656933604585157839485670831885439 : Int) * 22075642335920807919495857514978787196835134667743973 = (3167293100846241472656933604585157839485670831885439 : Int) * 22075642335920807919495857514978787196835134667743973 := rfl
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS003G005082P05LogY ^ 2) * q11EdgeS003G005082P05LogH4)) = q11EdgeS003G005082P05LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G005082P05LogY ^ 2) 3 2 q11EdgeS003G005082P05LogH4 q11EdgeS003G005082P05LogH3 q11EdgeS003G005082P05LogH4_exact hBridge32
theorem q11EdgeS003G005082P05LogH2_exact : hsum (q11EdgeS003G005082P05LogY ^ 2) 2 4 = q11EdgeS003G005082P05LogH2 := by
  have hBridge1 : q11EdgeS003G005082P05LogY = N3.frac (176695512635) (2375718768187) := rfl
  have hInt2 : (2375718768187 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2375718768187 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (5644039665515956643266969 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (176695512635 : Int) * (176695512635 : Int) * (5644039665515956643266969 : Int) = (31221304185345444643225 : Int) * 2375718768187 * 2375718768187 := rfl
  have hBridge6 : (q11EdgeS003G005082P05LogY * q11EdgeS003G005082P05LogY) = N3.frac (31221304185345444643225) (5644039665515956643266969) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G005082P05LogY ^ 2) = (q11EdgeS003G005082P05LogY * q11EdgeS003G005082P05LogY) := pow_two q11EdgeS003G005082P05LogY
  have hBridge8 : (q11EdgeS003G005082P05LogY ^ 2) = N3.frac (31221304185345444643225) (5644039665515956643266969) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G005082P05LogH2 = N3.frac (125090236092408701065919613734743975121149719203895731460809438106822717231712) (622979004928401842570423185722489728189131646867851939117315123798377898639185) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G005082P05LogH3 = N3.frac (3167293100846241472656933604585157839485670831885439) (22075642335920807919495857514978787196835134667743973) := rfl
  have hInt19 : (5644039665515956643266969 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (22075642335920807919495857514978787196835134667743973 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (124595800985680368514084637144497945637826329373570387823463024759675579727837 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (31221304185345444643225 : Int) * (3167293100846241472656933604585157839485670831885439 : Int) * (124595800985680368514084637144497945637826329373570387823463024759675579727837 : Int) = (98887021345666510366995318049205896664677966065068727469282669429427500775 : Int) * 5644039665515956643266969 * 22075642335920807919495857514978787196835134667743973 := rfl
  have hBridge23 : ((q11EdgeS003G005082P05LogY ^ 2) * q11EdgeS003G005082P05LogH3) = N3.frac (98887021345666510366995318049205896664677966065068727469282669429427500775) (124595800985680368514084637144497945637826329373570387823463024759675579727837) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (124595800985680368514084637144497945637826329373570387823463024759675579727837 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (622979004928401842570423185722489728189131646867851939117315123798377898639185 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 124595800985680368514084637144497945637826329373570387823463024759675579727837 + (98887021345666510366995318049205896664677966065068727469282669429427500775 : Int) * 5) * (622979004928401842570423185722489728189131646867851939117315123798377898639185 : Int) = (125090236092408701065919613734743975121149719203895731460809438106822717231712 : Int) * 5 * 124595800985680368514084637144497945637826329373570387823463024759675579727837 := rfl
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS003G005082P05LogY ^ 2) * q11EdgeS003G005082P05LogH3)) = N3.frac (125090236092408701065919613734743975121149719203895731460809438106822717231712) (622979004928401842570423185722489728189131646867851939117315123798377898639185) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (622979004928401842570423185722489728189131646867851939117315123798377898639185 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (622979004928401842570423185722489728189131646867851939117315123798377898639185 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (125090236092408701065919613734743975121149719203895731460809438106822717231712 : Int) * 622979004928401842570423185722489728189131646867851939117315123798377898639185 = (125090236092408701065919613734743975121149719203895731460809438106822717231712 : Int) * 622979004928401842570423185722489728189131646867851939117315123798377898639185 := rfl
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS003G005082P05LogY ^ 2) * q11EdgeS003G005082P05LogH3)) = q11EdgeS003G005082P05LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G005082P05LogY ^ 2) 2 3 q11EdgeS003G005082P05LogH3 q11EdgeS003G005082P05LogH2 q11EdgeS003G005082P05LogH3_exact hBridge32
theorem q11EdgeS003G005082P05LogH1_exact : hsum (q11EdgeS003G005082P05LogY ^ 2) 1 5 = q11EdgeS003G005082P05LogH1 := by
  have hBridge1 : q11EdgeS003G005082P05LogY = N3.frac (176695512635) (2375718768187) := rfl
  have hInt2 : (2375718768187 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2375718768187 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (5644039665515956643266969 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (176695512635 : Int) * (176695512635 : Int) * (5644039665515956643266969 : Int) = (31221304185345444643225 : Int) * 2375718768187 * 2375718768187 := rfl
  have hBridge6 : (q11EdgeS003G005082P05LogY * q11EdgeS003G005082P05LogY) = N3.frac (31221304185345444643225) (5644039665515956643266969) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G005082P05LogY ^ 2) = (q11EdgeS003G005082P05LogY * q11EdgeS003G005082P05LogY) := pow_two q11EdgeS003G005082P05LogY
  have hBridge8 : (q11EdgeS003G005082P05LogY ^ 2) = N3.frac (31221304185345444643225) (5644039665515956643266969) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G005082P05LogH1 = N3.frac (235188977035635596631140121165659766762935474814261158473520259898627603218012584713702918100816495591) (703223642919912128147041753613554851591690454811304710314642856956620836272252126797124462015551916053) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G005082P05LogH2 = N3.frac (125090236092408701065919613734743975121149719203895731460809438106822717231712) (622979004928401842570423185722489728189131646867851939117315123798377898639185) := rfl
  have hInt19 : (5644039665515956643266969 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (622979004928401842570423185722489728189131646867851939117315123798377898639185 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (703223642919912128147041753613554851591690454811304710314642856956620836272252126797124462015551916053 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (31221304185345444643225 : Int) * (125090236092408701065919613734743975121149719203895731460809438106822717231712 : Int) * (703223642919912128147041753613554851591690454811304710314642856956620836272252126797124462015551916053 : Int) = (781096062331553915459536627808149565705323210492921701972640913087324460595209114661430762299190240 : Int) * 5644039665515956643266969 * 622979004928401842570423185722489728189131646867851939117315123798377898639185 := rfl
  have hBridge23 : ((q11EdgeS003G005082P05LogY ^ 2) * q11EdgeS003G005082P05LogH2) = N3.frac (781096062331553915459536627808149565705323210492921701972640913087324460595209114661430762299190240) (703223642919912128147041753613554851591690454811304710314642856956620836272252126797124462015551916053) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (703223642919912128147041753613554851591690454811304710314642856956620836272252126797124462015551916053 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (703223642919912128147041753613554851591690454811304710314642856956620836272252126797124462015551916053 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 703223642919912128147041753613554851591690454811304710314642856956620836272252126797124462015551916053 + (781096062331553915459536627808149565705323210492921701972640913087324460595209114661430762299190240 : Int) * 3) * (703223642919912128147041753613554851591690454811304710314642856956620836272252126797124462015551916053 : Int) = (235188977035635596631140121165659766762935474814261158473520259898627603218012584713702918100816495591 : Int) * 3 * 703223642919912128147041753613554851591690454811304710314642856956620836272252126797124462015551916053 := rfl
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS003G005082P05LogY ^ 2) * q11EdgeS003G005082P05LogH2)) = N3.frac (235188977035635596631140121165659766762935474814261158473520259898627603218012584713702918100816495591) (703223642919912128147041753613554851591690454811304710314642856956620836272252126797124462015551916053) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (703223642919912128147041753613554851591690454811304710314642856956620836272252126797124462015551916053 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (703223642919912128147041753613554851591690454811304710314642856956620836272252126797124462015551916053 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (235188977035635596631140121165659766762935474814261158473520259898627603218012584713702918100816495591 : Int) * 703223642919912128147041753613554851591690454811304710314642856956620836272252126797124462015551916053 = (235188977035635596631140121165659766762935474814261158473520259898627603218012584713702918100816495591 : Int) * 703223642919912128147041753613554851591690454811304710314642856956620836272252126797124462015551916053 := rfl
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS003G005082P05LogY ^ 2) * q11EdgeS003G005082P05LogH2)) = q11EdgeS003G005082P05LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G005082P05LogY ^ 2) 1 4 q11EdgeS003G005082P05LogH2 q11EdgeS003G005082P05LogH1 q11EdgeS003G005082P05LogH2_exact hBridge32
theorem q11EdgeS003G005082P05LogH0_exact : hsum (q11EdgeS003G005082P05LogY ^ 2) 0 6 = q11EdgeS003G005082P05LogH0 := by
  have hBridge1 : q11EdgeS003G005082P05LogY = N3.frac (176695512635) (2375718768187) := rfl
  have hInt2 : (2375718768187 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2375718768187 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (5644039665515956643266969 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (176695512635 : Int) * (176695512635 : Int) * (5644039665515956643266969 : Int) = (31221304185345444643225 : Int) * 2375718768187 * 2375718768187 := rfl
  have hBridge6 : (q11EdgeS003G005082P05LogY * q11EdgeS003G005082P05LogY) = N3.frac (31221304185345444643225) (5644039665515956643266969) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G005082P05LogY ^ 2) = (q11EdgeS003G005082P05LogY * q11EdgeS003G005082P05LogY) := pow_two q11EdgeS003G005082P05LogY
  have hBridge8 : (q11EdgeS003G005082P05LogY ^ 2) = N3.frac (31221304185345444643225) (5644039665515956643266969) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G005082P05LogH0 = N3.frac (3976365040961683183162891416849540333116662597652917427314328075507725163769216461174881204151150138082533243440989197336274332) (3969022134368613379843394102026480158551259781800962814351344900786638993713318914709315820988182418583508943143753569555753357) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G005082P05LogH1 = N3.frac (235188977035635596631140121165659766762935474814261158473520259898627603218012584713702918100816495591) (703223642919912128147041753613554851591690454811304710314642856956620836272252126797124462015551916053) := rfl
  have hInt19 : (5644039665515956643266969 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (703223642919912128147041753613554851591690454811304710314642856956620836272252126797124462015551916053 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (3969022134368613379843394102026480158551259781800962814351344900786638993713318914709315820988182418583508943143753569555753357 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (31221304185345444643225 : Int) * (235188977035635596631140121165659766762935474814261158473520259898627603218012584713702918100816495591 : Int) * (3969022134368613379843394102026480158551259781800962814351344900786638993713318914709315820988182418583508943143753569555753357 : Int) = (7342906593069803319497314823060174565402815851954612962983174721086170055897546465565383162967719499024300297235627780520975 : Int) * 5644039665515956643266969 * 703223642919912128147041753613554851591690454811304710314642856956620836272252126797124462015551916053 := rfl
  have hBridge23 : ((q11EdgeS003G005082P05LogY ^ 2) * q11EdgeS003G005082P05LogH1) = N3.frac (7342906593069803319497314823060174565402815851954612962983174721086170055897546465565383162967719499024300297235627780520975) (3969022134368613379843394102026480158551259781800962814351344900786638993713318914709315820988182418583508943143753569555753357) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (3969022134368613379843394102026480158551259781800962814351344900786638993713318914709315820988182418583508943143753569555753357 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (3969022134368613379843394102026480158551259781800962814351344900786638993713318914709315820988182418583508943143753569555753357 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 3969022134368613379843394102026480158551259781800962814351344900786638993713318914709315820988182418583508943143753569555753357 + (7342906593069803319497314823060174565402815851954612962983174721086170055897546465565383162967719499024300297235627780520975 : Int) * 1) * (3969022134368613379843394102026480158551259781800962814351344900786638993713318914709315820988182418583508943143753569555753357 : Int) = (3976365040961683183162891416849540333116662597652917427314328075507725163769216461174881204151150138082533243440989197336274332 : Int) * 1 * 3969022134368613379843394102026480158551259781800962814351344900786638993713318914709315820988182418583508943143753569555753357 := rfl
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS003G005082P05LogY ^ 2) * q11EdgeS003G005082P05LogH1)) = N3.frac (3976365040961683183162891416849540333116662597652917427314328075507725163769216461174881204151150138082533243440989197336274332) (3969022134368613379843394102026480158551259781800962814351344900786638993713318914709315820988182418583508943143753569555753357) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (3969022134368613379843394102026480158551259781800962814351344900786638993713318914709315820988182418583508943143753569555753357 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (3969022134368613379843394102026480158551259781800962814351344900786638993713318914709315820988182418583508943143753569555753357 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (3976365040961683183162891416849540333116662597652917427314328075507725163769216461174881204151150138082533243440989197336274332 : Int) * 3969022134368613379843394102026480158551259781800962814351344900786638993713318914709315820988182418583508943143753569555753357 = (3976365040961683183162891416849540333116662597652917427314328075507725163769216461174881204151150138082533243440989197336274332 : Int) * 3969022134368613379843394102026480158551259781800962814351344900786638993713318914709315820988182418583508943143753569555753357 := rfl
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS003G005082P05LogY ^ 2) * q11EdgeS003G005082P05LogH1)) = q11EdgeS003G005082P05LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G005082P05LogY ^ 2) 0 5 q11EdgeS003G005082P05LogH1 q11EdgeS003G005082P05LogH0 q11EdgeS003G005082P05LogH1_exact hBridge32
theorem q11EdgeS003G005082P05LogP0_exact : (q11EdgeS003G005082P05LogY ^ 2) ^ (0 : Nat) = q11EdgeS003G005082P05LogP0 := by
  have hBridge1 : q11EdgeS003G005082P05LogP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS003G005082P05LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS003G005082P05LogP1_exact : (q11EdgeS003G005082P05LogY ^ 2) ^ (1 : Nat) = q11EdgeS003G005082P05LogP1 := by
  have hBridge1 : q11EdgeS003G005082P05LogP1 = N3.frac (31221304185345444643225) (5644039665515956643266969) := rfl
  have hBridge2 : q11EdgeS003G005082P05LogP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS003G005082P05LogY = N3.frac (176695512635) (2375718768187) := rfl
  have hInt4 : (2375718768187 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2375718768187 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (5644039665515956643266969 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (176695512635 : Int) * (176695512635 : Int) * (5644039665515956643266969 : Int) = (31221304185345444643225 : Int) * 2375718768187 * 2375718768187 := rfl
  have hBridge8 : (q11EdgeS003G005082P05LogY * q11EdgeS003G005082P05LogY) = N3.frac (31221304185345444643225) (5644039665515956643266969) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G005082P05LogY ^ 2) = (q11EdgeS003G005082P05LogY * q11EdgeS003G005082P05LogY) := pow_two q11EdgeS003G005082P05LogY
  have hBridge10 : (q11EdgeS003G005082P05LogY ^ 2) = N3.frac (31221304185345444643225) (5644039665515956643266969) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (5644039665515956643266969 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (5644039665515956643266969 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) * (31221304185345444643225 : Int) * (5644039665515956643266969 : Int) = (31221304185345444643225 : Int) * 1 * 5644039665515956643266969 := rfl
  have hBridge15 : (q11EdgeS003G005082P05LogP0 * (q11EdgeS003G005082P05LogY ^ 2)) = N3.frac (31221304185345444643225) (5644039665515956643266969) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (5644039665515956643266969 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (5644039665515956643266969 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (31221304185345444643225 : Int) * 5644039665515956643266969 = (31221304185345444643225 : Int) * 5644039665515956643266969 := rfl
  have hBridge19 : (q11EdgeS003G005082P05LogP0 * (q11EdgeS003G005082P05LogY ^ 2)) = q11EdgeS003G005082P05LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G005082P05LogY ^ 2) 0 q11EdgeS003G005082P05LogP0 q11EdgeS003G005082P05LogP1 q11EdgeS003G005082P05LogP0_exact hBridge19
theorem q11EdgeS003G005082P05LogP2_exact : (q11EdgeS003G005082P05LogY ^ 2) ^ (2 : Nat) = q11EdgeS003G005082P05LogP2 := by
  have hBridge1 : q11EdgeS003G005082P05LogP2 = N3.frac (974769835033868978795532380794782847538400625) (31855183745917471745304267698382088307121406446961) := rfl
  have hBridge2 : q11EdgeS003G005082P05LogP1 = N3.frac (31221304185345444643225) (5644039665515956643266969) := rfl
  have hBridge3 : q11EdgeS003G005082P05LogY = N3.frac (176695512635) (2375718768187) := rfl
  have hInt4 : (2375718768187 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2375718768187 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (5644039665515956643266969 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (176695512635 : Int) * (176695512635 : Int) * (5644039665515956643266969 : Int) = (31221304185345444643225 : Int) * 2375718768187 * 2375718768187 := rfl
  have hBridge8 : (q11EdgeS003G005082P05LogY * q11EdgeS003G005082P05LogY) = N3.frac (31221304185345444643225) (5644039665515956643266969) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G005082P05LogY ^ 2) = (q11EdgeS003G005082P05LogY * q11EdgeS003G005082P05LogY) := pow_two q11EdgeS003G005082P05LogY
  have hBridge10 : (q11EdgeS003G005082P05LogY ^ 2) = N3.frac (31221304185345444643225) (5644039665515956643266969) := hBridge9.trans hBridge8
  have hInt11 : (5644039665515956643266969 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (5644039665515956643266969 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (31855183745917471745304267698382088307121406446961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (31221304185345444643225 : Int) * (31221304185345444643225 : Int) * (31855183745917471745304267698382088307121406446961 : Int) = (974769835033868978795532380794782847538400625 : Int) * 5644039665515956643266969 * 5644039665515956643266969 := rfl
  have hBridge15 : (q11EdgeS003G005082P05LogP1 * (q11EdgeS003G005082P05LogY ^ 2)) = N3.frac (974769835033868978795532380794782847538400625) (31855183745917471745304267698382088307121406446961) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (31855183745917471745304267698382088307121406446961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (31855183745917471745304267698382088307121406446961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (974769835033868978795532380794782847538400625 : Int) * 31855183745917471745304267698382088307121406446961 = (974769835033868978795532380794782847538400625 : Int) * 31855183745917471745304267698382088307121406446961 := rfl
  have hBridge19 : (q11EdgeS003G005082P05LogP1 * (q11EdgeS003G005082P05LogY ^ 2)) = q11EdgeS003G005082P05LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G005082P05LogY ^ 2) 1 q11EdgeS003G005082P05LogP1 q11EdgeS003G005082P05LogP2 q11EdgeS003G005082P05LogP1_exact hBridge19
theorem q11EdgeS003G005082P05LogP3_exact : (q11EdgeS003G005082P05LogY ^ 2) ^ (3 : Nat) = q11EdgeS003G005082P05LogP3 := by
  have hBridge1 : q11EdgeS003G005082P05LogP3 = N3.frac (30433585530291422182300398354982585117524472984228367998390242015625) (179791920614257386023210154609665145220528613814675884305141449869661731209) := rfl
  have hBridge2 : q11EdgeS003G005082P05LogP2 = N3.frac (974769835033868978795532380794782847538400625) (31855183745917471745304267698382088307121406446961) := rfl
  have hBridge3 : q11EdgeS003G005082P05LogY = N3.frac (176695512635) (2375718768187) := rfl
  have hInt4 : (2375718768187 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2375718768187 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (5644039665515956643266969 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (176695512635 : Int) * (176695512635 : Int) * (5644039665515956643266969 : Int) = (31221304185345444643225 : Int) * 2375718768187 * 2375718768187 := rfl
  have hBridge8 : (q11EdgeS003G005082P05LogY * q11EdgeS003G005082P05LogY) = N3.frac (31221304185345444643225) (5644039665515956643266969) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G005082P05LogY ^ 2) = (q11EdgeS003G005082P05LogY * q11EdgeS003G005082P05LogY) := pow_two q11EdgeS003G005082P05LogY
  have hBridge10 : (q11EdgeS003G005082P05LogY ^ 2) = N3.frac (31221304185345444643225) (5644039665515956643266969) := hBridge9.trans hBridge8
  have hInt11 : (31855183745917471745304267698382088307121406446961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (5644039665515956643266969 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (179791920614257386023210154609665145220528613814675884305141449869661731209 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (974769835033868978795532380794782847538400625 : Int) * (31221304185345444643225 : Int) * (179791920614257386023210154609665145220528613814675884305141449869661731209 : Int) = (30433585530291422182300398354982585117524472984228367998390242015625 : Int) * 31855183745917471745304267698382088307121406446961 * 5644039665515956643266969 := rfl
  have hBridge15 : (q11EdgeS003G005082P05LogP2 * (q11EdgeS003G005082P05LogY ^ 2)) = N3.frac (30433585530291422182300398354982585117524472984228367998390242015625) (179791920614257386023210154609665145220528613814675884305141449869661731209) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (179791920614257386023210154609665145220528613814675884305141449869661731209 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (179791920614257386023210154609665145220528613814675884305141449869661731209 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (30433585530291422182300398354982585117524472984228367998390242015625 : Int) * 179791920614257386023210154609665145220528613814675884305141449869661731209 = (30433585530291422182300398354982585117524472984228367998390242015625 : Int) * 179791920614257386023210154609665145220528613814675884305141449869661731209 := rfl
  have hBridge19 : (q11EdgeS003G005082P05LogP2 * (q11EdgeS003G005082P05LogY ^ 2)) = q11EdgeS003G005082P05LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G005082P05LogY ^ 2) 2 q11EdgeS003G005082P05LogP2 q11EdgeS003G005082P05LogP3 q11EdgeS003G005082P05LogP2_exact hBridge19
theorem q11EdgeS003G005082P05LogP4_exact : (q11EdgeS003G005082P05LogY ^ 2) ^ (4 : Nat) = q11EdgeS003G005082P05LogP4 := by
  have hBridge1 : q11EdgeS003G005082P05LogP4 = N3.frac (950176231291956142745426302853627512351397881239420021049104255940723572418033983000390625) (1014752731486164687080868331332690983537792864085576782560812203400607267348127167095417694106135521) := rfl
  have hBridge2 : q11EdgeS003G005082P05LogP3 = N3.frac (30433585530291422182300398354982585117524472984228367998390242015625) (179791920614257386023210154609665145220528613814675884305141449869661731209) := rfl
  have hBridge3 : q11EdgeS003G005082P05LogY = N3.frac (176695512635) (2375718768187) := rfl
  have hInt4 : (2375718768187 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2375718768187 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (5644039665515956643266969 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (176695512635 : Int) * (176695512635 : Int) * (5644039665515956643266969 : Int) = (31221304185345444643225 : Int) * 2375718768187 * 2375718768187 := rfl
  have hBridge8 : (q11EdgeS003G005082P05LogY * q11EdgeS003G005082P05LogY) = N3.frac (31221304185345444643225) (5644039665515956643266969) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G005082P05LogY ^ 2) = (q11EdgeS003G005082P05LogY * q11EdgeS003G005082P05LogY) := pow_two q11EdgeS003G005082P05LogY
  have hBridge10 : (q11EdgeS003G005082P05LogY ^ 2) = N3.frac (31221304185345444643225) (5644039665515956643266969) := hBridge9.trans hBridge8
  have hInt11 : (179791920614257386023210154609665145220528613814675884305141449869661731209 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (5644039665515956643266969 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1014752731486164687080868331332690983537792864085576782560812203400607267348127167095417694106135521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (30433585530291422182300398354982585117524472984228367998390242015625 : Int) * (31221304185345444643225 : Int) * (1014752731486164687080868331332690983537792864085576782560812203400607267348127167095417694106135521 : Int) = (950176231291956142745426302853627512351397881239420021049104255940723572418033983000390625 : Int) * 179791920614257386023210154609665145220528613814675884305141449869661731209 * 5644039665515956643266969 := rfl
  have hBridge15 : (q11EdgeS003G005082P05LogP3 * (q11EdgeS003G005082P05LogY ^ 2)) = N3.frac (950176231291956142745426302853627512351397881239420021049104255940723572418033983000390625) (1014752731486164687080868331332690983537792864085576782560812203400607267348127167095417694106135521) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1014752731486164687080868331332690983537792864085576782560812203400607267348127167095417694106135521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1014752731486164687080868331332690983537792864085576782560812203400607267348127167095417694106135521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (950176231291956142745426302853627512351397881239420021049104255940723572418033983000390625 : Int) * 1014752731486164687080868331332690983537792864085576782560812203400607267348127167095417694106135521 = (950176231291956142745426302853627512351397881239420021049104255940723572418033983000390625 : Int) * 1014752731486164687080868331332690983537792864085576782560812203400607267348127167095417694106135521 := rfl
  have hBridge19 : (q11EdgeS003G005082P05LogP3 * (q11EdgeS003G005082P05LogY ^ 2)) = q11EdgeS003G005082P05LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G005082P05LogY ^ 2) 3 q11EdgeS003G005082P05LogP3 q11EdgeS003G005082P05LogP4 q11EdgeS003G005082P05LogP3_exact hBridge19
theorem q11EdgeS003G005082P05LogP5_exact : (q11EdgeS003G005082P05LogY ^ 2) ^ (5 : Nat) = q11EdgeS003G005082P05LogP5 := by
  have hBridge1 : q11EdgeS003G005082P05LogP5 = N3.frac (29665741146851311565553760489436079054997640015541710212067959166480653793362587304144609876760761279488759765625) (5727304667198576305690323379547590416379884245023034364143354835189955257883577077502620232306179536195539600496036896905849) := rfl
  have hBridge2 : q11EdgeS003G005082P05LogP4 = N3.frac (950176231291956142745426302853627512351397881239420021049104255940723572418033983000390625) (1014752731486164687080868331332690983537792864085576782560812203400607267348127167095417694106135521) := rfl
  have hBridge3 : q11EdgeS003G005082P05LogY = N3.frac (176695512635) (2375718768187) := rfl
  have hInt4 : (2375718768187 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2375718768187 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (5644039665515956643266969 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (176695512635 : Int) * (176695512635 : Int) * (5644039665515956643266969 : Int) = (31221304185345444643225 : Int) * 2375718768187 * 2375718768187 := rfl
  have hBridge8 : (q11EdgeS003G005082P05LogY * q11EdgeS003G005082P05LogY) = N3.frac (31221304185345444643225) (5644039665515956643266969) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G005082P05LogY ^ 2) = (q11EdgeS003G005082P05LogY * q11EdgeS003G005082P05LogY) := pow_two q11EdgeS003G005082P05LogY
  have hBridge10 : (q11EdgeS003G005082P05LogY ^ 2) = N3.frac (31221304185345444643225) (5644039665515956643266969) := hBridge9.trans hBridge8
  have hInt11 : (1014752731486164687080868331332690983537792864085576782560812203400607267348127167095417694106135521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (5644039665515956643266969 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (5727304667198576305690323379547590416379884245023034364143354835189955257883577077502620232306179536195539600496036896905849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (950176231291956142745426302853627512351397881239420021049104255940723572418033983000390625 : Int) * (31221304185345444643225 : Int) * (5727304667198576305690323379547590416379884245023034364143354835189955257883577077502620232306179536195539600496036896905849 : Int) = (29665741146851311565553760489436079054997640015541710212067959166480653793362587304144609876760761279488759765625 : Int) * 1014752731486164687080868331332690983537792864085576782560812203400607267348127167095417694106135521 * 5644039665515956643266969 := rfl
  have hBridge15 : (q11EdgeS003G005082P05LogP4 * (q11EdgeS003G005082P05LogY ^ 2)) = N3.frac (29665741146851311565553760489436079054997640015541710212067959166480653793362587304144609876760761279488759765625) (5727304667198576305690323379547590416379884245023034364143354835189955257883577077502620232306179536195539600496036896905849) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (5727304667198576305690323379547590416379884245023034364143354835189955257883577077502620232306179536195539600496036896905849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (5727304667198576305690323379547590416379884245023034364143354835189955257883577077502620232306179536195539600496036896905849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (29665741146851311565553760489436079054997640015541710212067959166480653793362587304144609876760761279488759765625 : Int) * 5727304667198576305690323379547590416379884245023034364143354835189955257883577077502620232306179536195539600496036896905849 = (29665741146851311565553760489436079054997640015541710212067959166480653793362587304144609876760761279488759765625 : Int) * 5727304667198576305690323379547590416379884245023034364143354835189955257883577077502620232306179536195539600496036896905849 := rfl
  have hBridge19 : (q11EdgeS003G005082P05LogP4 * (q11EdgeS003G005082P05LogY ^ 2)) = q11EdgeS003G005082P05LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G005082P05LogY ^ 2) 4 q11EdgeS003G005082P05LogP4 q11EdgeS003G005082P05LogP5 q11EdgeS003G005082P05LogP4_exact hBridge19
theorem q11EdgeS003G005082P05LogP6_exact : (q11EdgeS003G005082P05LogY ^ 2) ^ (6 : Nat) = q11EdgeS003G005082P05LogP6 := by
  have hBridge1 : q11EdgeS003G005082P05LogP6 = N3.frac (926203128229563424720841777867204338281619011092952416994480400568165703243966250049830858034846239701772802329839820768259062744140625) (32325134718163429991900372805604107831471561939307362743544344021188244677753627856683204611549515174467302263727181969884210870237090411434964601681) := rfl
  have hBridge2 : q11EdgeS003G005082P05LogP5 = N3.frac (29665741146851311565553760489436079054997640015541710212067959166480653793362587304144609876760761279488759765625) (5727304667198576305690323379547590416379884245023034364143354835189955257883577077502620232306179536195539600496036896905849) := rfl
  have hBridge3 : q11EdgeS003G005082P05LogY = N3.frac (176695512635) (2375718768187) := rfl
  have hInt4 : (2375718768187 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2375718768187 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (5644039665515956643266969 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (176695512635 : Int) * (176695512635 : Int) * (5644039665515956643266969 : Int) = (31221304185345444643225 : Int) * 2375718768187 * 2375718768187 := rfl
  have hBridge8 : (q11EdgeS003G005082P05LogY * q11EdgeS003G005082P05LogY) = N3.frac (31221304185345444643225) (5644039665515956643266969) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G005082P05LogY ^ 2) = (q11EdgeS003G005082P05LogY * q11EdgeS003G005082P05LogY) := pow_two q11EdgeS003G005082P05LogY
  have hBridge10 : (q11EdgeS003G005082P05LogY ^ 2) = N3.frac (31221304185345444643225) (5644039665515956643266969) := hBridge9.trans hBridge8
  have hInt11 : (5727304667198576305690323379547590416379884245023034364143354835189955257883577077502620232306179536195539600496036896905849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (5644039665515956643266969 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (32325134718163429991900372805604107831471561939307362743544344021188244677753627856683204611549515174467302263727181969884210870237090411434964601681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (29665741146851311565553760489436079054997640015541710212067959166480653793362587304144609876760761279488759765625 : Int) * (31221304185345444643225 : Int) * (32325134718163429991900372805604107831471561939307362743544344021188244677753627856683204611549515174467302263727181969884210870237090411434964601681 : Int) = (926203128229563424720841777867204338281619011092952416994480400568165703243966250049830858034846239701772802329839820768259062744140625 : Int) * 5727304667198576305690323379547590416379884245023034364143354835189955257883577077502620232306179536195539600496036896905849 * 5644039665515956643266969 := rfl
  have hBridge15 : (q11EdgeS003G005082P05LogP5 * (q11EdgeS003G005082P05LogY ^ 2)) = N3.frac (926203128229563424720841777867204338281619011092952416994480400568165703243966250049830858034846239701772802329839820768259062744140625) (32325134718163429991900372805604107831471561939307362743544344021188244677753627856683204611549515174467302263727181969884210870237090411434964601681) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (32325134718163429991900372805604107831471561939307362743544344021188244677753627856683204611549515174467302263727181969884210870237090411434964601681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (32325134718163429991900372805604107831471561939307362743544344021188244677753627856683204611549515174467302263727181969884210870237090411434964601681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (926203128229563424720841777867204338281619011092952416994480400568165703243966250049830858034846239701772802329839820768259062744140625 : Int) * 32325134718163429991900372805604107831471561939307362743544344021188244677753627856683204611549515174467302263727181969884210870237090411434964601681 = (926203128229563424720841777867204338281619011092952416994480400568165703243966250049830858034846239701772802329839820768259062744140625 : Int) * 32325134718163429991900372805604107831471561939307362743544344021188244677753627856683204611549515174467302263727181969884210870237090411434964601681 := rfl
  have hBridge19 : (q11EdgeS003G005082P05LogP5 * (q11EdgeS003G005082P05LogY ^ 2)) = q11EdgeS003G005082P05LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G005082P05LogY ^ 2) 5 q11EdgeS003G005082P05LogP5 q11EdgeS003G005082P05LogP6 q11EdgeS003G005082P05LogP5_exact hBridge19
def q11EdgeS003G005082P05LogPositive : QI := ⟨((231494911389 : Rat) / 274877906944), ((462989822779 : Rat) / 549755813888)⟩
theorem q11EdgeS003G005082P05LogPositive_exact : logPos q11EdgeS003G005082P05LogArgument q11EdgeS003G005082P05LogK = q11EdgeS003G005082P05LogPositive := by
  refine q11LogPos082_exact q11EdgeS003G005082P05LogArgument q11EdgeS003G005082P05LogK q11EdgeS003G005082P05LogDown q11EdgeS003G005082P05LogUp q11EdgeS003G005082P05LogY q11EdgeS003G005082P05LogH0 q11EdgeS003G005082P05LogP6 q11EdgeS003G005082P05LogPositive
    q11EdgeS003G005082P05LogDown_exact q11EdgeS003G005082P05LogUp_exact q11EdgeS003G005082P05LogY_exact q11EdgeS003G005082P05LogH0_exact q11EdgeS003G005082P05LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G005082P05LogDown = N3.frac (1276207140411) (1099511627776) := rfl
  have hBridge5 : q11EdgeS003G005082P05LogUp = N3.frac (319051785103) (274877906944) := rfl
  have hBridge6 : q11EdgeS003G005082P05LogY = N3.frac (176695512635) (2375718768187) := rfl
  have hBridge7 : q11EdgeS003G005082P05LogH0 = N3.frac (3976365040961683183162891416849540333116662597652917427314328075507725163769216461174881204151150138082533243440989197336274332) (3969022134368613379843394102026480158551259781800962814351344900786638993713318914709315820988182418583508943143753569555753357) := rfl
  have hBridge8 : q11EdgeS003G005082P05LogP6 = N3.frac (926203128229563424720841777867204338281619011092952416994480400568165703243966250049830858034846239701772802329839820768259062744140625) (32325134718163429991900372805604107831471561939307362743544344021188244677753627856683204611549515174467302263727181969884210870237090411434964601681) := rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt11 : (0 : Int) * 1099511627776 < (1276207140411 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1276207140410 rfl
  have hBridge12 : (0 : Rat) < q11EdgeS003G005082P05LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt14 : 0 < (2375718768187 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2375718768186 rfl
  have hInt15 : (0 : Int) * 2375718768187 ≤ (176695512635 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 176695512635 rfl
  have hBridge16 : (0 : Rat) ≤ q11EdgeS003G005082P05LogY := by simpa only [hBridge1, hBridge6] using N3.le hInt13 hInt14 hInt15
  have hInt17 : (2375718768187 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (3969022134368613379843394102026480158551259781800962814351344900786638993713318914709315820988182418583508943143753569555753357 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (9429280375969139775756794971035530442728795343317217777721369873123617717452467249068703497411595336561264283797576449528478590110830053759 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (176695512635 : Int) * (3976365040961683183162891416849540333116662597652917427314328075507725163769216461174881204151150138082533243440989197336274332 : Int) * (9429280375969139775756794971035530442728795343317217777721369873123617717452467249068703497411595336561264283797576449528478590110830053759 : Int) = (702605859336617383441425699609071005824157364952612992622630550582410485714891031439576208752713563673344247389234837594830169573732184820 : Int) * 2375718768187 * 3969022134368613379843394102026480158551259781800962814351344900786638993713318914709315820988182418583508943143753569555753357 := rfl
  have hBridge21 : (q11EdgeS003G005082P05LogY * q11EdgeS003G005082P05LogH0) = N3.frac (702605859336617383441425699609071005824157364952612992622630550582410485714891031439576208752713563673344247389234837594830169573732184820) (9429280375969139775756794971035530442728795343317217777721369873123617717452467249068703497411595336561264283797576449528478590110830053759) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (9429280375969139775756794971035530442728795343317217777721369873123617717452467249068703497411595336561264283797576449528478590110830053759 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (9429280375969139775756794971035530442728795343317217777721369873123617717452467249068703497411595336561264283797576449528478590110830053759 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (2 : Int) * (702605859336617383441425699609071005824157364952612992622630550582410485714891031439576208752713563673344247389234837594830169573732184820 : Int) * (9429280375969139775756794971035530442728795343317217777721369873123617717452467249068703497411595336561264283797576449528478590110830053759 : Int) = (1405211718673234766882851399218142011648314729905225985245261101164820971429782062879152417505427127346688494778469675189660339147464369640 : Int) * 1 * 9429280375969139775756794971035530442728795343317217777721369873123617717452467249068703497411595336561264283797576449528478590110830053759 := rfl
  have hBridge26 : ((2 : Rat) * (q11EdgeS003G005082P05LogY * q11EdgeS003G005082P05LogH0)) = N3.frac (1405211718673234766882851399218142011648314729905225985245261101164820971429782062879152417505427127346688494778469675189660339147464369640) (9429280375969139775756794971035530442728795343317217777721369873123617717452467249068703497411595336561264283797576449528478590110830053759) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge21).trans (N3.mul hInt22 hInt23 hInt24 hInt25)
  have hInt27 : (2375718768187 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (32325134718163429991900372805604107831471561939307362743544344021188244677753627856683204611549515174467302263727181969884210870237090411434964601681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (76795429234114051315308365068955864267770738921972160673072745764428294873877607533949831835242092023642523727890937360922113579660215732893223122567534429522347 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (176695512635 : Int) * (926203128229563424720841777867204338281619011092952416994480400568165703243966250049830858034846239701772802329839820768259062744140625 : Int) * (76795429234114051315308365068955864267770738921972160673072745764428294873877607533949831835242092023642523727890937360922113579660215732893223122567534429522347 : Int) = (163655936546663349293295369708970467506966626162830978956502000343852184196317899023193457755509065017506834825971569488084054628060557576904296875 : Int) * 2375718768187 * 32325134718163429991900372805604107831471561939307362743544344021188244677753627856683204611549515174467302263727181969884210870237090411434964601681 := rfl
  have hBridge31 : (q11EdgeS003G005082P05LogY * q11EdgeS003G005082P05LogP6) = N3.frac (163655936546663349293295369708970467506966626162830978956502000343852184196317899023193457755509065017506834825971569488084054628060557576904296875) (76795429234114051315308365068955864267770738921972160673072745764428294873877607533949831835242092023642523727890937360922113579660215732893223122567534429522347) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge8).trans (N3.mul hInt27 hInt28 hInt29 hInt30)
  have hInt32 : (2375718768187 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (2375718768187 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (5644039665515956643266969 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (176695512635 : Int) * (176695512635 : Int) * (5644039665515956643266969 : Int) = (31221304185345444643225 : Int) * 2375718768187 * 2375718768187 := rfl
  have hBridge36 : (q11EdgeS003G005082P05LogY * q11EdgeS003G005082P05LogY) = N3.frac (31221304185345444643225) (5644039665515956643266969) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt32 hInt33 hInt34 hInt35)
  have hBridge37 : (q11EdgeS003G005082P05LogY ^ 2) = (q11EdgeS003G005082P05LogY * q11EdgeS003G005082P05LogY) := pow_two q11EdgeS003G005082P05LogY
  have hBridge38 : (q11EdgeS003G005082P05LogY ^ 2) = N3.frac (31221304185345444643225) (5644039665515956643266969) := hBridge37.trans hBridge36
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (5644039665515956643266969 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (5644039665515956643266969 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((1 : Int) * 5644039665515956643266969 - (31221304185345444643225 : Int) * 1) * (5644039665515956643266969 : Int) = (5612818361330611198623744 : Int) * 1 * 5644039665515956643266969 := rfl
  have hBridge43 : ((1 : Rat) - (q11EdgeS003G005082P05LogY ^ 2)) = N3.frac (5612818361330611198623744) (5644039665515956643266969) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge38).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (76795429234114051315308365068955864267770738921972160673072745764428294873877607533949831835242092023642523727890937360922113579660215732893223122567534429522347 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (5644039665515956643266969 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (76370617645561322640695045101098973902780259435832325985931425616279792838042804770745429517405134861099834922184390779341460882940392954426718752607152921116672 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (5612818361330611198623744 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt48 : (163655936546663349293295369708970467506966626162830978956502000343852184196317899023193457755509065017506834825971569488084054628060557576904296875 : Int) * 5644039665515956643266969 * (76370617645561322640695045101098973902780259435832325985931425616279792838042804770745429517405134861099834922184390779341460882940392954426718752607152921116672 : Int) = (163655936546663349293295369708970467506966626162830978956502000343852184196317899023193457755509065017506834825971569488084054628060557576904296875 : Int) * 76795429234114051315308365068955864267770738921972160673072745764428294873877607533949831835242092023642523727890937360922113579660215732893223122567534429522347 * (5612818361330611198623744 : Int) := rfl
  have hBridge49 : ((q11EdgeS003G005082P05LogY * q11EdgeS003G005082P05LogP6) / ((1 : Rat) - (q11EdgeS003G005082P05LogY ^ 2))) = N3.frac (163655936546663349293295369708970467506966626162830978956502000343852184196317899023193457755509065017506834825971569488084054628060557576904296875) (76370617645561322640695045101098973902780259435832325985931425616279792838042804770745429517405134861099834922184390779341460882940392954426718752607152921116672) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge31 hBridge43).trans (N3.div hInt44 hInt47 hInt45 hInt46 hInt48)
  have hInt50 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (76370617645561322640695045101098973902780259435832325985931425616279792838042804770745429517405134861099834922184390779341460882940392954426718752607152921116672 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt52 : (38185308822780661320347522550549486951390129717916162992965712808139896419021402385372714758702567430549917461092195389670730441470196477213359376303576460558336 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt53 : (2 : Int) * (163655936546663349293295369708970467506966626162830978956502000343852184196317899023193457755509065017506834825971569488084054628060557576904296875 : Int) * (38185308822780661320347522550549486951390129717916162992965712808139896419021402385372714758702567430549917461092195389670730441470196477213359376303576460558336 : Int) = (163655936546663349293295369708970467506966626162830978956502000343852184196317899023193457755509065017506834825971569488084054628060557576904296875 : Int) * 1 * 76370617645561322640695045101098973902780259435832325985931425616279792838042804770745429517405134861099834922184390779341460882940392954426718752607152921116672 := rfl
  have hBridge54 : ((2 : Rat) * ((q11EdgeS003G005082P05LogY * q11EdgeS003G005082P05LogP6) / ((1 : Rat) - (q11EdgeS003G005082P05LogY ^ 2)))) = N3.frac (163655936546663349293295369708970467506966626162830978956502000343852184196317899023193457755509065017506834825971569488084054628060557576904296875) (38185308822780661320347522550549486951390129717916162992965712808139896419021402385372714758702567430549917461092195389670730441470196477213359376303576460558336) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge49).trans (N3.mul hInt50 hInt51 hInt52 hInt53)
  have hInt55 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge56 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt55
  have hBridge57 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge56, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge58 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge56, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge60 : (q11EdgeS003G005082P05LogK : Rat) = (1 : Rat) := by simp only [q11EdgeS003G005082P05LogK, Int.cast_ofNat, Int.cast_one]
  have hBridge61 : (q11EdgeS003G005082P05LogK : Rat) = N3.frac (1) (1) := hBridge60.trans hBridge59
  have hInt62 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt63 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt64 : (0 : Int) * 1 ≤ (1 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1 rfl
  have hBridge65 : (0 : Rat) ≤ (q11EdgeS003G005082P05LogK : Rat) := by simpa only [hBridge1, hBridge61] using N3.le hInt62 hInt63 hInt64
  have hInt66 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt67 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt68 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : ((319051785103 : Int) * 1099511627776 - (1276207140411 : Int) * 274877906944) * (1099511627776 : Int) = (1 : Int) * 274877906944 * 1099511627776 := rfl
  have hBridge70 : (q11EdgeS003G005082P05LogUp - q11EdgeS003G005082P05LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt66 hInt67 hInt68 hInt69)
  have hInt71 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt72 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt73 : (1276207140411 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (1276207140411 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (1 : Int) * 1099511627776 * (1276207140411 : Int) = (1 : Int) * 1099511627776 * (1276207140411 : Int) := rfl
  have hBridge76 : ((q11EdgeS003G005082P05LogUp - q11EdgeS003G005082P05LogDown) / q11EdgeS003G005082P05LogDown) = N3.frac (1) (1276207140411) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge70 hBridge4).trans (N3.div hInt71 hInt74 hInt72 hInt73 hInt75)
  have hInt77 : (9429280375969139775756794971035530442728795343317217777721369873123617717452467249068703497411595336561264283797576449528478590110830053759 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt78 : (38185308822780661320347522550549486951390129717916162992965712808139896419021402385372714758702567430549917461092195389670730441470196477213359376303576460558336 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt79 : (140012799016862424841274249352014785488430475632359264307540946963179620203078475413033287448576080578683030690671383095459344952057387083115651046446447022047232 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt80 : ((1405211718673234766882851399218142011648314729905225985245261101164820971429782062879152417505427127346688494778469675189660339147464369640 : Int) * 38185308822780661320347522550549486951390129717916162992965712808139896419021402385372714758702567430549917461092195389670730441470196477213359376303576460558336 - (163655936546663349293295369708970467506966626162830978956502000343852184196317899023193457755509065017506834825971569488084054628060557576904296875 : Int) * 9429280375969139775756794971035530442728795343317217777721369873123617717452467249068703497411595336561264283797576449528478590110830053759) * (140012799016862424841274249352014785488430475632359264307540946963179620203078475413033287448576080578683030690671383095459344952057387083115651046446447022047232 : Int) = (20865603534724472387106504997964329082245459297909903710432895569981014014196247097180267802049838477225102486915940049270958689770610812246289578299972632648845 : Int) * 9429280375969139775756794971035530442728795343317217777721369873123617717452467249068703497411595336561264283797576449528478590110830053759 * 38185308822780661320347522550549486951390129717916162992965712808139896419021402385372714758702567430549917461092195389670730441470196477213359376303576460558336 := rfl
  have hBridge81 : (((2 : Rat) * (q11EdgeS003G005082P05LogY * q11EdgeS003G005082P05LogH0)) - ((2 : Rat) * ((q11EdgeS003G005082P05LogY * q11EdgeS003G005082P05LogP6) / ((1 : Rat) - (q11EdgeS003G005082P05LogY ^ 2))))) = N3.frac (20865603534724472387106504997964329082245459297909903710432895569981014014196247097180267802049838477225102486915940049270958689770610812246289578299972632648845) (140012799016862424841274249352014785488430475632359264307540946963179620203078475413033287448576080578683030690671383095459344952057387083115651046446447022047232) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge26 hBridge54).trans (N3.sub hInt77 hInt78 hInt79 hInt80)
  have hInt82 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt83 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt84 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt85 : (1 : Int) * (693147180559945309417 : Int) * (1000000000000000000000 : Int) = (693147180559945309417 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge86 : ((q11EdgeS003G005082P05LogK : Rat) * L2.lo) = N3.frac (693147180559945309417) (1000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge61 hBridge57).trans (N3.mul hInt82 hInt83 hInt84 hInt85)
  have hInt87 : (140012799016862424841274249352014785488430475632359264307540946963179620203078475413033287448576080578683030690671383095459344952057387083115651046446447022047232 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (66763305195265972538601994205481903785910833183459884790201638681020555593051183420673984264648475922910228104911510036210701442745870153005433581565116416000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt90 : ((20865603534724472387106504997964329082245459297909903710432895569981014014196247097180267802049838477225102486915940049270958689770610812246289578299972632648845 : Int) * 1000000000000000000000 + (693147180559945309417 : Int) * 140012799016862424841274249352014785488430475632359264307540946963179620203078475413033287448576080578683030690671383095459344952057387083115651046446447022047232) * (66763305195265972538601994205481903785910833183459884790201638681020555593051183420673984264648475922910228104911510036210701442745870153005433581565116416000000000000000000000 : Int) = (56226291854652855244462472162818156064903400860412849742762299863067165081561049742310022132035872822144341106273677627107414851565718662262077024461798061656063701480052730097 : Int) * 140012799016862424841274249352014785488430475632359264307540946963179620203078475413033287448576080578683030690671383095459344952057387083115651046446447022047232 * 1000000000000000000000 := rfl
  have hBridge91 : ((((2 : Rat) * (q11EdgeS003G005082P05LogY * q11EdgeS003G005082P05LogH0)) - ((2 : Rat) * ((q11EdgeS003G005082P05LogY * q11EdgeS003G005082P05LogP6) / ((1 : Rat) - (q11EdgeS003G005082P05LogY ^ 2))))) + ((q11EdgeS003G005082P05LogK : Rat) * L2.lo)) = N3.frac (56226291854652855244462472162818156064903400860412849742762299863067165081561049742310022132035872822144341106273677627107414851565718662262077024461798061656063701480052730097) (66763305195265972538601994205481903785910833183459884790201638681020555593051183420673984264648475922910228104911510036210701442745870153005433581565116416000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge81 hBridge86).trans (N3.add hInt87 hInt88 hInt89 hInt90)
  have hInt92 : (9429280375969139775756794971035530442728795343317217777721369873123617717452467249068703497411595336561264283797576449528478590110830053759 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (38185308822780661320347522550549486951390129717916162992965712808139896419021402385372714758702567430549917461092195389670730441470196477213359376303576460558336 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (420038397050587274523822748056044356465291426897077792922622840889538860609235426239099862345728241736049092072014149286378034856172161249346953139339341066141696 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt95 : ((1405211718673234766882851399218142011648314729905225985245261101164820971429782062879152417505427127346688494778469675189660339147464369640 : Int) * 38185308822780661320347522550549486951390129717916162992965712808139896419021402385372714758702567430549917461092195389670730441470196477213359376303576460558336 + (163655936546663349293295369708970467506966626162830978956502000343852184196317899023193457755509065017506834825971569488084054628060557576904296875 : Int) * 9429280375969139775756794971035530442728795343317217777721369873123617717452467249068703497411595336561264283797576449528478590110830053759) * (420038397050587274523822748056044356465291426897077792922622840889538860609235426239099862345728241736049092072014149286378034856172161249346953139339341066141696 : Int) = (62596810604177017591923541587577439744869975244014864397074268991480085086596306039593122399928025687745928660178205298179047443840570285940686067166609792477785 : Int) * 9429280375969139775756794971035530442728795343317217777721369873123617717452467249068703497411595336561264283797576449528478590110830053759 * 38185308822780661320347522550549486951390129717916162992965712808139896419021402385372714758702567430549917461092195389670730441470196477213359376303576460558336 := rfl
  have hBridge96 : (((2 : Rat) * (q11EdgeS003G005082P05LogY * q11EdgeS003G005082P05LogH0)) + ((2 : Rat) * ((q11EdgeS003G005082P05LogY * q11EdgeS003G005082P05LogP6) / ((1 : Rat) - (q11EdgeS003G005082P05LogY ^ 2))))) = N3.frac (62596810604177017591923541587577439744869975244014864397074268991480085086596306039593122399928025687745928660178205298179047443840570285940686067166609792477785) (420038397050587274523822748056044356465291426897077792922622840889538860609235426239099862345728241736049092072014149286378034856172161249346953139339341066141696) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge26 hBridge54).trans (N3.add hInt92 hInt93 hInt94 hInt95)
  have hInt97 : (420038397050587274523822748056044356465291426897077792922622840889538860609235426239099862345728241736049092072014149286378034856172161249346953139339341066141696 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (1276207140411 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (46670933005620808280424749784004928496143491877453088102513648987726540067692825137677762482858693526227676896890461031819781650685795694371883682148815674015744 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt100 : ((62596810604177017591923541587577439744869975244014864397074268991480085086596306039593122399928025687745928660178205298179047443840570285940686067166609792477785 : Int) * 1276207140411 + (1 : Int) * 420038397050587274523822748056044356465291426897077792922622840889538860609235426239099862345728241736049092072014149286378034856172161249346953139339341066141696) * (46670933005620808280424749784004928496143491877453088102513648987726540067692825137677762482858693526227676896890461031819781650685795694371883682148815674015744 : Int) = (6955201178278460873229381594910314544001058860796770963735724007456552342028791378332872915367420346266291640870451333868313222525159873754543687352392480213969 : Int) * 420038397050587274523822748056044356465291426897077792922622840889538860609235426239099862345728241736049092072014149286378034856172161249346953139339341066141696 * 1276207140411 := rfl
  have hBridge101 : ((((2 : Rat) * (q11EdgeS003G005082P05LogY * q11EdgeS003G005082P05LogH0)) + ((2 : Rat) * ((q11EdgeS003G005082P05LogY * q11EdgeS003G005082P05LogP6) / ((1 : Rat) - (q11EdgeS003G005082P05LogY ^ 2))))) + ((q11EdgeS003G005082P05LogUp - q11EdgeS003G005082P05LogDown) / q11EdgeS003G005082P05LogDown)) = N3.frac (6955201178278460873229381594910314544001058860796770963735724007456552342028791378332872915367420346266291640870451333868313222525159873754543687352392480213969) (46670933005620808280424749784004928496143491877453088102513648987726540067692825137677762482858693526227676896890461031819781650685795694371883682148815674015744) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge96 hBridge76).trans (N3.add hInt97 hInt98 hInt99 hInt100)
  have hInt102 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt105 : (1 : Int) * (693147180559945309418 : Int) * (500000000000000000000 : Int) = (346573590279972654709 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge106 : ((q11EdgeS003G005082P05LogK : Rat) * L2.hi) = N3.frac (346573590279972654709) (500000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge61 hBridge58).trans (N3.mul hInt102 hInt103 hInt104 hInt105)
  have hInt107 : (46670933005620808280424749784004928496143491877453088102513648987726540067692825137677762482858693526227676896890461031819781650685795694371883682148815674015744 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (22254435065088657512867331401827301261970277727819961596733879560340185197683727806891328088216158640970076034970503345403567147581956717668477860521705472000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt110 : ((6955201178278460873229381594910314544001058860796770963735724007456552342028791378332872915367420346266291640870451333868313222525159873754543687352392480213969 : Int) * 500000000000000000000 + (346573590279972654709 : Int) * 46670933005620808280424749784004928496143491877453088102513648987726540067692825137677762482858693526227676896890461031819781650685795694371883682148815674015744) * (22254435065088657512867331401827301261970277727819961596733879560340185197683727806891328088216158640970076034970503345403567147581956717668477860521705472000000000000000000000 : Int) = (18742097284901913788216370742636028703438963644512327930131936011386240905336314292584495242198116906117193692977912523898479665007001593289858529522160041121532909827668188421 : Int) * 46670933005620808280424749784004928496143491877453088102513648987726540067692825137677762482858693526227676896890461031819781650685795694371883682148815674015744 * 500000000000000000000 := rfl
  have hBridge111 : (((((2 : Rat) * (q11EdgeS003G005082P05LogY * q11EdgeS003G005082P05LogH0)) + ((2 : Rat) * ((q11EdgeS003G005082P05LogY * q11EdgeS003G005082P05LogP6) / ((1 : Rat) - (q11EdgeS003G005082P05LogY ^ 2))))) + ((q11EdgeS003G005082P05LogUp - q11EdgeS003G005082P05LogDown) / q11EdgeS003G005082P05LogDown)) + ((q11EdgeS003G005082P05LogK : Rat) * L2.hi)) = N3.frac (18742097284901913788216370742636028703438963644512327930131936011386240905336314292584495242198116906117193692977912523898479665007001593289858529522160041121532909827668188421) (22254435065088657512867331401827301261970277727819961596733879560340185197683727806891328088216158640970076034970503345403567147581956717668477860521705472000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge101 hBridge106).trans (N3.add hInt107 hInt108 hInt109 hInt110)
  have hInt112 : 0 < (66763305195265972538601994205481903785910833183459884790201638681020555593051183420673984264648475922910228104911510036210701442745870153005433581565116416000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt113 : (925979645556 : Int) * 66763305195265972538601994205481903785910833183459884790201638681020555593051183420673984264648475922910228104911510036210701442745870153005433581565116416000000000000000000000 ≤ (56226291854652855244462472162818156064903400860412849742762299863067165081561049742310022132035872822144341106273677627107414851565718662262077024461798061656063701480052730097 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 58372248802727055738378978558937166389944140275970389464607170441169404844558180823831487468830427992890247447624798556382076920266615480916042477703163379080517663265256374272 rfl
  have hInt114 : (56226291854652855244462472162818156064903400860412849742762299863067165081561049742310022132035872822144341106273677627107414851565718662262077024461798061656063701480052730097 : Int) * 1099511627776 < ((925979645556 : Int)+1) * 66763305195265972538601994205481903785910833183459884790201638681020555593051183420673984264648475922910228104911510036210701442745870153005433581565116416000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 8391056392538916800223015646544737395966692907489495325594468239851150748493002596842496795818047930019980657286711479828624522479254672089391103861953036919482336734743625727 rfl
  have hBridge115 : (rdn ((((2 : Rat) * (q11EdgeS003G005082P05LogY * q11EdgeS003G005082P05LogH0)) - ((2 : Rat) * ((q11EdgeS003G005082P05LogY * q11EdgeS003G005082P05LogP6) / ((1 : Rat) - (q11EdgeS003G005082P05LogY ^ 2))))) + ((q11EdgeS003G005082P05LogK : Rat) * L2.lo))) = N3.frac (925979645556) 1099511627776 := root129_rdn_cert (925979645556 : Int) hInt112 hBridge91 hInt113 hInt114
  have hInt116 : 0 < (22254435065088657512867331401827301261970277727819961596733879560340185197683727806891328088216158640970076034970503345403567147581956717668477860521705472000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt117 : ((925979645558 : Int)-1) * 22254435065088657512867331401827301261970277727819961596733879560340185197683727806891328088216158640970076034970503345403567147581956717668477860521705472000000000000000000000 < (18742097284901913788216370742636028703438963644512327930131936011386240905336314292584495242198116906117193692977912523898479665007001593289858529522160041121532909827668188421 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 16585949233543624698341520137337111964655734505484198184226924381090600552215364625181876961306783681898755239476025402093717239985622070077422209412358424973277493186785181695 rfl
  have hInt118 : (18742097284901913788216370742636028703438963644512327930131936011386240905336314292584495242198116906117193692977912523898479665007001593289858529522160041121532909827668188421 : Int) * 1099511627776 ≤ (925979645558 : Int) * 22254435065088657512867331401827301261970277727819961596733879560340185197683727806891328088216158640970076034970503345403567147581956717668477860521705472000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 5668485831545032814525811264490189297314543222335763412506955179249584645468363181709451126909374959071320795494477943309849907596334647591055651109347047026722506813214818304 rfl
  have hBridge119 : (rup (((((2 : Rat) * (q11EdgeS003G005082P05LogY * q11EdgeS003G005082P05LogH0)) + ((2 : Rat) * ((q11EdgeS003G005082P05LogY * q11EdgeS003G005082P05LogP6) / ((1 : Rat) - (q11EdgeS003G005082P05LogY ^ 2))))) + ((q11EdgeS003G005082P05LogUp - q11EdgeS003G005082P05LogDown) / q11EdgeS003G005082P05LogDown)) + ((q11EdgeS003G005082P05LogK : Rat) * L2.hi))) = N3.frac (925979645558) 1099511627776 := root129_rup_cert (925979645558 : Int) hInt116 hBridge111 hInt117 hInt118
  have hBridge120 : q11EdgeS003G005082P05LogPositive.lo = N3.frac (231494911389) (274877906944) := rfl
  have hBridge121 : q11EdgeS003G005082P05LogPositive.hi = N3.frac (462989822779) (549755813888) := rfl
  have hInt122 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt123 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt124 : (925979645556 : Int) * 274877906944 = (231494911389 : Int) * 1099511627776 := rfl
  have hBridge125 : (rdn ((((2 : Rat) * (q11EdgeS003G005082P05LogY * q11EdgeS003G005082P05LogH0)) - ((2 : Rat) * ((q11EdgeS003G005082P05LogY * q11EdgeS003G005082P05LogP6) / ((1 : Rat) - (q11EdgeS003G005082P05LogY ^ 2))))) + ((q11EdgeS003G005082P05LogK : Rat) * L2.lo))) = q11EdgeS003G005082P05LogPositive.lo := by simpa only [hBridge115, hBridge120] using N3.eq hInt122 hInt123 hInt124
  have hInt126 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt127 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt128 : (925979645558 : Int) * 549755813888 = (462989822779 : Int) * 1099511627776 := rfl
  have hBridge129 : (rup (((((2 : Rat) * (q11EdgeS003G005082P05LogY * q11EdgeS003G005082P05LogH0)) + ((2 : Rat) * ((q11EdgeS003G005082P05LogY * q11EdgeS003G005082P05LogP6) / ((1 : Rat) - (q11EdgeS003G005082P05LogY ^ 2))))) + ((q11EdgeS003G005082P05LogUp - q11EdgeS003G005082P05LogDown) / q11EdgeS003G005082P05LogDown)) + ((q11EdgeS003G005082P05LogK : Rat) * L2.hi))) = q11EdgeS003G005082P05LogPositive.hi := by simpa only [hBridge119, hBridge121] using N3.eq hInt126 hInt127 hInt128
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge65, abs_of_nonneg hBridge16]
  exact ⟨hBridge125, hBridge129⟩
def q11EdgeS003G005082P05LogValue : QI := ⟨((231494911389 : Rat) / 274877906944), ((462989822779 : Rat) / 549755813888)⟩
theorem q11EdgeS003G005082P05LogValue_exact : logI q11EdgeS003G005082P05LogArgument = q11EdgeS003G005082P05LogValue := by
  refine q11LogI082_exact q11EdgeS003G005082P05LogArgument q11EdgeS003G005082P05LogK q11EdgeS003G005082P05LogPositive q11EdgeS003G005082P05LogValue q11EdgeS003G005082P05LogK_exact q11EdgeS003G005082P05LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G005082P05LogArgument = N3.frac (1478058752376598621316540283876798130249) (636708075559661425235623242282006250000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (636708075559661425235623242282006250000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 636708075559661425235623242282006249999 rfl
  have hInt7 : (0 : Int) * 636708075559661425235623242282006250000 < (1478058752376598621316540283876798130249 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1478058752376598621316540283876798130248 rfl
  have hBridge8 : (0 : Rat) < q11EdgeS003G005082P05LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS003G005082P05LogPositive.lo = N3.frac (231494911389) (274877906944) := rfl
  have hBridge10 : q11EdgeS003G005082P05LogPositive.hi = N3.frac (462989822779) (549755813888) := rfl
  have hBridge11 : q11EdgeS003G005082P05LogValue.lo = N3.frac (231494911389) (274877906944) := rfl
  have hBridge12 : q11EdgeS003G005082P05LogValue.hi = N3.frac (462989822779) (549755813888) := rfl
  have hInt13 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (231494911389 : Int) * 274877906944 = (231494911389 : Int) * 274877906944 := rfl
  have hBridge16 : q11EdgeS003G005082P05LogPositive.lo = q11EdgeS003G005082P05LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (462989822779 : Int) * 549755813888 = (462989822779 : Int) * 549755813888 := rfl
  have hBridge20 : q11EdgeS003G005082P05LogPositive.hi = q11EdgeS003G005082P05LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS003G005082P05AtanMagnitude : Rat := ((38046051477414630557 : Rat) / 5527813252500000000)
def q11EdgeS003G005082P05AtanReduced : Rat := ((5527813252500000000 : Rat) / 38046051477414630557)
def q11EdgeS003G005082P05AtanRatio : Rat := ((-15934798467414630557 : Rat) / 157712019162158522228)
def q11EdgeS003G005082P05AtanDown : Rat := ((-111091699253 : Rat) / 1099511627776)
def q11EdgeS003G005082P05AtanUp : Rat := ((-27772924813 : Rat) / 274877906944)
def q11EdgeS003G005082P05AtanIndex : Nat := 1
theorem q11EdgeS003G005082P05AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS003G005082P05AtanArgument = q11EdgeS003G005082P05AtanMagnitude := by
  have hBridge1 : q11EdgeS003G005082P05AtanArgument = N3.frac (38046051477414630557) (5527813252500000000) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (5527813252500000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 5527813252499999999 rfl
  have hInt5 : (0 : Int) * 5527813252500000000 ≤ (38046051477414630557 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 38046051477414630557 rfl
  have hBridge6 : (0 : Rat) ≤ q11EdgeS003G005082P05AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS003G005082P05AtanMagnitude = N3.frac (38046051477414630557) (5527813252500000000) := rfl
  have hInt8 : (5527813252500000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (5527813252500000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (38046051477414630557 : Int) * 5527813252500000000 = (38046051477414630557 : Int) * 5527813252500000000 := rfl
  have hBridge11 : q11EdgeS003G005082P05AtanArgument = q11EdgeS003G005082P05AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS003G005082P05AtanReduced_exact : q11AtanPArg082 q11EdgeS003G005082P05AtanMagnitude = q11EdgeS003G005082P05AtanReduced := by
  have hBridge1 : q11EdgeS003G005082P05AtanMagnitude = N3.frac (38046051477414630557) (5527813252500000000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (5527813252500000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 5527813252499999999 rfl
  have hInt5 : (1 : Int) * 5527813252500000000 < (38046051477414630557 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 32518238224914630556 rfl
  have hBridge6 : (1 : Rat) < q11EdgeS003G005082P05AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (5527813252500000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (38046051477414630557 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (38046051477414630557 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) * 5527813252500000000 * (38046051477414630557 : Int) = (5527813252500000000 : Int) * 1 * (38046051477414630557 : Int) := rfl
  have hBridge12 : ((1 : Rat) / q11EdgeS003G005082P05AtanMagnitude) = N3.frac (5527813252500000000) (38046051477414630557) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS003G005082P05AtanReduced = N3.frac (5527813252500000000) (38046051477414630557) := rfl
  have hInt14 : (38046051477414630557 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (38046051477414630557 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5527813252500000000 : Int) * 38046051477414630557 = (5527813252500000000 : Int) * 38046051477414630557 := rfl
  have hBridge17 : ((1 : Rat) / q11EdgeS003G005082P05AtanMagnitude) = q11EdgeS003G005082P05AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS003G005082P05AtanIndex_exact : atIdx q11EdgeS003G005082P05AtanReduced = q11EdgeS003G005082P05AtanIndex := by
  have hBridge1 : q11EdgeS003G005082P05AtanReduced = N3.frac (5527813252500000000) (38046051477414630557) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt11 : 0 < (38046051477414630557 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 38046051477414630556 rfl
  have hInt12 : (1 : Int) * 38046051477414630557 ≤ (5527813252500000000 : Int) * 8 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 6176454542585369443 rfl
  have hBridge13 : ((1 : Rat) / (8 : Rat)) ≤ q11EdgeS003G005082P05AtanReduced := by simpa only [hBridge9, hBridge1] using N3.le hInt10 hInt11 hInt12
  have hBridge14 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hBridge15 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (3 : Int) * 1 * (8 : Int) = (3 : Int) * 1 * (8 : Int) := rfl
  have hBridge21 : ((3 : Rat) / (8 : Rat)) = N3.frac (3) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge14 hBridge15).trans (N3.div hInt16 hInt19 hInt17 hInt18 hInt20)
  have hInt22 : 0 < (38046051477414630557 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 38046051477414630556 rfl
  have hInt23 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt24 : (5527813252500000000 : Int) * 8 < (3 : Int) * 38046051477414630557 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 69915648412243891670 rfl
  have hBridge25 : q11EdgeS003G005082P05AtanReduced < ((3 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge21] using N3.lt hInt22 hInt23 hInt24
  simp only [atIdx, if_neg (not_lt_of_ge hBridge13), if_pos hBridge25, q11EdgeS003G005082P05AtanIndex]
theorem q11EdgeS003G005082P05AtanRatio_exact : (q11EdgeS003G005082P05AtanReduced - (q11EdgeS003G005082P05AtanIndex : Rat) / 4) / (1 + q11EdgeS003G005082P05AtanReduced * ((q11EdgeS003G005082P05AtanIndex : Rat) / 4)) = q11EdgeS003G005082P05AtanRatio := by
  have hBridge1 : q11EdgeS003G005082P05AtanReduced = N3.frac (5527813252500000000) (38046051477414630557) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (q11EdgeS003G005082P05AtanIndex : Rat) = (1 : Rat) := by simp only [q11EdgeS003G005082P05AtanIndex, Nat.cast_one]
  have hBridge4 : (q11EdgeS003G005082P05AtanIndex : Rat) = N3.frac (1) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) * 1 * (4 : Int) = (1 : Int) * 1 * (4 : Int) := rfl
  have hBridge11 : ((q11EdgeS003G005082P05AtanIndex : Rat) / (4 : Rat)) = N3.frac (1) (4) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (38046051477414630557 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (152184205909658522228 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : ((5527813252500000000 : Int) * 4 - (1 : Int) * 38046051477414630557) * (152184205909658522228 : Int) = (-15934798467414630557 : Int) * 38046051477414630557 * 4 := rfl
  have hBridge16 : (q11EdgeS003G005082P05AtanReduced - ((q11EdgeS003G005082P05AtanIndex : Rat) / (4 : Rat))) = N3.frac (-15934798467414630557) (152184205909658522228) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (38046051477414630557 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (38046051477414630557 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (5527813252500000000 : Int) * (1 : Int) * (38046051477414630557 : Int) = (1381953313125000000 : Int) * 38046051477414630557 * 4 := rfl
  have hBridge22 : (q11EdgeS003G005082P05AtanReduced * ((q11EdgeS003G005082P05AtanIndex : Rat) / (4 : Rat))) = N3.frac (1381953313125000000) (38046051477414630557) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (38046051477414630557 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (38046051477414630557 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : ((1 : Int) * 38046051477414630557 + (1381953313125000000 : Int) * 1) * (38046051477414630557 : Int) = (39428004790539630557 : Int) * 1 * 38046051477414630557 := rfl
  have hBridge27 : ((1 : Rat) + (q11EdgeS003G005082P05AtanReduced * ((q11EdgeS003G005082P05AtanIndex : Rat) / (4 : Rat)))) = N3.frac (39428004790539630557) (38046051477414630557) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (152184205909658522228 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (38046051477414630557 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (157712019162158522228 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (39428004790539630557 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (-15934798467414630557 : Int) * 38046051477414630557 * (157712019162158522228 : Int) = (-15934798467414630557 : Int) * 152184205909658522228 * (39428004790539630557 : Int) := rfl
  have hBridge33 : ((q11EdgeS003G005082P05AtanReduced - ((q11EdgeS003G005082P05AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS003G005082P05AtanReduced * ((q11EdgeS003G005082P05AtanIndex : Rat) / (4 : Rat))))) = N3.frac (-15934798467414630557) (157712019162158522228) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS003G005082P05AtanRatio = N3.frac (-15934798467414630557) (157712019162158522228) := rfl
  have hInt35 : (157712019162158522228 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (157712019162158522228 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (-15934798467414630557 : Int) * 157712019162158522228 = (-15934798467414630557 : Int) * 157712019162158522228 := rfl
  have hBridge38 : ((q11EdgeS003G005082P05AtanReduced - ((q11EdgeS003G005082P05AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS003G005082P05AtanReduced * ((q11EdgeS003G005082P05AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS003G005082P05AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS003G005082P05AtanDown_exact : rdn q11EdgeS003G005082P05AtanRatio = q11EdgeS003G005082P05AtanDown := by
  have hBridge1 : q11EdgeS003G005082P05AtanRatio = N3.frac (-15934798467414630557) (157712019162158522228) := rfl
  have hInt2 : 0 < (157712019162158522228 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : (-111091699253 : Int) * 157712019162158522228 ≤ (-15934798467414630557 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 156317051619151944452 rfl
  have hInt4 : (-15934798467414630557 : Int) * 1099511627776 < ((-111091699253 : Int)+1) * 157712019162158522228 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1394967543006577775 rfl
  have hBridge5 : (rdn q11EdgeS003G005082P05AtanRatio) = N3.frac (-111091699253) 1099511627776 := root129_rdn_cert (-111091699253 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS003G005082P05AtanDown = N3.frac (-111091699253) (1099511627776) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (-111091699253 : Int) * 1099511627776 = (-111091699253 : Int) * 1099511627776 := rfl
  have hBridge10 : (rdn q11EdgeS003G005082P05AtanRatio) = q11EdgeS003G005082P05AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS003G005082P05AtanUp_exact : rup q11EdgeS003G005082P05AtanRatio = q11EdgeS003G005082P05AtanUp := by
  have hBridge1 : q11EdgeS003G005082P05AtanRatio = N3.frac (-15934798467414630557) (157712019162158522228) := rfl
  have hInt2 : 0 < (157712019162158522228 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : ((-111091699252 : Int)-1) * 157712019162158522228 < (-15934798467414630557 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 156317051619151944451 rfl
  have hInt4 : (-15934798467414630557 : Int) * 1099511627776 ≤ (-111091699252 : Int) * 157712019162158522228 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1394967543006577776 rfl
  have hBridge5 : (rup q11EdgeS003G005082P05AtanRatio) = N3.frac (-111091699252) 1099511627776 := root129_rup_cert (-111091699252 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS003G005082P05AtanUp = N3.frac (-27772924813) (274877906944) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (-111091699252 : Int) * 274877906944 = (-27772924813 : Int) * 1099511627776 := rfl
  have hBridge10 : (rup q11EdgeS003G005082P05AtanRatio) = q11EdgeS003G005082P05AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS003G005082P05AtanH0 : Rat := ((8917234018185901013484283567226128709390794550035588312426798310284039534110434511914820943364582285850854389714454505006973 : Rat) / (3465 * 2 ^ 400))
def q11EdgeS003G005082P05AtanH1 : Rat := ((2452063269237979981920758774737085918022118518423609070068019573076552932510013608082246577869020763 : Rat) / (3465 * 2 ^ 320))
def q11EdgeS003G005082P05AtanH2 : Rat := ((1215567035669070586499738914329541754910413447868623902840413986816449785613 : Rat) / (3465 * 2 ^ 240))
def q11EdgeS003G005082P05AtanH3 : Rat := ((143549433322755833657997353934943809039074973535759 : Rat) / (693 * 2 ^ 160))
def q11EdgeS003G005082P05AtanH4 : Rat := ((13187111724974649914945855 : Rat) / (99 * 2 ^ 80))
def q11EdgeS003G005082P05AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS003G005082P05AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS003G005082P05AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS003G005082P05AtanP1 : Rat := ((12341365642919000758009 : Rat) / (1 * 2 ^ 80))
def q11EdgeS003G005082P05AtanP2 : Rat := ((152309305932221520924573020246777116577644081 : Rat) / (1 * 2 ^ 160))
def q11EdgeS003G005082P05AtanP3 : Rat := ((1879704835328757826675045803700730927884623960932195272342412194729 : Rat) / (1 * 2 ^ 240))
def q11EdgeS003G005082P05AtanP4 : Rat := ((23198124673555049785166312345999235657407844231651864360714090176965377100973476314334561 : Rat) / (1 * 2 ^ 320))
def q11EdgeS003G005082P05AtanP5 : Rat := ((286296538826363851573635384872112956750699004229488638011511828632984505850685587846172498883230431111426249049 : Rat) / (1 * 2 ^ 400))
def q11EdgeS003G005082P05AtanP6 : Rat := ((3533290267958312577798432850725549094563364909060786378912148837690739189405781567126058409525747696650462255800280353675130615383441 : Rat) / (1 * 2 ^ 480))
theorem q11EdgeS003G005082P05AtanH6_exact : hsum (-q11EdgeS003G005082P05AtanDown ^ 2) 6 0 = q11EdgeS003G005082P05AtanH6 := by
  have hBridge1 : q11EdgeS003G005082P05AtanDown = N3.frac (-111091699253) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-111091699253 : Int) * (-111091699253 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (12341365642919000758009 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS003G005082P05AtanDown * q11EdgeS003G005082P05AtanDown) = N3.frac (12341365642919000758009) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G005082P05AtanDown ^ 2) = (q11EdgeS003G005082P05AtanDown * q11EdgeS003G005082P05AtanDown) := pow_two q11EdgeS003G005082P05AtanDown
  have hBridge8 : (q11EdgeS003G005082P05AtanDown ^ 2) = N3.frac (12341365642919000758009) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G005082P05AtanDown ^ 2)) = N3.frac (-12341365642919000758009) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (12341365642919000758009) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G005082P05AtanH6 = N3.frac (0) (1) := rfl
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge15 : (0 : Rat) = q11EdgeS003G005082P05AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS003G005082P05AtanH5_exact : hsum (-q11EdgeS003G005082P05AtanDown ^ 2) 5 1 = q11EdgeS003G005082P05AtanH5 := by
  have hBridge1 : q11EdgeS003G005082P05AtanDown = N3.frac (-111091699253) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-111091699253 : Int) * (-111091699253 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (12341365642919000758009 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS003G005082P05AtanDown * q11EdgeS003G005082P05AtanDown) = N3.frac (12341365642919000758009) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G005082P05AtanDown ^ 2) = (q11EdgeS003G005082P05AtanDown * q11EdgeS003G005082P05AtanDown) := pow_two q11EdgeS003G005082P05AtanDown
  have hBridge8 : (q11EdgeS003G005082P05AtanDown ^ 2) = N3.frac (12341365642919000758009) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G005082P05AtanDown ^ 2)) = N3.frac (-12341365642919000758009) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (12341365642919000758009) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G005082P05AtanH5 = N3.frac (1) (11) := rfl
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G005082P05AtanH6 = N3.frac (0) (1) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (-12341365642919000758009 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS003G005082P05AtanDown ^ 2)) * q11EdgeS003G005082P05AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS003G005082P05AtanDown ^ 2)) * q11EdgeS003G005082P05AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS003G005082P05AtanDown ^ 2)) * q11EdgeS003G005082P05AtanH6)) = q11EdgeS003G005082P05AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G005082P05AtanDown ^ 2) 5 0 q11EdgeS003G005082P05AtanH6 q11EdgeS003G005082P05AtanH5 q11EdgeS003G005082P05AtanH6_exact hBridge33
private theorem root158SharedFracBridge_e8a7fc43676bf15e : q11EdgeS003G005082P05AtanH4 = N3.frac (13187111724974649914945855) (((99 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS003G005082P05AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G005082P05AtanH4_exact : hsum (-q11EdgeS003G005082P05AtanDown ^ 2) 4 2 = q11EdgeS003G005082P05AtanH4 := by
  have hBridge1 : q11EdgeS003G005082P05AtanDown = N3.frac (-111091699253) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-111091699253 : Int) * (-111091699253 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (12341365642919000758009 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS003G005082P05AtanDown * q11EdgeS003G005082P05AtanDown) = N3.frac (12341365642919000758009) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G005082P05AtanDown ^ 2) = (q11EdgeS003G005082P05AtanDown * q11EdgeS003G005082P05AtanDown) := pow_two q11EdgeS003G005082P05AtanDown
  have hBridge8 : (q11EdgeS003G005082P05AtanDown ^ 2) = N3.frac (12341365642919000758009) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G005082P05AtanDown ^ 2)) = N3.frac (-12341365642919000758009) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (12341365642919000758009) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G005082P05AtanH4 = N3.frac (13187111724974649914945855) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_e8a7fc43676bf15e
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G005082P05AtanH5 = N3.frac (1) (11) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-12341365642919000758009 : Int) * (1 : Int) * (((11 * 2 ^ 80 : Nat) : Int) : Int) = (-12341365642919000758009 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS003G005082P05AtanDown ^ 2)) * q11EdgeS003G005082P05AtanH5) = N3.frac (-12341365642919000758009) (((11 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 80 : Nat) : Int) + (-12341365642919000758009 : Int) * 9) * (((99 * 2 ^ 80 : Nat) : Int) : Int) = (13187111724974649914945855 : Int) * 9 * ((11 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS003G005082P05AtanDown ^ 2)) * q11EdgeS003G005082P05AtanH5)) = N3.frac (13187111724974649914945855) (((99 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (13187111724974649914945855 : Int) * ((99 * 2 ^ 80 : Nat) : Int) = (13187111724974649914945855 : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS003G005082P05AtanDown ^ 2)) * q11EdgeS003G005082P05AtanH5)) = q11EdgeS003G005082P05AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G005082P05AtanDown ^ 2) 4 1 q11EdgeS003G005082P05AtanH5 q11EdgeS003G005082P05AtanH4 q11EdgeS003G005082P05AtanH5_exact hBridge33
private theorem root158SharedFracBridge_e4520c950f9e7637 : q11EdgeS003G005082P05AtanH3 = N3.frac (143549433322755833657997353934943809039074973535759) (((693 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS003G005082P05AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G005082P05AtanH3_exact : hsum (-q11EdgeS003G005082P05AtanDown ^ 2) 3 3 = q11EdgeS003G005082P05AtanH3 := by
  have hBridge1 : q11EdgeS003G005082P05AtanDown = N3.frac (-111091699253) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-111091699253 : Int) * (-111091699253 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (12341365642919000758009 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS003G005082P05AtanDown * q11EdgeS003G005082P05AtanDown) = N3.frac (12341365642919000758009) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G005082P05AtanDown ^ 2) = (q11EdgeS003G005082P05AtanDown * q11EdgeS003G005082P05AtanDown) := pow_two q11EdgeS003G005082P05AtanDown
  have hBridge8 : (q11EdgeS003G005082P05AtanDown ^ 2) = N3.frac (12341365642919000758009) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G005082P05AtanDown ^ 2)) = N3.frac (-12341365642919000758009) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (12341365642919000758009) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G005082P05AtanH3 = N3.frac (143549433322755833657997353934943809039074973535759) (((693 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_e4520c950f9e7637
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G005082P05AtanH4 = N3.frac (13187111724974649914945855) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_e8a7fc43676bf15e
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((99 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt23 : (-12341365642919000758009 : Int) * (13187111724974649914945855 : Int) * (((99 * 2 ^ 160 : Nat) : Int) : Int) = (-162746967571936463452492071995458558123192602695 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS003G005082P05AtanDown ^ 2)) * q11EdgeS003G005082P05AtanH4) = N3.frac (-162746967571936463452492071995458558123192602695) (((99 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((99 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt27 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt28 : ((1 : Int) * ((99 * 2 ^ 160 : Nat) : Int) + (-162746967571936463452492071995458558123192602695 : Int) * 7) * (((693 * 2 ^ 160 : Nat) : Int) : Int) = (143549433322755833657997353934943809039074973535759 : Int) * 7 * ((99 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS003G005082P05AtanDown ^ 2)) * q11EdgeS003G005082P05AtanH4)) = N3.frac (143549433322755833657997353934943809039074973535759) (((693 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt31 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt32 : (143549433322755833657997353934943809039074973535759 : Int) * ((693 * 2 ^ 160 : Nat) : Int) = (143549433322755833657997353934943809039074973535759 : Int) * ((693 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS003G005082P05AtanDown ^ 2)) * q11EdgeS003G005082P05AtanH4)) = q11EdgeS003G005082P05AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G005082P05AtanDown ^ 2) 3 2 q11EdgeS003G005082P05AtanH4 q11EdgeS003G005082P05AtanH3 q11EdgeS003G005082P05AtanH4_exact hBridge33
private theorem root158SharedFracBridge_bb2c63d91b555270 : q11EdgeS003G005082P05AtanH2 = N3.frac (1215567035669070586499738914329541754910413447868623902840413986816449785613) (((3465 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS003G005082P05AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G005082P05AtanH2_exact : hsum (-q11EdgeS003G005082P05AtanDown ^ 2) 2 4 = q11EdgeS003G005082P05AtanH2 := by
  have hBridge1 : q11EdgeS003G005082P05AtanDown = N3.frac (-111091699253) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-111091699253 : Int) * (-111091699253 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (12341365642919000758009 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS003G005082P05AtanDown * q11EdgeS003G005082P05AtanDown) = N3.frac (12341365642919000758009) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G005082P05AtanDown ^ 2) = (q11EdgeS003G005082P05AtanDown * q11EdgeS003G005082P05AtanDown) := pow_two q11EdgeS003G005082P05AtanDown
  have hBridge8 : (q11EdgeS003G005082P05AtanDown ^ 2) = N3.frac (12341365642919000758009) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G005082P05AtanDown ^ 2)) = N3.frac (-12341365642919000758009) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (12341365642919000758009) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G005082P05AtanH2 = N3.frac (1215567035669070586499738914329541754910413447868623902840413986816449785613) (((3465 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_bb2c63d91b555270
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G005082P05AtanH3 = N3.frac (143549433322755833657997353934943809039074973535759) (((693 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_e4520c950f9e7637
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt22 : (((693 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt23 : (-12341365642919000758009 : Int) * (143549433322755833657997353934943809039074973535759 : Int) * (((693 * 2 ^ 240 : Nat) : Int) : Int) = (-1771596044469950780297250737060155311606578533236007027571822135867143831 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((693 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS003G005082P05AtanDown ^ 2)) * q11EdgeS003G005082P05AtanH3) = N3.frac (-1771596044469950780297250737060155311606578533236007027571822135867143831) (((693 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((693 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt27 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((693 * 2 ^ 240 : Nat) : Int) + (-1771596044469950780297250737060155311606578533236007027571822135867143831 : Int) * 5) * (((3465 * 2 ^ 240 : Nat) : Int) : Int) = (1215567035669070586499738914329541754910413447868623902840413986816449785613 : Int) * 5 * ((693 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS003G005082P05AtanDown ^ 2)) * q11EdgeS003G005082P05AtanH3)) = N3.frac (1215567035669070586499738914329541754910413447868623902840413986816449785613) (((3465 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (1215567035669070586499738914329541754910413447868623902840413986816449785613 : Int) * ((3465 * 2 ^ 240 : Nat) : Int) = (1215567035669070586499738914329541754910413447868623902840413986816449785613 : Int) * ((3465 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS003G005082P05AtanDown ^ 2)) * q11EdgeS003G005082P05AtanH3)) = q11EdgeS003G005082P05AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G005082P05AtanDown ^ 2) 2 3 q11EdgeS003G005082P05AtanH3 q11EdgeS003G005082P05AtanH2 q11EdgeS003G005082P05AtanH3_exact hBridge33
private theorem root158SharedFracBridge_c655fae40602dc03 : q11EdgeS003G005082P05AtanH1 = N3.frac (2452063269237979981920758774737085918022118518423609070068019573076552932510013608082246577869020763) (((3465 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS003G005082P05AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G005082P05AtanH1_exact : hsum (-q11EdgeS003G005082P05AtanDown ^ 2) 1 5 = q11EdgeS003G005082P05AtanH1 := by
  have hBridge1 : q11EdgeS003G005082P05AtanDown = N3.frac (-111091699253) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-111091699253 : Int) * (-111091699253 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (12341365642919000758009 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS003G005082P05AtanDown * q11EdgeS003G005082P05AtanDown) = N3.frac (12341365642919000758009) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G005082P05AtanDown ^ 2) = (q11EdgeS003G005082P05AtanDown * q11EdgeS003G005082P05AtanDown) := pow_two q11EdgeS003G005082P05AtanDown
  have hBridge8 : (q11EdgeS003G005082P05AtanDown ^ 2) = N3.frac (12341365642919000758009) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G005082P05AtanDown ^ 2)) = N3.frac (-12341365642919000758009) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (12341365642919000758009) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G005082P05AtanH1 = N3.frac (2452063269237979981920758774737085918022118518423609070068019573076552932510013608082246577869020763) (((3465 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_c655fae40602dc03
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G005082P05AtanH2 = N3.frac (1215567035669070586499738914329541754910413447868623902840413986816449785613) (((3465 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_bb2c63d91b555270
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-12341365642919000758009 : Int) * (1215567035669070586499738914329541754910413447868623902840413986816449785613 : Int) * (((3465 * 2 ^ 320 : Nat) : Int) : Int) = (-15001757250671163245491295888746774344005204898324879220813483958110850766626227194274632542724517 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((3465 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS003G005082P05AtanDown ^ 2)) * q11EdgeS003G005082P05AtanH2) = N3.frac (-15001757250671163245491295888746774344005204898324879220813483958110850766626227194274632542724517) (((3465 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 320 : Nat) : Int) + (-15001757250671163245491295888746774344005204898324879220813483958110850766626227194274632542724517 : Int) * 3) * (((3465 * 2 ^ 320 : Nat) : Int) : Int) = (2452063269237979981920758774737085918022118518423609070068019573076552932510013608082246577869020763 : Int) * 3 * ((3465 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS003G005082P05AtanDown ^ 2)) * q11EdgeS003G005082P05AtanH2)) = N3.frac (2452063269237979981920758774737085918022118518423609070068019573076552932510013608082246577869020763) (((3465 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (2452063269237979981920758774737085918022118518423609070068019573076552932510013608082246577869020763 : Int) * ((3465 * 2 ^ 320 : Nat) : Int) = (2452063269237979981920758774737085918022118518423609070068019573076552932510013608082246577869020763 : Int) * ((3465 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS003G005082P05AtanDown ^ 2)) * q11EdgeS003G005082P05AtanH2)) = q11EdgeS003G005082P05AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G005082P05AtanDown ^ 2) 1 4 q11EdgeS003G005082P05AtanH2 q11EdgeS003G005082P05AtanH1 q11EdgeS003G005082P05AtanH2_exact hBridge33
private theorem root158SharedFracBridge_042d9b72ceffc3ce : q11EdgeS003G005082P05AtanH0 = N3.frac (8917234018185901013484283567226128709390794550035588312426798310284039534110434511914820943364582285850854389714454505006973) (((3465 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS003G005082P05AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G005082P05AtanH0_exact : hsum (-q11EdgeS003G005082P05AtanDown ^ 2) 0 6 = q11EdgeS003G005082P05AtanH0 := by
  have hBridge1 : q11EdgeS003G005082P05AtanDown = N3.frac (-111091699253) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-111091699253 : Int) * (-111091699253 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (12341365642919000758009 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS003G005082P05AtanDown * q11EdgeS003G005082P05AtanDown) = N3.frac (12341365642919000758009) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G005082P05AtanDown ^ 2) = (q11EdgeS003G005082P05AtanDown * q11EdgeS003G005082P05AtanDown) := pow_two q11EdgeS003G005082P05AtanDown
  have hBridge8 : (q11EdgeS003G005082P05AtanDown ^ 2) = N3.frac (12341365642919000758009) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G005082P05AtanDown ^ 2)) = N3.frac (-12341365642919000758009) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (12341365642919000758009) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G005082P05AtanH0 = N3.frac (8917234018185901013484283567226128709390794550035588312426798310284039534110434511914820943364582285850854389714454505006973) (((3465 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_042d9b72ceffc3ce
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G005082P05AtanH1 = N3.frac (2452063269237979981920758774737085918022118518423609070068019573076552932510013608082246577869020763) (((3465 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_c655fae40602dc03
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-12341365642919000758009 : Int) * (2452063269237979981920758774737085918022118518423609070068019573076552932510013608082246577869020763 : Int) * (((3465 * 2 ^ 400 : Nat) : Int) : Int) = (-30261809385237249673476363764307435161636022117671159531436360129304476177920227476900205751095300074550101171115559540867 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((3465 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS003G005082P05AtanDown ^ 2)) * q11EdgeS003G005082P05AtanH1) = N3.frac (-30261809385237249673476363764307435161636022117671159531436360129304476177920227476900205751095300074550101171115559540867) (((3465 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 400 : Nat) : Int) + (-30261809385237249673476363764307435161636022117671159531436360129304476177920227476900205751095300074550101171115559540867 : Int) * 1) * (((3465 * 2 ^ 400 : Nat) : Int) : Int) = (8917234018185901013484283567226128709390794550035588312426798310284039534110434511914820943364582285850854389714454505006973 : Int) * 1 * ((3465 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS003G005082P05AtanDown ^ 2)) * q11EdgeS003G005082P05AtanH1)) = N3.frac (8917234018185901013484283567226128709390794550035588312426798310284039534110434511914820943364582285850854389714454505006973) (((3465 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (8917234018185901013484283567226128709390794550035588312426798310284039534110434511914820943364582285850854389714454505006973 : Int) * ((3465 * 2 ^ 400 : Nat) : Int) = (8917234018185901013484283567226128709390794550035588312426798310284039534110434511914820943364582285850854389714454505006973 : Int) * ((3465 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS003G005082P05AtanDown ^ 2)) * q11EdgeS003G005082P05AtanH1)) = q11EdgeS003G005082P05AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G005082P05AtanDown ^ 2) 0 5 q11EdgeS003G005082P05AtanH1 q11EdgeS003G005082P05AtanH0 q11EdgeS003G005082P05AtanH1_exact hBridge33
theorem q11EdgeS003G005082P05AtanP0_exact : (q11EdgeS003G005082P05AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS003G005082P05AtanP0 := by
  have hBridge1 : q11EdgeS003G005082P05AtanP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS003G005082P05AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_4857574fb03b376f : q11EdgeS003G005082P05AtanP1 = N3.frac (12341365642919000758009) (((1 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS003G005082P05AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G005082P05AtanP1_exact : (q11EdgeS003G005082P05AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS003G005082P05AtanP1 := by
  have hBridge1 : q11EdgeS003G005082P05AtanP1 = N3.frac (12341365642919000758009) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_4857574fb03b376f
  have hBridge2 : q11EdgeS003G005082P05AtanP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS003G005082P05AtanDown = N3.frac (-111091699253) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-111091699253 : Int) * (-111091699253 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (12341365642919000758009 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS003G005082P05AtanDown * q11EdgeS003G005082P05AtanDown) = N3.frac (12341365642919000758009) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G005082P05AtanDown ^ 2) = (q11EdgeS003G005082P05AtanDown * q11EdgeS003G005082P05AtanDown) := pow_two q11EdgeS003G005082P05AtanDown
  have hBridge10 : (q11EdgeS003G005082P05AtanDown ^ 2) = N3.frac (12341365642919000758009) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (12341365642919000758009 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (12341365642919000758009 : Int) * 1 * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G005082P05AtanP0 * (q11EdgeS003G005082P05AtanDown ^ 2)) = N3.frac (12341365642919000758009) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (12341365642919000758009 : Int) * ((1 * 2 ^ 80 : Nat) : Int) = (12341365642919000758009 : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G005082P05AtanP0 * (q11EdgeS003G005082P05AtanDown ^ 2)) = q11EdgeS003G005082P05AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G005082P05AtanDown ^ 2) 0 q11EdgeS003G005082P05AtanP0 q11EdgeS003G005082P05AtanP1 q11EdgeS003G005082P05AtanP0_exact hBridge19
private theorem root158SharedFracBridge_33a202c0009c6dd2 : q11EdgeS003G005082P05AtanP2 = N3.frac (152309305932221520924573020246777116577644081) (((1 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS003G005082P05AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G005082P05AtanP2_exact : (q11EdgeS003G005082P05AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS003G005082P05AtanP2 := by
  have hBridge1 : q11EdgeS003G005082P05AtanP2 = N3.frac (152309305932221520924573020246777116577644081) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_33a202c0009c6dd2
  have hBridge2 : q11EdgeS003G005082P05AtanP1 = N3.frac (12341365642919000758009) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_4857574fb03b376f
  have hBridge3 : q11EdgeS003G005082P05AtanDown = N3.frac (-111091699253) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-111091699253 : Int) * (-111091699253 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (12341365642919000758009 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS003G005082P05AtanDown * q11EdgeS003G005082P05AtanDown) = N3.frac (12341365642919000758009) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G005082P05AtanDown ^ 2) = (q11EdgeS003G005082P05AtanDown * q11EdgeS003G005082P05AtanDown) := pow_two q11EdgeS003G005082P05AtanDown
  have hBridge10 : (q11EdgeS003G005082P05AtanDown ^ 2) = N3.frac (12341365642919000758009) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (12341365642919000758009 : Int) * (12341365642919000758009 : Int) * (((1 * 2 ^ 160 : Nat) : Int) : Int) = (152309305932221520924573020246777116577644081 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G005082P05AtanP1 * (q11EdgeS003G005082P05AtanDown ^ 2)) = N3.frac (152309305932221520924573020246777116577644081) (((1 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (152309305932221520924573020246777116577644081 : Int) * ((1 * 2 ^ 160 : Nat) : Int) = (152309305932221520924573020246777116577644081 : Int) * ((1 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G005082P05AtanP1 * (q11EdgeS003G005082P05AtanDown ^ 2)) = q11EdgeS003G005082P05AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G005082P05AtanDown ^ 2) 1 q11EdgeS003G005082P05AtanP1 q11EdgeS003G005082P05AtanP2 q11EdgeS003G005082P05AtanP1_exact hBridge19
private theorem root158SharedFracBridge_ae46a0d8bd42a408 : q11EdgeS003G005082P05AtanP3 = N3.frac (1879704835328757826675045803700730927884623960932195272342412194729) (((1 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS003G005082P05AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G005082P05AtanP3_exact : (q11EdgeS003G005082P05AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS003G005082P05AtanP3 := by
  have hBridge1 : q11EdgeS003G005082P05AtanP3 = N3.frac (1879704835328757826675045803700730927884623960932195272342412194729) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_ae46a0d8bd42a408
  have hBridge2 : q11EdgeS003G005082P05AtanP2 = N3.frac (152309305932221520924573020246777116577644081) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_33a202c0009c6dd2
  have hBridge3 : q11EdgeS003G005082P05AtanDown = N3.frac (-111091699253) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-111091699253 : Int) * (-111091699253 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (12341365642919000758009 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS003G005082P05AtanDown * q11EdgeS003G005082P05AtanDown) = N3.frac (12341365642919000758009) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G005082P05AtanDown ^ 2) = (q11EdgeS003G005082P05AtanDown * q11EdgeS003G005082P05AtanDown) := pow_two q11EdgeS003G005082P05AtanDown
  have hBridge10 : (q11EdgeS003G005082P05AtanDown ^ 2) = N3.frac (12341365642919000758009) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (152309305932221520924573020246777116577644081 : Int) * (12341365642919000758009 : Int) * (((1 * 2 ^ 240 : Nat) : Int) : Int) = (1879704835328757826675045803700730927884623960932195272342412194729 : Int) * ((1 * 2 ^ 160 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G005082P05AtanP2 * (q11EdgeS003G005082P05AtanDown ^ 2)) = N3.frac (1879704835328757826675045803700730927884623960932195272342412194729) (((1 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (1879704835328757826675045803700730927884623960932195272342412194729 : Int) * ((1 * 2 ^ 240 : Nat) : Int) = (1879704835328757826675045803700730927884623960932195272342412194729 : Int) * ((1 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G005082P05AtanP2 * (q11EdgeS003G005082P05AtanDown ^ 2)) = q11EdgeS003G005082P05AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G005082P05AtanDown ^ 2) 2 q11EdgeS003G005082P05AtanP2 q11EdgeS003G005082P05AtanP3 q11EdgeS003G005082P05AtanP2_exact hBridge19
private theorem root158SharedFracBridge_24e6e89d0b015e55 : q11EdgeS003G005082P05AtanP4 = N3.frac (23198124673555049785166312345999235657407844231651864360714090176965377100973476314334561) (((1 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS003G005082P05AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G005082P05AtanP4_exact : (q11EdgeS003G005082P05AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS003G005082P05AtanP4 := by
  have hBridge1 : q11EdgeS003G005082P05AtanP4 = N3.frac (23198124673555049785166312345999235657407844231651864360714090176965377100973476314334561) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_24e6e89d0b015e55
  have hBridge2 : q11EdgeS003G005082P05AtanP3 = N3.frac (1879704835328757826675045803700730927884623960932195272342412194729) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_ae46a0d8bd42a408
  have hBridge3 : q11EdgeS003G005082P05AtanDown = N3.frac (-111091699253) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-111091699253 : Int) * (-111091699253 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (12341365642919000758009 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS003G005082P05AtanDown * q11EdgeS003G005082P05AtanDown) = N3.frac (12341365642919000758009) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G005082P05AtanDown ^ 2) = (q11EdgeS003G005082P05AtanDown * q11EdgeS003G005082P05AtanDown) := pow_two q11EdgeS003G005082P05AtanDown
  have hBridge10 : (q11EdgeS003G005082P05AtanDown ^ 2) = N3.frac (12341365642919000758009) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1879704835328757826675045803700730927884623960932195272342412194729 : Int) * (12341365642919000758009 : Int) * (((1 * 2 ^ 320 : Nat) : Int) : Int) = (23198124673555049785166312345999235657407844231651864360714090176965377100973476314334561 : Int) * ((1 * 2 ^ 240 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G005082P05AtanP3 * (q11EdgeS003G005082P05AtanDown ^ 2)) = N3.frac (23198124673555049785166312345999235657407844231651864360714090176965377100973476314334561) (((1 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (23198124673555049785166312345999235657407844231651864360714090176965377100973476314334561 : Int) * ((1 * 2 ^ 320 : Nat) : Int) = (23198124673555049785166312345999235657407844231651864360714090176965377100973476314334561 : Int) * ((1 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G005082P05AtanP3 * (q11EdgeS003G005082P05AtanDown ^ 2)) = q11EdgeS003G005082P05AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G005082P05AtanDown ^ 2) 3 q11EdgeS003G005082P05AtanP3 q11EdgeS003G005082P05AtanP4 q11EdgeS003G005082P05AtanP3_exact hBridge19
private theorem root158SharedFracBridge_d83e3580888388e0 : q11EdgeS003G005082P05AtanP5 = N3.frac (286296538826363851573635384872112956750699004229488638011511828632984505850685587846172498883230431111426249049) (((1 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS003G005082P05AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G005082P05AtanP5_exact : (q11EdgeS003G005082P05AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS003G005082P05AtanP5 := by
  have hBridge1 : q11EdgeS003G005082P05AtanP5 = N3.frac (286296538826363851573635384872112956750699004229488638011511828632984505850685587846172498883230431111426249049) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_d83e3580888388e0
  have hBridge2 : q11EdgeS003G005082P05AtanP4 = N3.frac (23198124673555049785166312345999235657407844231651864360714090176965377100973476314334561) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_24e6e89d0b015e55
  have hBridge3 : q11EdgeS003G005082P05AtanDown = N3.frac (-111091699253) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-111091699253 : Int) * (-111091699253 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (12341365642919000758009 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS003G005082P05AtanDown * q11EdgeS003G005082P05AtanDown) = N3.frac (12341365642919000758009) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G005082P05AtanDown ^ 2) = (q11EdgeS003G005082P05AtanDown * q11EdgeS003G005082P05AtanDown) := pow_two q11EdgeS003G005082P05AtanDown
  have hBridge10 : (q11EdgeS003G005082P05AtanDown ^ 2) = N3.frac (12341365642919000758009) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (23198124673555049785166312345999235657407844231651864360714090176965377100973476314334561 : Int) * (12341365642919000758009 : Int) * (((1 * 2 ^ 400 : Nat) : Int) : Int) = (286296538826363851573635384872112956750699004229488638011511828632984505850685587846172498883230431111426249049 : Int) * ((1 * 2 ^ 320 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G005082P05AtanP4 * (q11EdgeS003G005082P05AtanDown ^ 2)) = N3.frac (286296538826363851573635384872112956750699004229488638011511828632984505850685587846172498883230431111426249049) (((1 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (286296538826363851573635384872112956750699004229488638011511828632984505850685587846172498883230431111426249049 : Int) * ((1 * 2 ^ 400 : Nat) : Int) = (286296538826363851573635384872112956750699004229488638011511828632984505850685587846172498883230431111426249049 : Int) * ((1 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G005082P05AtanP4 * (q11EdgeS003G005082P05AtanDown ^ 2)) = q11EdgeS003G005082P05AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G005082P05AtanDown ^ 2) 4 q11EdgeS003G005082P05AtanP4 q11EdgeS003G005082P05AtanP5 q11EdgeS003G005082P05AtanP4_exact hBridge19
private theorem root158SharedFracBridge_dc0662d5961ee1d4 : q11EdgeS003G005082P05AtanP6 = N3.frac (3533290267958312577798432850725549094563364909060786378912148837690739189405781567126058409525747696650462255800280353675130615383441) (((1 * 2 ^ 480 : Nat) : Int)) := by simp only [q11EdgeS003G005082P05AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G005082P05AtanP6_exact : (q11EdgeS003G005082P05AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS003G005082P05AtanP6 := by
  have hBridge1 : q11EdgeS003G005082P05AtanP6 = N3.frac (3533290267958312577798432850725549094563364909060786378912148837690739189405781567126058409525747696650462255800280353675130615383441) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_dc0662d5961ee1d4
  have hBridge2 : q11EdgeS003G005082P05AtanP5 = N3.frac (286296538826363851573635384872112956750699004229488638011511828632984505850685587846172498883230431111426249049) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_d83e3580888388e0
  have hBridge3 : q11EdgeS003G005082P05AtanDown = N3.frac (-111091699253) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-111091699253 : Int) * (-111091699253 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (12341365642919000758009 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS003G005082P05AtanDown * q11EdgeS003G005082P05AtanDown) = N3.frac (12341365642919000758009) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G005082P05AtanDown ^ 2) = (q11EdgeS003G005082P05AtanDown * q11EdgeS003G005082P05AtanDown) := pow_two q11EdgeS003G005082P05AtanDown
  have hBridge10 : (q11EdgeS003G005082P05AtanDown ^ 2) = N3.frac (12341365642919000758009) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (286296538826363851573635384872112956750699004229488638011511828632984505850685587846172498883230431111426249049 : Int) * (12341365642919000758009 : Int) * (((1 * 2 ^ 480 : Nat) : Int) : Int) = (3533290267958312577798432850725549094563364909060786378912148837690739189405781567126058409525747696650462255800280353675130615383441 : Int) * ((1 * 2 ^ 400 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G005082P05AtanP5 * (q11EdgeS003G005082P05AtanDown ^ 2)) = N3.frac (3533290267958312577798432850725549094563364909060786378912148837690739189405781567126058409525747696650462255800280353675130615383441) (((1 * 2 ^ 480 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (3533290267958312577798432850725549094563364909060786378912148837690739189405781567126058409525747696650462255800280353675130615383441 : Int) * ((1 * 2 ^ 480 : Nat) : Int) = (3533290267958312577798432850725549094563364909060786378912148837690739189405781567126058409525747696650462255800280353675130615383441 : Int) * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G005082P05AtanP5 * (q11EdgeS003G005082P05AtanDown ^ 2)) = q11EdgeS003G005082P05AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G005082P05AtanDown ^ 2) 5 q11EdgeS003G005082P05AtanP5 q11EdgeS003G005082P05AtanP6 q11EdgeS003G005082P05AtanP5_exact hBridge19
def q11EdgeS003G005082P05AtanSeries : QI := ⟨((-15568787083359770446644064361386546006940046229876172966423295721582165589313902438714614407866151965315499292788469077398087866102338304705582435715956424147117 : Rat) / (45045 * 2 ^ 520)), ((-15568787083216431125001716965186349295600957952903731680929576609286259477801483506893742659846665143654277800044384256431017491363819765401832481507396075028307 : Rat) / (45045 * 2 ^ 520))⟩
def q11EdgeS003G005082P05AtanShifted : QI := ⟨((2127452208512741593654205417586227884343913814770633324481964077098505111537735831241953580037474873768065345399838422731511646631259503138975988138155132609611772699750940899 : Rat) / (4295825958251953125 * 2 ^ 520)), ((2127452208526411496641835518485044949196671077808034775875627562185981966212894573988295718396128346528178316873311021894187760435613960474832627443079867234412206536151285533 : Rat) / (4295825958251953125 * 2 ^ 520))⟩
def q11EdgeS003G005082P05AtanPositive : QI := ⟨((21033920769934085433331133109380353507732761736123891782012154764486635187971807078620310229303759004958498509124542072516041455024118134932271144535535076909072713195994726627 : Rat) / (4295825958251953125 * 2 ^ 520)), ((21033920769947755336392488150245511427852891064108092835311617570056116969368103251204597541091936760380969931252424848058148414171735563967432879501014515298916738795026792221 : Rat) / (4295825958251953125 * 2 ^ 520))⟩
def q11EdgeS003G005082P05AtanValue : QI := ⟨((1568467907523 : Rat) / 1099511627776), ((1568467907525 : Rat) / 1099511627776)⟩
private theorem root158SharedFracBridge_c82f5596932691a7 : q11EdgeS003G005082P05AtanSeries.lo = N3.frac (-15568787083359770446644064361386546006940046229876172966423295721582165589313902438714614407866151965315499292788469077398087866102338304705582435715956424147117) (((45045 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS003G005082P05AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_e0798ae8172af7ab : q11EdgeS003G005082P05AtanSeries.hi = N3.frac (-15568787083216431125001716965186349295600957952903731680929576609286259477801483506893742659846665143654277800044384256431017491363819765401832481507396075028307) (((45045 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS003G005082P05AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G005082P05AtanSeries_exact : atser q11EdgeS003G005082P05AtanRatio = q11EdgeS003G005082P05AtanSeries := by
  refine q11Atser082_exact q11EdgeS003G005082P05AtanRatio q11EdgeS003G005082P05AtanDown q11EdgeS003G005082P05AtanUp q11EdgeS003G005082P05AtanH0 q11EdgeS003G005082P05AtanP6 q11EdgeS003G005082P05AtanSeries
    q11EdgeS003G005082P05AtanDown_exact q11EdgeS003G005082P05AtanUp_exact q11EdgeS003G005082P05AtanH0_exact q11EdgeS003G005082P05AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G005082P05AtanDown = N3.frac (-111091699253) (1099511627776) := rfl
  have hBridge5 : q11EdgeS003G005082P05AtanUp = N3.frac (-27772924813) (274877906944) := rfl
  have hBridge6 : q11EdgeS003G005082P05AtanH0 = N3.frac (8917234018185901013484283567226128709390794550035588312426798310284039534110434511914820943364582285850854389714454505006973) (((3465 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_042d9b72ceffc3ce
  have hBridge7 : q11EdgeS003G005082P05AtanP6 = N3.frac (3533290267958312577798432850725549094563364909060786378912148837690739189405781567126058409525747696650462255800280353675130615383441) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_dc0662d5961ee1d4
  have hInt8 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : (-111091699253 : Int) * 1 < (0 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 111091699252 rfl
  have hBridge11 : q11EdgeS003G005082P05AtanDown < (0 : Rat) := by simpa only [hBridge4, hBridge1] using N3.lt hInt8 hInt9 hInt10
  have hInt12 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt14 : (((3465 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt15 : (-111091699253 : Int) * (8917234018185901013484283567226128709390794550035588312426798310284039534110434511914820943364582285850854389714454505006973 : Int) * (((3465 * 2 ^ 440 : Nat) : Int) : Int) = (-990630679716928848034823927692455098027111184999265037251039680463763096929358625686793133393603921231714393075253036417185627183891169 : Int) * 1099511627776 * ((3465 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS003G005082P05AtanDown * q11EdgeS003G005082P05AtanH0) = N3.frac (-990630679716928848034823927692455098027111184999265037251039680463763096929358625686793133393603921231714393075253036417185627183891169) (((3465 * 2 ^ 440 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (-q11EdgeS003G005082P05AtanDown) = N3.frac (111091699253) (1099511627776) := (congrArg (fun a : Rat => -a) hBridge4).trans (N3.neg (-111091699253) (1099511627776))
  have hInt18 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (111091699253 : Int) * (3533290267958312577798432850725549094563364909060786378912148837690739189405781567126058409525747696650462255800280353675130615383441 : Int) * (((1 * 2 ^ 520 : Nat) : Int) : Int) = (392519219821576643234150667107518142856519791829074575101787339984713109052728089634579112370345873476250628384792699883562083589670042848269573 : Int) * 1099511627776 * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge22 : ((-q11EdgeS003G005082P05AtanDown) * q11EdgeS003G005082P05AtanP6) = N3.frac (392519219821576643234150667107518142856519791829074575101787339984713109052728089634579112370345873476250628384792699883562083589670042848269573) (((1 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hBridge23 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt24 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt27 : (13 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (392519219821576643234150667107518142856519791829074575101787339984713109052728089634579112370345873476250628384792699883562083589670042848269573 : Int) * 1 * (((13 * 2 ^ 520 : Nat) : Int) : Int) = (392519219821576643234150667107518142856519791829074575101787339984713109052728089634579112370345873476250628384792699883562083589670042848269573 : Int) * ((1 * 2 ^ 520 : Nat) : Int) * (13 : Int) := rfl
  have hBridge29 : (((-q11EdgeS003G005082P05AtanDown) * q11EdgeS003G005082P05AtanP6) / (13 : Rat)) = N3.frac (392519219821576643234150667107518142856519791829074575101787339984713109052728089634579112370345873476250628384792699883562083589670042848269573) (((13 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge22 hBridge23).trans (N3.div hInt24 hInt27 hInt25 hInt26 hInt28)
  have hInt30 : (((3465 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt32 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt33 : ((-990630679716928848034823927692455098027111184999265037251039680463763096929358625686793133393603921231714393075253036417185627183891169 : Int) * ((13 * 2 ^ 520 : Nat) : Int) - (392519219821576643234150667107518142856519791829074575101787339984713109052728089634579112370345873476250628384792699883562083589670042848269573 : Int) * ((3465 * 2 ^ 440 : Nat) : Int)) * (((45045 * 2 ^ 520 : Nat) : Int) : Int) = (-15568787083359770446644064361386546006940046229876172966423295721582165589313902438714614407866151965315499292788469077398087866102338304705582435715956424147117 : Int) * ((3465 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge34 : ((q11EdgeS003G005082P05AtanDown * q11EdgeS003G005082P05AtanH0) - (((-q11EdgeS003G005082P05AtanDown) * q11EdgeS003G005082P05AtanP6) / (13 : Rat))) = N3.frac (-15568787083359770446644064361386546006940046229876172966423295721582165589313902438714614407866151965315499292788469077398087866102338304705582435715956424147117) (((45045 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge29).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (((3465 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt36 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt37 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt38 : ((-990630679716928848034823927692455098027111184999265037251039680463763096929358625686793133393603921231714393075253036417185627183891169 : Int) * ((13 * 2 ^ 520 : Nat) : Int) + (392519219821576643234150667107518142856519791829074575101787339984713109052728089634579112370345873476250628384792699883562083589670042848269573 : Int) * ((3465 * 2 ^ 440 : Nat) : Int)) * (((45045 * 2 ^ 520 : Nat) : Int) : Int) = (-15568787083357050288450700835248933342816991129146177284265920234776710203047808376868879002204984332066772795885278660543381252692145219466306022319017916006227 : Int) * ((3465 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge39 : ((q11EdgeS003G005082P05AtanDown * q11EdgeS003G005082P05AtanH0) + (((-q11EdgeS003G005082P05AtanDown) * q11EdgeS003G005082P05AtanP6) / (13 : Rat))) = N3.frac (-15568787083357050288450700835248933342816991129146177284265920234776710203047808376868879002204984332066772795885278660543381252692145219466306022319017916006227) (((45045 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge29).trans (N3.add hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt43 : ((-27772924813 : Int) * 1099511627776 - (-111091699253 : Int) * 274877906944) * (1099511627776 : Int) = (1 : Int) * 274877906944 * 1099511627776 := rfl
  have hBridge44 : (q11EdgeS003G005082P05AtanUp - q11EdgeS003G005082P05AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt46 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt48 : ((-15568787083357050288450700835248933342816991129146177284265920234776710203047808376868879002204984332066772795885278660543381252692145219466306022319017916006227 : Int) * 1099511627776 + (1 : Int) * ((45045 * 2 ^ 520 : Nat) : Int)) * (((45045 * 2 ^ 520 : Nat) : Int) : Int) = (-15568787083216431125001716965186349295600957952903731680929576609286259477801483506893742659846665143654277800044384256431017491363819765401832481507396075028307 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) * 1099511627776 := rfl
  have hBridge49 : (((q11EdgeS003G005082P05AtanDown * q11EdgeS003G005082P05AtanH0) + (((-q11EdgeS003G005082P05AtanDown) * q11EdgeS003G005082P05AtanP6) / (13 : Rat))) + (q11EdgeS003G005082P05AtanUp - q11EdgeS003G005082P05AtanDown)) = N3.frac (-15568787083216431125001716965186349295600957952903731680929576609286259477801483506893742659846665143654277800044384256431017491363819765401832481507396075028307) (((45045 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge39 hBridge44).trans (N3.add hInt45 hInt46 hInt47 hInt48)
  have hInt50 : (2 : Nat) * 6 + 1 = 13 := rfl
  have hBridge51 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt50
  have hBridge52 : q11EdgeS003G005082P05AtanSeries.lo = N3.frac (-15568787083359770446644064361386546006940046229876172966423295721582165589313902438714614407866151965315499292788469077398087866102338304705582435715956424147117) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_c82f5596932691a7
  have hBridge53 : q11EdgeS003G005082P05AtanSeries.hi = N3.frac (-15568787083216431125001716965186349295600957952903731680929576609286259477801483506893742659846665143654277800044384256431017491363819765401832481507396075028307) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_e0798ae8172af7ab
  have hInt54 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt55 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt56 : (-15568787083359770446644064361386546006940046229876172966423295721582165589313902438714614407866151965315499292788469077398087866102338304705582435715956424147117 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) = (-15568787083359770446644064361386546006940046229876172966423295721582165589313902438714614407866151965315499292788469077398087866102338304705582435715956424147117 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge57 : ((q11EdgeS003G005082P05AtanDown * q11EdgeS003G005082P05AtanH0) - (((-q11EdgeS003G005082P05AtanDown) * q11EdgeS003G005082P05AtanP6) / (13 : Rat))) = q11EdgeS003G005082P05AtanSeries.lo := by simpa only [hBridge34, hBridge52] using N3.eq hInt54 hInt55 hInt56
  have hInt58 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt59 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt60 : (-15568787083216431125001716965186349295600957952903731680929576609286259477801483506893742659846665143654277800044384256431017491363819765401832481507396075028307 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) = (-15568787083216431125001716965186349295600957952903731680929576609286259477801483506893742659846665143654277800044384256431017491363819765401832481507396075028307 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge61 : (((q11EdgeS003G005082P05AtanDown * q11EdgeS003G005082P05AtanH0) + (((-q11EdgeS003G005082P05AtanDown) * q11EdgeS003G005082P05AtanP6) / (13 : Rat))) + (q11EdgeS003G005082P05AtanUp - q11EdgeS003G005082P05AtanDown)) = q11EdgeS003G005082P05AtanSeries.hi := by simpa only [hBridge49, hBridge53] using N3.eq hInt58 hInt59 hInt60
  simp only [q11QIFields082, q11AtserFinish082, abs_of_neg hBridge11, nAtan, hBridge51]
  exact ⟨hBridge57, hBridge61⟩
private theorem root158SharedFracBridge_86ddd0c21484bdd7 : q11EdgeS003G005082P05AtanShifted.lo = N3.frac (2127452208512741593654205417586227884343913814770633324481964077098505111537735831241953580037474873768065345399838422731511646631259503138975988138155132609611772699750940899) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS003G005082P05AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_f61d714b6d27ebb3 : q11EdgeS003G005082P05AtanShifted.hi = N3.frac (2127452208526411496641835518485044949196671077808034775875627562185981966212894573988295718396128346528178316873311021894187760435613960474832627443079867234412206536151285533) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS003G005082P05AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G005082P05AtanShifted_exact : atanS q11EdgeS003G005082P05AtanReduced = q11EdgeS003G005082P05AtanShifted := by
  refine q11AtanS082_exact q11EdgeS003G005082P05AtanReduced q11EdgeS003G005082P05AtanRatio q11EdgeS003G005082P05AtanIndex q11EdgeS003G005082P05AtanSeries q11EdgeS003G005082P05AtanShifted
    q11EdgeS003G005082P05AtanIndex_exact q11EdgeS003G005082P05AtanRatio_exact q11EdgeS003G005082P05AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt4 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge5 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt4
  have hBridge6 : (atTab 1).lo = N3.frac (244978663126864154172) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge7 : (atTab 1).hi = N3.frac (244978663126864154174) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge8 : q11EdgeS003G005082P05AtanSeries.lo = N3.frac (-15568787083359770446644064361386546006940046229876172966423295721582165589313902438714614407866151965315499292788469077398087866102338304705582435715956424147117) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_c82f5596932691a7
  have hBridge9 : q11EdgeS003G005082P05AtanSeries.hi = N3.frac (-15568787083216431125001716965186349295600957952903731680929576609286259477801483506893742659846665143654277800044384256431017491363819765401832481507396075028307) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_e0798ae8172af7ab
  have hInt10 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt12 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt13 : ((244978663126864154172 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) + (-15568787083359770446644064361386546006940046229876172966423295721582165589313902438714614407866151965315499292788469077398087866102338304705582435715956424147117 : Int) * 1000000000000000000000) * (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) = (2127452208512741593654205417586227884343913814770633324481964077098505111537735831241953580037474873768065345399838422731511646631259503138975988138155132609611772699750940899 : Int) * 1000000000000000000000 * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge14 : ((atTab 1).lo + q11EdgeS003G005082P05AtanSeries.lo) = N3.frac (2127452208512741593654205417586227884343913814770633324481964077098505111537735831241953580037474873768065345399838422731511646631259503138975988138155132609611772699750940899) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge6 hBridge8).trans (N3.add hInt10 hInt11 hInt12 hInt13)
  have hInt15 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt17 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt18 : ((244978663126864154174 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) + (-15568787083216431125001716965186349295600957952903731680929576609286259477801483506893742659846665143654277800044384256431017491363819765401832481507396075028307 : Int) * 1000000000000000000000) * (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) = (2127452208526411496641835518485044949196671077808034775875627562185981966212894573988295718396128346528178316873311021894187760435613960474832627443079867234412206536151285533 : Int) * 1000000000000000000000 * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge19 : ((atTab 1).hi + q11EdgeS003G005082P05AtanSeries.hi) = N3.frac (2127452208526411496641835518485044949196671077808034775875627562185981966212894573988295718396128346528178316873311021894187760435613960474832627443079867234412206536151285533) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge7 hBridge9).trans (N3.add hInt15 hInt16 hInt17 hInt18)
  have hBridge20 : q11EdgeS003G005082P05AtanShifted.lo = N3.frac (2127452208512741593654205417586227884343913814770633324481964077098505111537735831241953580037474873768065345399838422731511646631259503138975988138155132609611772699750940899) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_86ddd0c21484bdd7
  have hBridge21 : q11EdgeS003G005082P05AtanShifted.hi = N3.frac (2127452208526411496641835518485044949196671077808034775875627562185981966212894573988295718396128346528178316873311021894187760435613960474832627443079867234412206536151285533) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_f61d714b6d27ebb3
  have hInt22 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt23 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt24 : (2127452208512741593654205417586227884343913814770633324481964077098505111537735831241953580037474873768065345399838422731511646631259503138975988138155132609611772699750940899 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) = (2127452208512741593654205417586227884343913814770633324481964077098505111537735831241953580037474873768065345399838422731511646631259503138975988138155132609611772699750940899 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge25 : ((atTab 1).lo + q11EdgeS003G005082P05AtanSeries.lo) = q11EdgeS003G005082P05AtanShifted.lo := by simpa only [hBridge14, hBridge20] using N3.eq hInt22 hInt23 hInt24
  have hInt26 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt27 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt28 : (2127452208526411496641835518485044949196671077808034775875627562185981966212894573988295718396128346528178316873311021894187760435613960474832627443079867234412206536151285533 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) = (2127452208526411496641835518485044949196671077808034775875627562185981966212894573988295718396128346528178316873311021894187760435613960474832627443079867234412206536151285533 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge29 : ((atTab 1).hi + q11EdgeS003G005082P05AtanSeries.hi) = q11EdgeS003G005082P05AtanShifted.hi := by simpa only [hBridge19, hBridge21] using N3.eq hInt26 hInt27 hInt28
  simp only [q11QIFields082, q11EdgeS003G005082P05AtanIndex, add]
  exact ⟨hBridge25, hBridge29⟩
private theorem root158SharedFracBridge_bd0cbe9af2cef03c : q11EdgeS003G005082P05AtanPositive.lo = N3.frac (21033920769934085433331133109380353507732761736123891782012154764486635187971807078620310229303759004958498509124542072516041455024118134932271144535535076909072713195994726627) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS003G005082P05AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_ae43356c33935b93 : q11EdgeS003G005082P05AtanPositive.hi = N3.frac (21033920769947755336392488150245511427852891064108092835311617570056116969368103251204597541091936760380969931252424848058148414171735563967432879501014515298916738795026792221) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS003G005082P05AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G005082P05AtanPositive_exact : atanP q11EdgeS003G005082P05AtanMagnitude = q11EdgeS003G005082P05AtanPositive := by
  refine q11AtanP082_exact q11EdgeS003G005082P05AtanMagnitude q11EdgeS003G005082P05AtanReduced q11EdgeS003G005082P05AtanShifted q11EdgeS003G005082P05AtanPositive
    q11EdgeS003G005082P05AtanReduced_exact q11EdgeS003G005082P05AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G005082P05AtanMagnitude = N3.frac (38046051477414630557) (5527813252500000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (5527813252500000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 5527813252499999999 rfl
  have hInt7 : (1 : Int) * 5527813252500000000 < (38046051477414630557 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 32518238224914630556 rfl
  have hBridge8 : (1 : Rat) < q11EdgeS003G005082P05AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS003G005082P05AtanShifted.lo = N3.frac (2127452208512741593654205417586227884343913814770633324481964077098505111537735831241953580037474873768065345399838422731511646631259503138975988138155132609611772699750940899) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_86ddd0c21484bdd7
  have hBridge24 : q11EdgeS003G005082P05AtanShifted.hi = N3.frac (2127452208526411496641835518485044949196671077808034775875627562185981966212894573988295718396128346528178316873311021894187760435613960474832627443079867234412206536151285533) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_f61d714b6d27ebb3
  have hInt25 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt32 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt33 : ((157079632679489661923 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) - (2127452208526411496641835518485044949196671077808034775875627562185981966212894573988295718396128346528178316873311021894187760435613960474832627443079867234412206536151285533 : Int) * 100000000000000000000) * (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) = (21033920769934085433331133109380353507732761736123891782012154764486635187971807078620310229303759004958498509124542072516041455024118134932271144535535076909072713195994726627 : Int) * 100000000000000000000 * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS003G005082P05AtanShifted.hi) = N3.frac (21033920769934085433331133109380353507732761736123891782012154764486635187971807078620310229303759004958498509124542072516041455024118134932271144535535076909072713195994726627) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt42 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt43 : ((314159265358979323847 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) - (2127452208512741593654205417586227884343913814770633324481964077098505111537735831241953580037474873768065345399838422731511646631259503138975988138155132609611772699750940899 : Int) * 200000000000000000000) * (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) = (21033920769947755336392488150245511427852891064108092835311617570056116969368103251204597541091936760380969931252424848058148414171735563967432879501014515298916738795026792221 : Int) * 200000000000000000000 * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS003G005082P05AtanShifted.lo) = N3.frac (21033920769947755336392488150245511427852891064108092835311617570056116969368103251204597541091936760380969931252424848058148414171735563967432879501014515298916738795026792221) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS003G005082P05AtanPositive.lo = N3.frac (21033920769934085433331133109380353507732761736123891782012154764486635187971807078620310229303759004958498509124542072516041455024118134932271144535535076909072713195994726627) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_bd0cbe9af2cef03c
  have hBridge46 : q11EdgeS003G005082P05AtanPositive.hi = N3.frac (21033920769947755336392488150245511427852891064108092835311617570056116969368103251204597541091936760380969931252424848058148414171735563967432879501014515298916738795026792221) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_ae43356c33935b93
  have hInt47 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt48 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt49 : (21033920769934085433331133109380353507732761736123891782012154764486635187971807078620310229303759004958498509124542072516041455024118134932271144535535076909072713195994726627 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) = (21033920769934085433331133109380353507732761736123891782012154764486635187971807078620310229303759004958498509124542072516041455024118134932271144535535076909072713195994726627 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS003G005082P05AtanShifted.hi) = q11EdgeS003G005082P05AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt52 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt53 : (21033920769947755336392488150245511427852891064108092835311617570056116969368103251204597541091936760380969931252424848058148414171735563967432879501014515298916738795026792221 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) = (21033920769947755336392488150245511427852891064108092835311617570056116969368103251204597541091936760380969931252424848058148414171735563967432879501014515298916738795026792221 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS003G005082P05AtanShifted.lo) = q11EdgeS003G005082P05AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS003G005082P05AtanValue_exact : atanI q11EdgeS003G005082P05AtanArgument = q11EdgeS003G005082P05AtanValue := by
  refine q11AtanI082_exact q11EdgeS003G005082P05AtanArgument q11EdgeS003G005082P05AtanMagnitude q11EdgeS003G005082P05AtanPositive q11EdgeS003G005082P05AtanValue
    q11EdgeS003G005082P05AtanMagnitude_exact q11EdgeS003G005082P05AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G005082P05AtanArgument = N3.frac (38046051477414630557) (5527813252500000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (5527813252500000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 5527813252499999999 rfl
  have hInt7 : (0 : Int) * 5527813252500000000 ≤ (38046051477414630557 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 38046051477414630557 rfl
  have hBridge8 : (0 : Rat) ≤ q11EdgeS003G005082P05AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS003G005082P05AtanPositive.lo = N3.frac (21033920769934085433331133109380353507732761736123891782012154764486635187971807078620310229303759004958498509124542072516041455024118134932271144535535076909072713195994726627) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_bd0cbe9af2cef03c
  have hBridge10 : q11EdgeS003G005082P05AtanPositive.hi = N3.frac (21033920769947755336392488150245511427852891064108092835311617570056116969368103251204597541091936760380969931252424848058148414171735563967432879501014515298916738795026792221) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_ae43356c33935b93
  have hInt11 : 0 < ((4295825958251953125 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt12 : (1568467907523 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) ≤ (21033920769934085433331133109380353507732761736123891782012154764486635187971807078620310229303759004958498509124542072516041455024118134932271144535535076909072713195994726627 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 8554412587513410671235156641867628656439396028378859230715941523303469660667185656084007176885132446254065595543183309146883111692212677817804328315733212872957197164899991552 rfl
  have hInt13 : (21033920769934085433331133109380353507732761736123891782012154764486635187971807078620310229303759004958498509124542072516041455024118134932271144535535076909072713195994726627 : Int) * 1099511627776 < ((1568467907523 : Int)+1) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 6190575405754760382239256347492291724720468068022126113511544444285565025237670876387682953996902829632103473109411030714136020418728075190914024210610979127042802835100008447 rfl
  have hBridge14 : (rdn q11EdgeS003G005082P05AtanPositive.lo) = N3.frac (1568467907523) 1099511627776 := root129_rdn_cert (1568467907523 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((4295825958251953125 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt16 : ((1568467907525 : Int)-1) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) < (21033920769947755336392488150245511427852891064108092835311617570056116969368103251204597541091936760380969931252424848058148414171735563967432879501014515298916738795026792221 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 8839641960775846199673527727089687150825420856123958824557167687532233830310695868694874223398661083037912699705452450380236850140116276131678448065098074013317128443444330495 rfl
  have hInt17 : (21033920769947755336392488150245511427852891064108092835311617570056116969368103251204597541091936760380969931252424848058148414171735563967432879501014515298916738795026792221 : Int) * 1099511627776 ≤ (1568467907525 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 5905346032492324853800885262270233230334443240277026519670318280056800855594160663776815907483374192848256368947141889480782281970824476877039904461246117986682871556555669504 rfl
  have hBridge18 : (rup q11EdgeS003G005082P05AtanPositive.hi) = N3.frac (1568467907525) 1099511627776 := root129_rup_cert (1568467907525 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS003G005082P05AtanValue.lo = N3.frac (1568467907523) (1099511627776) := rfl
  have hBridge20 : q11EdgeS003G005082P05AtanValue.hi = N3.frac (1568467907525) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1568467907523 : Int) * 1099511627776 = (1568467907523 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn q11EdgeS003G005082P05AtanPositive.lo) = q11EdgeS003G005082P05AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1568467907525 : Int) * 1099511627776 = (1568467907525 : Int) * 1099511627776 := rfl
  have hBridge28 : (rup q11EdgeS003G005082P05AtanPositive.hi) = q11EdgeS003G005082P05AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS003G005082P05 : EV := ⟨⟨((-154033383313 : Rat) / 274877906944), ((-616133533249 : Rat) / 1099511627776)⟩, ⟨((231494911389 : Rat) / 549755813888), ((462989822779 : Rat) / 1099511627776)⟩, ⟨((1568467907523 : Rat) / 1099511627776), ((1568467907525 : Rat) / 1099511627776)⟩⟩
theorem q11EdgeS003G005082P05AtU_exact : edge q11EdgeS003G005082P05U q11EdgeS003G005082Y = q11EdgeS003G005082P05 := by
  refine q11Edge082_exact q11EdgeS003G005082P05U q11EdgeS003G005082Y q11EdgeS003G005082P05LogArgument q11EdgeS003G005082P05AtanArgument q11EdgeS003G005082P05LogValue q11EdgeS003G005082P05AtanValue q11EdgeS003G005082P05
    q11EdgeS003G005082P05LogArgument_exact q11EdgeS003G005082P05AtanArgument_exact q11EdgeS003G005082P05LogValue_exact q11EdgeS003G005082P05AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G005082P05U = N3.frac (38046051477414630557) (25233075031784402500) := rfl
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
  have hInt18 : (0 : Int) * 25233075031784402500 ≤ (38046051477414630557 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 38046051477414630557 rfl
  have hBridge19 : (0 : Rat) ≤ q11EdgeS003G005082P05U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt21 : 0 < (10093230012713761 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 10093230012713760 rfl
  have hInt22 : (0 : Int) * 10093230012713761 ≤ (2211125301000000 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2211125301000000 rfl
  have hBridge23 : (0 : Rat) ≤ q11EdgeS003G005082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS003G005082P05LogValue.lo = N3.frac (231494911389) (274877906944) := rfl
  have hBridge25 : q11EdgeS003G005082P05LogValue.hi = N3.frac (462989822779) (549755813888) := rfl
  have hInt26 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) * (231494911389 : Int) * (549755813888 : Int) = (231494911389 : Int) * 2 * 274877906944 := rfl
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS003G005082P05LogValue.lo) = N3.frac (231494911389) (549755813888) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1 : Int) * (462989822779 : Int) * (1099511627776 : Int) = (462989822779 : Int) * 2 * 549755813888 := rfl
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS003G005082P05LogValue.hi) = N3.frac (462989822779) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS003G005082P05AtanValue.lo = N3.frac (1568467907523) (1099511627776) := rfl
  have hBridge37 : q11EdgeS003G005082P05AtanValue.hi = N3.frac (1568467907525) (1099511627776) := rfl
  have hInt38 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : ((231494911389 : Int) * 1 - (1 : Int) * 549755813888) * (549755813888 : Int) = (-318260902499 : Int) * 549755813888 * 1 := rfl
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G005082P05LogValue.lo) - (1 : Rat)) = N3.frac (-318260902499) (549755813888) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (25233075031784402500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt44 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (13872029700995605665331281920000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (38046051477414630557 : Int) * (-318260902499 : Int) * (13872029700995605665331281920000 : Int) = (-12108570679725392636297483061943 : Int) * 25233075031784402500 * 549755813888 := rfl
  have hBridge47 : (q11EdgeS003G005082P05U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G005082P05LogValue.lo) - (1 : Rat))) = N3.frac (-12108570679725392636297483061943) (13872029700995605665331281920000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (10093230012713761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt50 : (173400371262445070816641024 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (2211125301000000 : Int) * (1568467907523 : Int) * (173400371262445070816641024 : Int) = (54188735533291149053484375 : Int) * 10093230012713761 * 1099511627776 := rfl
  have hBridge52 : (q11EdgeS003G005082Y * q11EdgeS003G005082P05AtanValue.lo) = N3.frac (54188735533291149053484375) (173400371262445070816641024) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (13872029700995605665331281920000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (173400371262445070816641024 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt55 : (13872029700995605665331281920000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt56 : ((-12108570679725392636297483061943 : Int) * 173400371262445070816641024 + (54188735533291149053484375 : Int) * 13872029700995605665331281920000) * (13872029700995605665331281920000 : Int) = (-7773471837062100712018733061943 : Int) * 13872029700995605665331281920000 * 173400371262445070816641024 := rfl
  have hBridge57 : ((q11EdgeS003G005082P05U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G005082P05LogValue.lo) - (1 : Rat))) + (q11EdgeS003G005082Y * q11EdgeS003G005082P05AtanValue.lo)) = N3.frac (-7773471837062100712018733061943) (13872029700995605665331281920000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt59 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt60 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt61 : ((462989822779 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (-636521804997 : Int) * 1099511627776 * 1 := rfl
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G005082P05LogValue.hi) - (1 : Rat)) = N3.frac (-636521804997) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (25233075031784402500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt64 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt65 : (27744059401991211330662563840000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt66 : (38046051477414630557 : Int) * (-636521804997 : Int) * (27744059401991211330662563840000 : Int) = (-24217141359412739221117551493329 : Int) * 25233075031784402500 * 1099511627776 := rfl
  have hBridge67 : (q11EdgeS003G005082P05U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G005082P05LogValue.hi) - (1 : Rat))) = N3.frac (-24217141359412739221117551493329) (27744059401991211330662563840000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (10093230012713761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : (173400371262445070816641024 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt71 : (2211125301000000 : Int) * (1568467907525 : Int) * (173400371262445070816641024 : Int) = (54188735533360246719140625 : Int) * 10093230012713761 * 1099511627776 := rfl
  have hBridge72 : (q11EdgeS003G005082Y * q11EdgeS003G005082P05AtanValue.hi) = N3.frac (54188735533360246719140625) (173400371262445070816641024) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (27744059401991211330662563840000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (173400371262445070816641024 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (27744059401991211330662563840000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : ((-24217141359412739221117551493329 : Int) * 173400371262445070816641024 + (54188735533360246719140625 : Int) * 27744059401991211330662563840000) * (27744059401991211330662563840000 : Int) = (-15546943674075099746055051493329 : Int) * 27744059401991211330662563840000 * 173400371262445070816641024 := rfl
  have hBridge77 : ((q11EdgeS003G005082P05U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G005082P05LogValue.hi) - (1 : Rat))) + (q11EdgeS003G005082Y * q11EdgeS003G005082P05AtanValue.hi)) = N3.frac (-15546943674075099746055051493329) (27744059401991211330662563840000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (13872029700995605665331281920000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt79 : (-616133533252 : Int) * 13872029700995605665331281920000 ≤ (-7773471837062100712018733061943 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 12064221236505176509929836511232 rfl
  have hInt80 : (-7773471837062100712018733061943 : Int) * 1099511627776 < ((-616133533252 : Int)+1) * 13872029700995605665331281920000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1807808464490429155401445408767 rfl
  have hBridge81 : (rdn ((q11EdgeS003G005082P05U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G005082P05LogValue.lo) - (1 : Rat))) + (q11EdgeS003G005082Y * q11EdgeS003G005082P05AtanValue.lo))) = N3.frac (-616133533252) 1099511627776 := root129_rdn_cert (-616133533252 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (27744059401991211330662563840000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt83 : ((-616133533249 : Int)-1) * 27744059401991211330662563840000 < (-15546943674075099746055051493329 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 22628189554005620305219284893695 rfl
  have hInt84 : (-15546943674075099746055051493329 : Int) * 1099511627776 ≤ (-616133533249 : Int) * 27744059401991211330662563840000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 5115869847985591025443278946304 rfl
  have hBridge85 : (rup ((q11EdgeS003G005082P05U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G005082P05LogValue.hi) - (1 : Rat))) + (q11EdgeS003G005082Y * q11EdgeS003G005082P05AtanValue.hi))) = N3.frac (-616133533249) 1099511627776 := root129_rup_cert (-616133533249 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS003G005082P05.g.lo = N3.frac (-154033383313) (274877906944) := rfl
  have hInt87 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (-616133533252 : Int) * 274877906944 = (-154033383313 : Int) * 1099511627776 := rfl
  have hBridge90 : (rdn ((q11EdgeS003G005082P05U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G005082P05LogValue.lo) - (1 : Rat))) + (q11EdgeS003G005082Y * q11EdgeS003G005082P05AtanValue.lo))) = q11EdgeS003G005082P05.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS003G005082P05.g.hi = N3.frac (-616133533249) (1099511627776) := rfl
  have hInt92 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (-616133533249 : Int) * 1099511627776 = (-616133533249 : Int) * 1099511627776 := rfl
  have hBridge95 : (rup ((q11EdgeS003G005082P05U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G005082P05LogValue.hi) - (1 : Rat))) + (q11EdgeS003G005082Y * q11EdgeS003G005082P05AtanValue.hi))) = q11EdgeS003G005082P05.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS003G005082P05.l.lo = N3.frac (231494911389) (549755813888) := rfl
  have hInt97 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (231494911389 : Int) * 549755813888 = (231494911389 : Int) * 549755813888 := rfl
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS003G005082P05LogValue.lo) = q11EdgeS003G005082P05.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS003G005082P05.l.hi = N3.frac (462989822779) (1099511627776) := rfl
  have hInt102 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (462989822779 : Int) * 1099511627776 = (462989822779 : Int) * 1099511627776 := rfl
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS003G005082P05LogValue.hi) = q11EdgeS003G005082P05.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS003G005082P05.a.lo = N3.frac (1568467907523) (1099511627776) := rfl
  have hInt107 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (1568467907523 : Int) * 1099511627776 = (1568467907523 : Int) * 1099511627776 := rfl
  have hBridge110 : q11EdgeS003G005082P05AtanValue.lo = q11EdgeS003G005082P05.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS003G005082P05.a.hi = N3.frac (1568467907525) (1099511627776) := rfl
  have hInt112 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt113 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt114 : (1568467907525 : Int) * 1099511627776 = (1568467907525 : Int) * 1099511627776 := rfl
  have hBridge115 : q11EdgeS003G005082P05AtanValue.hi = q11EdgeS003G005082P05.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS003G005082P05_exact : edge (q11EdgeS003G005082X - pinnedEdge 5) q11EdgeS003G005082Y = q11EdgeS003G005082P05 := by
  rw [q11EdgeS003G005082P05U_exact]
  exact q11EdgeS003G005082P05AtU_exact

end Li2Lean.P0.Q11Data
end
