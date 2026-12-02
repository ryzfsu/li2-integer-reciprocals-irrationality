/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
import N3IntBridge
public import Li2Lean.P0.Q11CA.Contour.LiteralState082.S000G008.Coordinates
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
def q11EdgeS000G008082P03U : Rat := ((2226708813601054931751 : Rat) / 1250053130029598901250)
def q11EdgeS000G008082P03LogArgument : Rat := ((4958580414553892094171803724108199267926001 : Rat) / 1562632827896797298305122919955207251562500)
def q11EdgeS000G008082P03AtanArgument : Rat := ((2226708813601054931751 : Rat) / 18662100237500000000)
theorem q11EdgeS000G008082P03U_exact : q11EdgeS000G008082X - pinnedEdge 3 = q11EdgeS000G008082P03U := by
  have hBridge1 : q11EdgeS000G008082X = N3.frac (12031968079478216980129) (5000212520118395605000) := rfl
  have hBridge2 : pinnedEdge 3 = N3.frac (20) (32) := by simp only [pinnedEdge, pinnedEdge32Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (5000212520118395605000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (32 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1250053130029598901250 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((12031968079478216980129 : Int) * 32 - (20 : Int) * 5000212520118395605000) * (1250053130029598901250 : Int) = (2226708813601054931751 : Int) * 5000212520118395605000 * 32 := rfl
  have hBridge7 : (q11EdgeS000G008082X - pinnedEdge 3) = N3.frac (2226708813601054931751) (1250053130029598901250) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS000G008082P03U = N3.frac (2226708813601054931751) (1250053130029598901250) := rfl
  have hInt9 : (1250053130029598901250 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1250053130029598901250 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (2226708813601054931751 : Int) * 1250053130029598901250 = (2226708813601054931751 : Int) * 1250053130029598901250 := rfl
  have hBridge12 : (q11EdgeS000G008082X - pinnedEdge 3) = q11EdgeS000G008082P03U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS000G008082P03LogArgument_exact : q11EdgeS000G008082P03U ^ 2 + q11EdgeS000G008082Y ^ 2 = q11EdgeS000G008082P03LogArgument := by
  have hBridge1 : q11EdgeS000G008082P03U = N3.frac (2226708813601054931751) (1250053130029598901250) := rfl
  have hInt2 : (1250053130029598901250 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1250053130029598901250 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1562632827896797298305122919955207251562500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2226708813601054931751 : Int) * (2226708813601054931751 : Int) * (1562632827896797298305122919955207251562500 : Int) = (4958232140568617596615397474108199267926001 : Int) * 1250053130029598901250 * 1250053130029598901250 := rfl
  have hBridge6 : (q11EdgeS000G008082P03U * q11EdgeS000G008082P03U) = N3.frac (4958232140568617596615397474108199267926001) (1562632827896797298305122919955207251562500) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G008082P03U ^ 2) = (q11EdgeS000G008082P03U * q11EdgeS000G008082P03U) := pow_two q11EdgeS000G008082P03U
  have hBridge8 : (q11EdgeS000G008082P03U ^ 2) = N3.frac (4958232140568617596615397474108199267926001) (1562632827896797298305122919955207251562500) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G008082Y = N3.frac (14929680190000000) (1000042504023679121) := rfl
  have hInt10 : (1000042504023679121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1000042504023679121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1000085009853950270915278668771332641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (14929680190000000 : Int) * (14929680190000000 : Int) * (1000085009853950270915278668771332641 : Int) = (222895350575678436100000000000000 : Int) * 1000042504023679121 * 1000042504023679121 := rfl
  have hBridge14 : (q11EdgeS000G008082Y * q11EdgeS000G008082Y) = N3.frac (222895350575678436100000000000000) (1000085009853950270915278668771332641) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge9).trans (N3.mul hInt10 hInt11 hInt12 hInt13)
  have hBridge15 : (q11EdgeS000G008082Y ^ 2) = (q11EdgeS000G008082Y * q11EdgeS000G008082Y) := pow_two q11EdgeS000G008082Y
  have hBridge16 : (q11EdgeS000G008082Y ^ 2) = N3.frac (222895350575678436100000000000000) (1000085009853950270915278668771332641) := hBridge15.trans hBridge14
  have hInt17 : (1562632827896797298305122919955207251562500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1000085009853950270915278668771332641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1562632827896797298305122919955207251562500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : ((4958232140568617596615397474108199267926001 : Int) * 1000085009853950270915278668771332641 + (222895350575678436100000000000000 : Int) * 1562632827896797298305122919955207251562500) * (1562632827896797298305122919955207251562500 : Int) = (4958580414553892094171803724108199267926001 : Int) * 1562632827896797298305122919955207251562500 * 1000085009853950270915278668771332641 := rfl
  have hBridge21 : ((q11EdgeS000G008082P03U ^ 2) + (q11EdgeS000G008082Y ^ 2)) = N3.frac (4958580414553892094171803724108199267926001) (1562632827896797298305122919955207251562500) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS000G008082P03LogArgument = N3.frac (4958580414553892094171803724108199267926001) (1562632827896797298305122919955207251562500) := rfl
  have hInt23 : (1562632827896797298305122919955207251562500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1562632827896797298305122919955207251562500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (4958580414553892094171803724108199267926001 : Int) * 1562632827896797298305122919955207251562500 = (4958580414553892094171803724108199267926001 : Int) * 1562632827896797298305122919955207251562500 := rfl
  have hBridge26 : ((q11EdgeS000G008082P03U ^ 2) + (q11EdgeS000G008082Y ^ 2)) = q11EdgeS000G008082P03LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS000G008082P03AtanArgument_exact : q11EdgeS000G008082P03U / q11EdgeS000G008082Y = q11EdgeS000G008082P03AtanArgument := by
  have hBridge1 : q11EdgeS000G008082P03U = N3.frac (2226708813601054931751) (1250053130029598901250) := rfl
  have hBridge2 : q11EdgeS000G008082Y = N3.frac (14929680190000000) (1000042504023679121) := rfl
  have hInt3 : (1250053130029598901250 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1000042504023679121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (18662100237500000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (14929680190000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (2226708813601054931751 : Int) * 1000042504023679121 * (18662100237500000000 : Int) = (2226708813601054931751 : Int) * 1250053130029598901250 * (14929680190000000 : Int) := rfl
  have hBridge8 : (q11EdgeS000G008082P03U / q11EdgeS000G008082Y) = N3.frac (2226708813601054931751) (18662100237500000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS000G008082P03AtanArgument = N3.frac (2226708813601054931751) (18662100237500000000) := rfl
  have hInt10 : (18662100237500000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (18662100237500000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (2226708813601054931751 : Int) * 18662100237500000000 = (2226708813601054931751 : Int) * 18662100237500000000 := rfl
  have hBridge13 : (q11EdgeS000G008082P03U / q11EdgeS000G008082Y) = q11EdgeS000G008082P03AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS000G008082P03LogK : Int := 2
def q11EdgeS000G008082P03LogDown : Rat := ((872248541969 : Rat) / 1099511627776)
def q11EdgeS000G008082P03LogUp : Rat := ((436124270985 : Rat) / 549755813888)
def q11EdgeS000G008082P03LogY : Rat := ((-227263085807 : Rat) / 1971760169745)
theorem q11EdgeS000G008082P03LogK_exact : logRed q11EdgeS000G008082P03LogArgument = q11EdgeS000G008082P03LogK := by
  have hBridge1 : q11EdgeS000G008082P03LogArgument = N3.frac (4958580414553892094171803724108199267926001) (1562632827896797298305122919955207251562500) := rfl
  have hInt2 : (1562632827896797298305122919955207251562500 : Nat) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.natNe0 _ rfl
  have hInt3 : (-366679303490984472828979842260556395050999 : Int) * 4958580414553892094171803724108199267926001 + (1163554726518736742675517282100513029985826 : Int) * 1562632827896797298305122919955207251562500 = 1 := rfl
  have hBridge4 : q11EdgeS000G008082P03LogArgument.num = (4958580414553892094171803724108199267926001 : Int) ∧ q11EdgeS000G008082P03LogArgument.den = (1562632827896797298305122919955207251562500 : Nat) := N3.canonical hInt2 (-366679303490984472828979842260556395050999) (1163554726518736742675517282100513029985826) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 141 ≤ 4958580414553892094171803724108199267926001 := Nat.le_of_ble_eq_true rfl
  have hInt6 : (4958580414553892094171803724108199267926001 : Nat) < 2 ^ (141 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge7 : Nat.log2 4958580414553892094171803724108199267926001 = 141 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 140 ≤ 1562632827896797298305122919955207251562500 := Nat.le_of_ble_eq_true rfl
  have hInt9 : (1562632827896797298305122919955207251562500 : Nat) < 2 ^ (140 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge10 : Nat.log2 1562632827896797298305122919955207251562500 = 140 := N3.log2 hInt8 hInt9
  have hBridge11 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt12 : 0 ≤ (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1 rfl
  have hInt13 : ((2 : Int) ^ 1) = 2 := rfl
  have hBridge14 : pow2z (1 : Int) = (2 : Rat) := by rw [root129_pow2z_nonneg _ hInt12]; exact_mod_cast hInt13
  have hBridge15 : pow2z (1 : Int) = (2 : Rat) := hBridge14
  have hBridge16 : pow2z (1 : Int) = N3.frac (2) (1) := hBridge15.trans hBridge11
  have hInt17 : (1562632827896797298305122919955207251562500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (3125265655793594596610245839910414503125000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (4958580414553892094171803724108199267926001 : Int) * 1 * (3125265655793594596610245839910414503125000 : Int) = (4958580414553892094171803724108199267926001 : Int) * 1562632827896797298305122919955207251562500 * (2 : Int) := rfl
  have hBridge22 : (q11EdgeS000G008082P03LogArgument / pow2z (1 : Int)) = N3.frac (4958580414553892094171803724108199267926001) (3125265655793594596610245839910414503125000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt40 : 0 < (3125265655793594596610245839910414503125000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 3125265655793594596610245839910414503124999 rfl
  have hInt41 : (4 : Int) * 3125265655793594596610245839910414503125000 < (4958580414553892094171803724108199267926001 : Int) * 3 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2374678620487297896074427812682939791278002 rfl
  have hBridge42 : ((4 : Rat) / (3 : Rat)) < (q11EdgeS000G008082P03LogArgument / pow2z (1 : Int)) := by simpa only [hBridge30, hBridge22] using N3.lt hInt39 hInt40 hInt41
  have hInt43 : (141 : Int) - 140 = 1 := rfl
  have he : (Nat.log2 q11EdgeS000G008082P03LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS000G008082P03LogArgument.den : Int) = 1 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 4958580414553892094171803724108199267926001 : Int) - (Nat.log2 1562632827896797298305122919955207251562500 : Int)) = 1
    rw [hBridge7, hBridge10]
    exact hInt43
  exact root129_logRed_upper q11EdgeS000G008082P03LogArgument (1) he hBridge42
theorem q11EdgeS000G008082P03LogDown_exact : rdn (q11EdgeS000G008082P03LogArgument / pow2z q11EdgeS000G008082P03LogK) = q11EdgeS000G008082P03LogDown := by
  have hBridge1 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt2 : 0 ≤ (2 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hInt3 : ((2 : Int) ^ 2) = 4 := rfl
  have hBridge4 : pow2z (2 : Int) = (4 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (2 : Int) = (4 : Rat) := hBridge4
  have hBridge6 : pow2z (2 : Int) = N3.frac (4) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS000G008082P03LogK = pow2z (2 : Int) := by simp only [q11EdgeS000G008082P03LogK]
  have hBridge8 : pow2z q11EdgeS000G008082P03LogK = N3.frac (4) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G008082P03LogArgument = N3.frac (4958580414553892094171803724108199267926001) (1562632827896797298305122919955207251562500) := rfl
  have hInt10 : (1562632827896797298305122919955207251562500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (6250531311587189193220491679820829006250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (4958580414553892094171803724108199267926001 : Int) * 1 * (6250531311587189193220491679820829006250000 : Int) = (4958580414553892094171803724108199267926001 : Int) * 1562632827896797298305122919955207251562500 * (4 : Int) := rfl
  have hBridge15 : (q11EdgeS000G008082P03LogArgument / pow2z q11EdgeS000G008082P03LogK) = N3.frac (4958580414553892094171803724108199267926001) (6250531311587189193220491679820829006250000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (6250531311587189193220491679820829006250000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : (872248541969 : Int) * 6250531311587189193220491679820829006250000 ≤ (4958580414553892094171803724108199267926001 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 835768333570108039171311167063218717953776 rfl
  have hInt18 : (4958580414553892094171803724108199267926001 : Int) * 1099511627776 < ((872248541969 : Int)+1) * 6250531311587189193220491679820829006250000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 5414762978017081154049180512757610288296223 rfl
  have hBridge19 : (rdn (q11EdgeS000G008082P03LogArgument / pow2z q11EdgeS000G008082P03LogK)) = N3.frac (872248541969) 1099511627776 := root129_rdn_cert (872248541969 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS000G008082P03LogDown = N3.frac (872248541969) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (872248541969 : Int) * 1099511627776 = (872248541969 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn (q11EdgeS000G008082P03LogArgument / pow2z q11EdgeS000G008082P03LogK)) = q11EdgeS000G008082P03LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS000G008082P03LogUp_exact : rup (q11EdgeS000G008082P03LogArgument / pow2z q11EdgeS000G008082P03LogK) = q11EdgeS000G008082P03LogUp := by
  have hBridge1 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt2 : 0 ≤ (2 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hInt3 : ((2 : Int) ^ 2) = 4 := rfl
  have hBridge4 : pow2z (2 : Int) = (4 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (2 : Int) = (4 : Rat) := hBridge4
  have hBridge6 : pow2z (2 : Int) = N3.frac (4) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS000G008082P03LogK = pow2z (2 : Int) := by simp only [q11EdgeS000G008082P03LogK]
  have hBridge8 : pow2z q11EdgeS000G008082P03LogK = N3.frac (4) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G008082P03LogArgument = N3.frac (4958580414553892094171803724108199267926001) (1562632827896797298305122919955207251562500) := rfl
  have hInt10 : (1562632827896797298305122919955207251562500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (6250531311587189193220491679820829006250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (4958580414553892094171803724108199267926001 : Int) * 1 * (6250531311587189193220491679820829006250000 : Int) = (4958580414553892094171803724108199267926001 : Int) * 1562632827896797298305122919955207251562500 * (4 : Int) := rfl
  have hBridge15 : (q11EdgeS000G008082P03LogArgument / pow2z q11EdgeS000G008082P03LogK) = N3.frac (4958580414553892094171803724108199267926001) (6250531311587189193220491679820829006250000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (6250531311587189193220491679820829006250000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : ((872248541970 : Int)-1) * 6250531311587189193220491679820829006250000 < (4958580414553892094171803724108199267926001 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 835768333570108039171311167063218717953775 rfl
  have hInt18 : (4958580414553892094171803724108199267926001 : Int) * 1099511627776 ≤ (872248541970 : Int) * 6250531311587189193220491679820829006250000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 5414762978017081154049180512757610288296224 rfl
  have hBridge19 : (rup (q11EdgeS000G008082P03LogArgument / pow2z q11EdgeS000G008082P03LogK)) = N3.frac (872248541970) 1099511627776 := root129_rup_cert (872248541970 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS000G008082P03LogUp = N3.frac (436124270985) (549755813888) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (872248541970 : Int) * 549755813888 = (436124270985 : Int) * 1099511627776 := rfl
  have hBridge24 : (rup (q11EdgeS000G008082P03LogArgument / pow2z q11EdgeS000G008082P03LogK)) = q11EdgeS000G008082P03LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS000G008082P03LogY_exact : logCoordinate q11EdgeS000G008082P03LogDown = q11EdgeS000G008082P03LogY := by
  have hBridge1 : q11EdgeS000G008082P03LogDown = N3.frac (872248541969) (1099511627776) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((872248541969 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (-227263085807 : Int) * 1099511627776 * 1 := rfl
  have hBridge7 : (q11EdgeS000G008082P03LogDown - (1 : Rat)) = N3.frac (-227263085807) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : ((872248541969 : Int) * 1 + (1 : Int) * 1099511627776) * (1099511627776 : Int) = (1971760169745 : Int) * 1099511627776 * 1 := rfl
  have hBridge13 : (q11EdgeS000G008082P03LogDown + (1 : Rat)) = N3.frac (1971760169745) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1971760169745 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1971760169745 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (-227263085807 : Int) * 1099511627776 * (1971760169745 : Int) = (-227263085807 : Int) * 1099511627776 * (1971760169745 : Int) := rfl
  have hBridge19 : ((q11EdgeS000G008082P03LogDown - (1 : Rat)) / (q11EdgeS000G008082P03LogDown + (1 : Rat))) = N3.frac (-227263085807) (1971760169745) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS000G008082P03LogDown = ((q11EdgeS000G008082P03LogDown - (1 : Rat)) / (q11EdgeS000G008082P03LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS000G008082P03LogDown = N3.frac (-227263085807) (1971760169745) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS000G008082P03LogY = N3.frac (-227263085807) (1971760169745) := rfl
  have hInt23 : (1971760169745 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1971760169745 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (-227263085807 : Int) * 1971760169745 = (-227263085807 : Int) * 1971760169745 := rfl
  have hBridge26 : logCoordinate q11EdgeS000G008082P03LogDown = q11EdgeS000G008082P03LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS000G008082P03LogH0 : Rat := ((68701454163425985740684507058185475843414169730910523556135997195576315813948735341818067502731133264571514666491917763415068 : Rat) / 68396144285996250118776377804260676179160213725490458774864352990040473463684140941438609669877774550386212980654502705078125)
def q11EdgeS000G008082P03LogH1 : Rat := ((5911300760113729001738460783189431674232187888556844645084395318727663060332631848675732176319801807 : Rat) / 17592333154880097611217033413292943855175002758005464682353804190493031341983143696392158037842578125)
def q11EdgeS000G008082P03LogH2 : Rat := ((913670274926244425695245213042274669668215409339919725797280935875582137568 : Rat) / 4524965391881893144304347465970420352718565205661431086518706919178948078125)
def q11EdgeS000G008082P03LogH3 : Rat := ((168004779251475946621223964061349941451192516866807 : Rat) / 1163876992179915684780261520623652920306159780298125)
def q11EdgeS000G008082P03LogH4 : Rat := ((4803450714272869105620724 : Rat) / 42766219836921143347015275)
def q11EdgeS000G008082P03LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS000G008082P03LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS000G008082P03LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS000G008082P03LogP1 : Rat := ((51648510170519844841249 : Rat) / 3887838166992831213365025)
def q11EdgeS000G008082P03LogP2 : Rat := ((2667568602834291852040412262663633198011880001 : Rat) / 15115285612726177724418980787320167796183893250625)
def q11EdgeS000G008082P03LogP3 : Rat := ((137775944114046335321718577178452652826083097302174162111535882961249 : Rat) / 58765784310154456419536980077537926658682665008590014110632557391934390625)
def q11EdgeS000G008082P03LogP4 : Rat := ((7115922250827295903510909668415590759446618965928279853852420672929419654111887530423760001 : Rat) / 228471859154286981963857576796012257859415620233837203666932521954454952493287580472625429062890625)
def q11EdgeS000G008082P03LogP5 : Rat := ((367526782744482058858904099112990543984153805241562724505735641985458931243389065344861247484624592345417521081249 : Rat) / 888261614103847404139952958496891898430652126305070893180056532338187967060832999239462463245165903251768999748759775390625)
def q11EdgeS000G008082P03LogP6 : Rat := ((18982210776516819030387207946510215765572908059914132270184794967034814669239402884009489492803462059020977762237243284621434997235640001 : Rat) / 3453417405587595681371633939396257931338479009842012290006274431793477854814004399471189072030652374063141789996633810180094275773722804590087890625)
theorem q11EdgeS000G008082P03LogH6_exact : hsum (q11EdgeS000G008082P03LogY ^ 2) 6 0 = q11EdgeS000G008082P03LogH6 := by
  have hBridge1 : q11EdgeS000G008082P03LogY = N3.frac (-227263085807) (1971760169745) := rfl
  have hInt2 : (1971760169745 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1971760169745 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3887838166992831213365025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-227263085807 : Int) * (-227263085807 : Int) * (3887838166992831213365025 : Int) = (51648510170519844841249 : Int) * 1971760169745 * 1971760169745 := rfl
  have hBridge6 : (q11EdgeS000G008082P03LogY * q11EdgeS000G008082P03LogY) = N3.frac (51648510170519844841249) (3887838166992831213365025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G008082P03LogY ^ 2) = (q11EdgeS000G008082P03LogY * q11EdgeS000G008082P03LogY) := pow_two q11EdgeS000G008082P03LogY
  have hBridge8 : (q11EdgeS000G008082P03LogY ^ 2) = N3.frac (51648510170519844841249) (3887838166992831213365025) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G008082P03LogH6 = N3.frac (0) (1) := rfl
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge14 : (0 : Rat) = q11EdgeS000G008082P03LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS000G008082P03LogH5_exact : hsum (q11EdgeS000G008082P03LogY ^ 2) 5 1 = q11EdgeS000G008082P03LogH5 := by
  have hBridge1 : q11EdgeS000G008082P03LogY = N3.frac (-227263085807) (1971760169745) := rfl
  have hInt2 : (1971760169745 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1971760169745 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3887838166992831213365025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-227263085807 : Int) * (-227263085807 : Int) * (3887838166992831213365025 : Int) = (51648510170519844841249 : Int) * 1971760169745 * 1971760169745 := rfl
  have hBridge6 : (q11EdgeS000G008082P03LogY * q11EdgeS000G008082P03LogY) = N3.frac (51648510170519844841249) (3887838166992831213365025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G008082P03LogY ^ 2) = (q11EdgeS000G008082P03LogY * q11EdgeS000G008082P03LogY) := pow_two q11EdgeS000G008082P03LogY
  have hBridge8 : (q11EdgeS000G008082P03LogY ^ 2) = N3.frac (51648510170519844841249) (3887838166992831213365025) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G008082P03LogH5 = N3.frac (1) (11) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G008082P03LogH6 = N3.frac (0) (1) := rfl
  have hInt19 : (3887838166992831213365025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (51648510170519844841249 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 3887838166992831213365025 * 1 := rfl
  have hBridge23 : ((q11EdgeS000G008082P03LogY ^ 2) * q11EdgeS000G008082P03LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS000G008082P03LogY ^ 2) * q11EdgeS000G008082P03LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS000G008082P03LogY ^ 2) * q11EdgeS000G008082P03LogH6)) = q11EdgeS000G008082P03LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G008082P03LogY ^ 2) 5 0 q11EdgeS000G008082P03LogH6 q11EdgeS000G008082P03LogH5 q11EdgeS000G008082P03LogH6_exact hBridge32
theorem q11EdgeS000G008082P03LogH4_exact : hsum (q11EdgeS000G008082P03LogY ^ 2) 4 2 = q11EdgeS000G008082P03LogH4 := by
  have hBridge1 : q11EdgeS000G008082P03LogY = N3.frac (-227263085807) (1971760169745) := rfl
  have hInt2 : (1971760169745 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1971760169745 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3887838166992831213365025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-227263085807 : Int) * (-227263085807 : Int) * (3887838166992831213365025 : Int) = (51648510170519844841249 : Int) * 1971760169745 * 1971760169745 := rfl
  have hBridge6 : (q11EdgeS000G008082P03LogY * q11EdgeS000G008082P03LogY) = N3.frac (51648510170519844841249) (3887838166992831213365025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G008082P03LogY ^ 2) = (q11EdgeS000G008082P03LogY * q11EdgeS000G008082P03LogY) := pow_two q11EdgeS000G008082P03LogY
  have hBridge8 : (q11EdgeS000G008082P03LogY ^ 2) = N3.frac (51648510170519844841249) (3887838166992831213365025) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G008082P03LogH4 = N3.frac (4803450714272869105620724) (42766219836921143347015275) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G008082P03LogH5 = N3.frac (1) (11) := rfl
  have hInt19 : (3887838166992831213365025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (42766219836921143347015275 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (51648510170519844841249 : Int) * (1 : Int) * (42766219836921143347015275 : Int) = (51648510170519844841249 : Int) * 3887838166992831213365025 * 11 := rfl
  have hBridge23 : ((q11EdgeS000G008082P03LogY ^ 2) * q11EdgeS000G008082P03LogH5) = N3.frac (51648510170519844841249) (42766219836921143347015275) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (42766219836921143347015275 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (42766219836921143347015275 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 42766219836921143347015275 + (51648510170519844841249 : Int) * 9) * (42766219836921143347015275 : Int) = (4803450714272869105620724 : Int) * 9 * 42766219836921143347015275 := rfl
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS000G008082P03LogY ^ 2) * q11EdgeS000G008082P03LogH5)) = N3.frac (4803450714272869105620724) (42766219836921143347015275) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (42766219836921143347015275 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (42766219836921143347015275 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (4803450714272869105620724 : Int) * 42766219836921143347015275 = (4803450714272869105620724 : Int) * 42766219836921143347015275 := rfl
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS000G008082P03LogY ^ 2) * q11EdgeS000G008082P03LogH5)) = q11EdgeS000G008082P03LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G008082P03LogY ^ 2) 4 1 q11EdgeS000G008082P03LogH5 q11EdgeS000G008082P03LogH4 q11EdgeS000G008082P03LogH5_exact hBridge32
theorem q11EdgeS000G008082P03LogH3_exact : hsum (q11EdgeS000G008082P03LogY ^ 2) 3 3 = q11EdgeS000G008082P03LogH3 := by
  have hBridge1 : q11EdgeS000G008082P03LogY = N3.frac (-227263085807) (1971760169745) := rfl
  have hInt2 : (1971760169745 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1971760169745 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3887838166992831213365025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-227263085807 : Int) * (-227263085807 : Int) * (3887838166992831213365025 : Int) = (51648510170519844841249 : Int) * 1971760169745 * 1971760169745 := rfl
  have hBridge6 : (q11EdgeS000G008082P03LogY * q11EdgeS000G008082P03LogY) = N3.frac (51648510170519844841249) (3887838166992831213365025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G008082P03LogY ^ 2) = (q11EdgeS000G008082P03LogY * q11EdgeS000G008082P03LogY) := pow_two q11EdgeS000G008082P03LogY
  have hBridge8 : (q11EdgeS000G008082P03LogY ^ 2) = N3.frac (51648510170519844841249) (3887838166992831213365025) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G008082P03LogH3 = N3.frac (168004779251475946621223964061349941451192516866807) (1163876992179915684780261520623652920306159780298125) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G008082P03LogH4 = N3.frac (4803450714272869105620724) (42766219836921143347015275) := rfl
  have hInt19 : (3887838166992831213365025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (42766219836921143347015275 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (166268141739987954968608788660521845758022825756875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (51648510170519844841249 : Int) * (4803450714272869105620724 : Int) * (166268141739987954968608788660521845758022825756875 : Int) = (248091073069713093230739342975442241881384444276 : Int) * 3887838166992831213365025 * 42766219836921143347015275 := rfl
  have hBridge23 : ((q11EdgeS000G008082P03LogY ^ 2) * q11EdgeS000G008082P03LogH4) = N3.frac (248091073069713093230739342975442241881384444276) (166268141739987954968608788660521845758022825756875) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (166268141739987954968608788660521845758022825756875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1163876992179915684780261520623652920306159780298125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 166268141739987954968608788660521845758022825756875 + (248091073069713093230739342975442241881384444276 : Int) * 7) * (1163876992179915684780261520623652920306159780298125 : Int) = (168004779251475946621223964061349941451192516866807 : Int) * 7 * 166268141739987954968608788660521845758022825756875 := rfl
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS000G008082P03LogY ^ 2) * q11EdgeS000G008082P03LogH4)) = N3.frac (168004779251475946621223964061349941451192516866807) (1163876992179915684780261520623652920306159780298125) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (1163876992179915684780261520623652920306159780298125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (1163876992179915684780261520623652920306159780298125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (168004779251475946621223964061349941451192516866807 : Int) * 1163876992179915684780261520623652920306159780298125 = (168004779251475946621223964061349941451192516866807 : Int) * 1163876992179915684780261520623652920306159780298125 := rfl
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS000G008082P03LogY ^ 2) * q11EdgeS000G008082P03LogH4)) = q11EdgeS000G008082P03LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G008082P03LogY ^ 2) 3 2 q11EdgeS000G008082P03LogH4 q11EdgeS000G008082P03LogH3 q11EdgeS000G008082P03LogH4_exact hBridge32
theorem q11EdgeS000G008082P03LogH2_exact : hsum (q11EdgeS000G008082P03LogY ^ 2) 2 4 = q11EdgeS000G008082P03LogH2 := by
  have hBridge1 : q11EdgeS000G008082P03LogY = N3.frac (-227263085807) (1971760169745) := rfl
  have hInt2 : (1971760169745 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1971760169745 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3887838166992831213365025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-227263085807 : Int) * (-227263085807 : Int) * (3887838166992831213365025 : Int) = (51648510170519844841249 : Int) * 1971760169745 * 1971760169745 := rfl
  have hBridge6 : (q11EdgeS000G008082P03LogY * q11EdgeS000G008082P03LogY) = N3.frac (51648510170519844841249) (3887838166992831213365025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G008082P03LogY ^ 2) = (q11EdgeS000G008082P03LogY * q11EdgeS000G008082P03LogY) := pow_two q11EdgeS000G008082P03LogY
  have hBridge8 : (q11EdgeS000G008082P03LogY ^ 2) = N3.frac (51648510170519844841249) (3887838166992831213365025) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G008082P03LogH2 = N3.frac (913670274926244425695245213042274669668215409339919725797280935875582137568) (4524965391881893144304347465970420352718565205661431086518706919178948078125) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G008082P03LogH3 = N3.frac (168004779251475946621223964061349941451192516866807) (1163876992179915684780261520623652920306159780298125) := rfl
  have hInt19 : (3887838166992831213365025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1163876992179915684780261520623652920306159780298125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (4524965391881893144304347465970420352718565205661431086518706919178948078125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (51648510170519844841249 : Int) * (168004779251475946621223964061349941451192516866807 : Int) * (4524965391881893144304347465970420352718565205661431086518706919178948078125 : Int) = (8677196549865796834375719848190599124502368207633508493539552039792521943 : Int) * 3887838166992831213365025 * 1163876992179915684780261520623652920306159780298125 := rfl
  have hBridge23 : ((q11EdgeS000G008082P03LogY ^ 2) * q11EdgeS000G008082P03LogH3) = N3.frac (8677196549865796834375719848190599124502368207633508493539552039792521943) (4524965391881893144304347465970420352718565205661431086518706919178948078125) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (4524965391881893144304347465970420352718565205661431086518706919178948078125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (4524965391881893144304347465970420352718565205661431086518706919178948078125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 4524965391881893144304347465970420352718565205661431086518706919178948078125 + (8677196549865796834375719848190599124502368207633508493539552039792521943 : Int) * 5) * (4524965391881893144304347465970420352718565205661431086518706919178948078125 : Int) = (913670274926244425695245213042274669668215409339919725797280935875582137568 : Int) * 5 * 4524965391881893144304347465970420352718565205661431086518706919178948078125 := rfl
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS000G008082P03LogY ^ 2) * q11EdgeS000G008082P03LogH3)) = N3.frac (913670274926244425695245213042274669668215409339919725797280935875582137568) (4524965391881893144304347465970420352718565205661431086518706919178948078125) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (4524965391881893144304347465970420352718565205661431086518706919178948078125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (4524965391881893144304347465970420352718565205661431086518706919178948078125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (913670274926244425695245213042274669668215409339919725797280935875582137568 : Int) * 4524965391881893144304347465970420352718565205661431086518706919178948078125 = (913670274926244425695245213042274669668215409339919725797280935875582137568 : Int) * 4524965391881893144304347465970420352718565205661431086518706919178948078125 := rfl
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS000G008082P03LogY ^ 2) * q11EdgeS000G008082P03LogH3)) = q11EdgeS000G008082P03LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G008082P03LogY ^ 2) 2 3 q11EdgeS000G008082P03LogH3 q11EdgeS000G008082P03LogH2 q11EdgeS000G008082P03LogH3_exact hBridge32
theorem q11EdgeS000G008082P03LogH1_exact : hsum (q11EdgeS000G008082P03LogY ^ 2) 1 5 = q11EdgeS000G008082P03LogH1 := by
  have hBridge1 : q11EdgeS000G008082P03LogY = N3.frac (-227263085807) (1971760169745) := rfl
  have hInt2 : (1971760169745 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1971760169745 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3887838166992831213365025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-227263085807 : Int) * (-227263085807 : Int) * (3887838166992831213365025 : Int) = (51648510170519844841249 : Int) * 1971760169745 * 1971760169745 := rfl
  have hBridge6 : (q11EdgeS000G008082P03LogY * q11EdgeS000G008082P03LogY) = N3.frac (51648510170519844841249) (3887838166992831213365025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G008082P03LogY ^ 2) = (q11EdgeS000G008082P03LogY * q11EdgeS000G008082P03LogY) := pow_two q11EdgeS000G008082P03LogY
  have hBridge8 : (q11EdgeS000G008082P03LogY ^ 2) = N3.frac (51648510170519844841249) (3887838166992831213365025) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G008082P03LogH1 = N3.frac (5911300760113729001738460783189431674232187888556844645084395318727663060332631848675732176319801807) (17592333154880097611217033413292943855175002758005464682353804190493031341983143696392158037842578125) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G008082P03LogH2 = N3.frac (913670274926244425695245213042274669668215409339919725797280935875582137568) (4524965391881893144304347465970420352718565205661431086518706919178948078125) := rfl
  have hInt19 : (3887838166992831213365025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (4524965391881893144304347465970420352718565205661431086518706919178948078125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (17592333154880097611217033413292943855175002758005464682353804190493031341983143696392158037842578125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (51648510170519844841249 : Int) * (913670274926244425695245213042274669668215409339919725797280935875582137568 : Int) * (17592333154880097611217033413292943855175002758005464682353804190493031341983143696392158037842578125 : Int) = (47189708487029797999449645425117055840520302555023084299793921896652613004917283211679497038942432 : Int) * 3887838166992831213365025 * 4524965391881893144304347465970420352718565205661431086518706919178948078125 := rfl
  have hBridge23 : ((q11EdgeS000G008082P03LogY ^ 2) * q11EdgeS000G008082P03LogH2) = N3.frac (47189708487029797999449645425117055840520302555023084299793921896652613004917283211679497038942432) (17592333154880097611217033413292943855175002758005464682353804190493031341983143696392158037842578125) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (17592333154880097611217033413292943855175002758005464682353804190493031341983143696392158037842578125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (17592333154880097611217033413292943855175002758005464682353804190493031341983143696392158037842578125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 17592333154880097611217033413292943855175002758005464682353804190493031341983143696392158037842578125 + (47189708487029797999449645425117055840520302555023084299793921896652613004917283211679497038942432 : Int) * 3) * (17592333154880097611217033413292943855175002758005464682353804190493031341983143696392158037842578125 : Int) = (5911300760113729001738460783189431674232187888556844645084395318727663060332631848675732176319801807 : Int) * 3 * 17592333154880097611217033413292943855175002758005464682353804190493031341983143696392158037842578125 := rfl
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS000G008082P03LogY ^ 2) * q11EdgeS000G008082P03LogH2)) = N3.frac (5911300760113729001738460783189431674232187888556844645084395318727663060332631848675732176319801807) (17592333154880097611217033413292943855175002758005464682353804190493031341983143696392158037842578125) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (17592333154880097611217033413292943855175002758005464682353804190493031341983143696392158037842578125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (17592333154880097611217033413292943855175002758005464682353804190493031341983143696392158037842578125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (5911300760113729001738460783189431674232187888556844645084395318727663060332631848675732176319801807 : Int) * 17592333154880097611217033413292943855175002758005464682353804190493031341983143696392158037842578125 = (5911300760113729001738460783189431674232187888556844645084395318727663060332631848675732176319801807 : Int) * 17592333154880097611217033413292943855175002758005464682353804190493031341983143696392158037842578125 := rfl
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS000G008082P03LogY ^ 2) * q11EdgeS000G008082P03LogH2)) = q11EdgeS000G008082P03LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G008082P03LogY ^ 2) 1 4 q11EdgeS000G008082P03LogH2 q11EdgeS000G008082P03LogH1 q11EdgeS000G008082P03LogH2_exact hBridge32
theorem q11EdgeS000G008082P03LogH0_exact : hsum (q11EdgeS000G008082P03LogY ^ 2) 0 6 = q11EdgeS000G008082P03LogH0 := by
  have hBridge1 : q11EdgeS000G008082P03LogY = N3.frac (-227263085807) (1971760169745) := rfl
  have hInt2 : (1971760169745 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1971760169745 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3887838166992831213365025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-227263085807 : Int) * (-227263085807 : Int) * (3887838166992831213365025 : Int) = (51648510170519844841249 : Int) * 1971760169745 * 1971760169745 := rfl
  have hBridge6 : (q11EdgeS000G008082P03LogY * q11EdgeS000G008082P03LogY) = N3.frac (51648510170519844841249) (3887838166992831213365025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G008082P03LogY ^ 2) = (q11EdgeS000G008082P03LogY * q11EdgeS000G008082P03LogY) := pow_two q11EdgeS000G008082P03LogY
  have hBridge8 : (q11EdgeS000G008082P03LogY ^ 2) = N3.frac (51648510170519844841249) (3887838166992831213365025) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G008082P03LogH0 = N3.frac (68701454163425985740684507058185475843414169730910523556135997195576315813948735341818067502731133264571514666491917763415068) (68396144285996250118776377804260676179160213725490458774864352990040473463684140941438609669877774550386212980654502705078125) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G008082P03LogH1 = N3.frac (5911300760113729001738460783189431674232187888556844645084395318727663060332631848675732176319801807) (17592333154880097611217033413292943855175002758005464682353804190493031341983143696392158037842578125) := rfl
  have hInt19 : (3887838166992831213365025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (17592333154880097611217033413292943855175002758005464682353804190493031341983143696392158037842578125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (68396144285996250118776377804260676179160213725490458774864352990040473463684140941438609669877774550386212980654502705078125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (51648510170519844841249 : Int) * (5911300760113729001738460783189431674232187888556844645084395318727663060332631848675732176319801807 : Int) * (68396144285996250118776377804260676179160213725490458774864352990040473463684140941438609669877774550386212980654502705078125 : Int) = (305309877429735621908129253924799664253956005420064781271644205535842350264594400379457832853358714185301685837415058336943 : Int) * 3887838166992831213365025 * 17592333154880097611217033413292943855175002758005464682353804190493031341983143696392158037842578125 := rfl
  have hBridge23 : ((q11EdgeS000G008082P03LogY ^ 2) * q11EdgeS000G008082P03LogH1) = N3.frac (305309877429735621908129253924799664253956005420064781271644205535842350264594400379457832853358714185301685837415058336943) (68396144285996250118776377804260676179160213725490458774864352990040473463684140941438609669877774550386212980654502705078125) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (68396144285996250118776377804260676179160213725490458774864352990040473463684140941438609669877774550386212980654502705078125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (68396144285996250118776377804260676179160213725490458774864352990040473463684140941438609669877774550386212980654502705078125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 68396144285996250118776377804260676179160213725490458774864352990040473463684140941438609669877774550386212980654502705078125 + (305309877429735621908129253924799664253956005420064781271644205535842350264594400379457832853358714185301685837415058336943 : Int) * 1) * (68396144285996250118776377804260676179160213725490458774864352990040473463684140941438609669877774550386212980654502705078125 : Int) = (68701454163425985740684507058185475843414169730910523556135997195576315813948735341818067502731133264571514666491917763415068 : Int) * 1 * 68396144285996250118776377804260676179160213725490458774864352990040473463684140941438609669877774550386212980654502705078125 := rfl
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS000G008082P03LogY ^ 2) * q11EdgeS000G008082P03LogH1)) = N3.frac (68701454163425985740684507058185475843414169730910523556135997195576315813948735341818067502731133264571514666491917763415068) (68396144285996250118776377804260676179160213725490458774864352990040473463684140941438609669877774550386212980654502705078125) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (68396144285996250118776377804260676179160213725490458774864352990040473463684140941438609669877774550386212980654502705078125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (68396144285996250118776377804260676179160213725490458774864352990040473463684140941438609669877774550386212980654502705078125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (68701454163425985740684507058185475843414169730910523556135997195576315813948735341818067502731133264571514666491917763415068 : Int) * 68396144285996250118776377804260676179160213725490458774864352990040473463684140941438609669877774550386212980654502705078125 = (68701454163425985740684507058185475843414169730910523556135997195576315813948735341818067502731133264571514666491917763415068 : Int) * 68396144285996250118776377804260676179160213725490458774864352990040473463684140941438609669877774550386212980654502705078125 := rfl
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS000G008082P03LogY ^ 2) * q11EdgeS000G008082P03LogH1)) = q11EdgeS000G008082P03LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G008082P03LogY ^ 2) 0 5 q11EdgeS000G008082P03LogH1 q11EdgeS000G008082P03LogH0 q11EdgeS000G008082P03LogH1_exact hBridge32
theorem q11EdgeS000G008082P03LogP0_exact : (q11EdgeS000G008082P03LogY ^ 2) ^ (0 : Nat) = q11EdgeS000G008082P03LogP0 := by
  have hBridge1 : q11EdgeS000G008082P03LogP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS000G008082P03LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS000G008082P03LogP1_exact : (q11EdgeS000G008082P03LogY ^ 2) ^ (1 : Nat) = q11EdgeS000G008082P03LogP1 := by
  have hBridge1 : q11EdgeS000G008082P03LogP1 = N3.frac (51648510170519844841249) (3887838166992831213365025) := rfl
  have hBridge2 : q11EdgeS000G008082P03LogP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS000G008082P03LogY = N3.frac (-227263085807) (1971760169745) := rfl
  have hInt4 : (1971760169745 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1971760169745 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3887838166992831213365025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-227263085807 : Int) * (-227263085807 : Int) * (3887838166992831213365025 : Int) = (51648510170519844841249 : Int) * 1971760169745 * 1971760169745 := rfl
  have hBridge8 : (q11EdgeS000G008082P03LogY * q11EdgeS000G008082P03LogY) = N3.frac (51648510170519844841249) (3887838166992831213365025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G008082P03LogY ^ 2) = (q11EdgeS000G008082P03LogY * q11EdgeS000G008082P03LogY) := pow_two q11EdgeS000G008082P03LogY
  have hBridge10 : (q11EdgeS000G008082P03LogY ^ 2) = N3.frac (51648510170519844841249) (3887838166992831213365025) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3887838166992831213365025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (3887838166992831213365025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) * (51648510170519844841249 : Int) * (3887838166992831213365025 : Int) = (51648510170519844841249 : Int) * 1 * 3887838166992831213365025 := rfl
  have hBridge15 : (q11EdgeS000G008082P03LogP0 * (q11EdgeS000G008082P03LogY ^ 2)) = N3.frac (51648510170519844841249) (3887838166992831213365025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (3887838166992831213365025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (3887838166992831213365025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (51648510170519844841249 : Int) * 3887838166992831213365025 = (51648510170519844841249 : Int) * 3887838166992831213365025 := rfl
  have hBridge19 : (q11EdgeS000G008082P03LogP0 * (q11EdgeS000G008082P03LogY ^ 2)) = q11EdgeS000G008082P03LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G008082P03LogY ^ 2) 0 q11EdgeS000G008082P03LogP0 q11EdgeS000G008082P03LogP1 q11EdgeS000G008082P03LogP0_exact hBridge19
theorem q11EdgeS000G008082P03LogP2_exact : (q11EdgeS000G008082P03LogY ^ 2) ^ (2 : Nat) = q11EdgeS000G008082P03LogP2 := by
  have hBridge1 : q11EdgeS000G008082P03LogP2 = N3.frac (2667568602834291852040412262663633198011880001) (15115285612726177724418980787320167796183893250625) := rfl
  have hBridge2 : q11EdgeS000G008082P03LogP1 = N3.frac (51648510170519844841249) (3887838166992831213365025) := rfl
  have hBridge3 : q11EdgeS000G008082P03LogY = N3.frac (-227263085807) (1971760169745) := rfl
  have hInt4 : (1971760169745 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1971760169745 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3887838166992831213365025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-227263085807 : Int) * (-227263085807 : Int) * (3887838166992831213365025 : Int) = (51648510170519844841249 : Int) * 1971760169745 * 1971760169745 := rfl
  have hBridge8 : (q11EdgeS000G008082P03LogY * q11EdgeS000G008082P03LogY) = N3.frac (51648510170519844841249) (3887838166992831213365025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G008082P03LogY ^ 2) = (q11EdgeS000G008082P03LogY * q11EdgeS000G008082P03LogY) := pow_two q11EdgeS000G008082P03LogY
  have hBridge10 : (q11EdgeS000G008082P03LogY ^ 2) = N3.frac (51648510170519844841249) (3887838166992831213365025) := hBridge9.trans hBridge8
  have hInt11 : (3887838166992831213365025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3887838166992831213365025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (15115285612726177724418980787320167796183893250625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (51648510170519844841249 : Int) * (51648510170519844841249 : Int) * (15115285612726177724418980787320167796183893250625 : Int) = (2667568602834291852040412262663633198011880001 : Int) * 3887838166992831213365025 * 3887838166992831213365025 := rfl
  have hBridge15 : (q11EdgeS000G008082P03LogP1 * (q11EdgeS000G008082P03LogY ^ 2)) = N3.frac (2667568602834291852040412262663633198011880001) (15115285612726177724418980787320167796183893250625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (15115285612726177724418980787320167796183893250625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (15115285612726177724418980787320167796183893250625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (2667568602834291852040412262663633198011880001 : Int) * 15115285612726177724418980787320167796183893250625 = (2667568602834291852040412262663633198011880001 : Int) * 15115285612726177724418980787320167796183893250625 := rfl
  have hBridge19 : (q11EdgeS000G008082P03LogP1 * (q11EdgeS000G008082P03LogY ^ 2)) = q11EdgeS000G008082P03LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G008082P03LogY ^ 2) 1 q11EdgeS000G008082P03LogP1 q11EdgeS000G008082P03LogP2 q11EdgeS000G008082P03LogP1_exact hBridge19
theorem q11EdgeS000G008082P03LogP3_exact : (q11EdgeS000G008082P03LogY ^ 2) ^ (3 : Nat) = q11EdgeS000G008082P03LogP3 := by
  have hBridge1 : q11EdgeS000G008082P03LogP3 = N3.frac (137775944114046335321718577178452652826083097302174162111535882961249) (58765784310154456419536980077537926658682665008590014110632557391934390625) := rfl
  have hBridge2 : q11EdgeS000G008082P03LogP2 = N3.frac (2667568602834291852040412262663633198011880001) (15115285612726177724418980787320167796183893250625) := rfl
  have hBridge3 : q11EdgeS000G008082P03LogY = N3.frac (-227263085807) (1971760169745) := rfl
  have hInt4 : (1971760169745 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1971760169745 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3887838166992831213365025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-227263085807 : Int) * (-227263085807 : Int) * (3887838166992831213365025 : Int) = (51648510170519844841249 : Int) * 1971760169745 * 1971760169745 := rfl
  have hBridge8 : (q11EdgeS000G008082P03LogY * q11EdgeS000G008082P03LogY) = N3.frac (51648510170519844841249) (3887838166992831213365025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G008082P03LogY ^ 2) = (q11EdgeS000G008082P03LogY * q11EdgeS000G008082P03LogY) := pow_two q11EdgeS000G008082P03LogY
  have hBridge10 : (q11EdgeS000G008082P03LogY ^ 2) = N3.frac (51648510170519844841249) (3887838166992831213365025) := hBridge9.trans hBridge8
  have hInt11 : (15115285612726177724418980787320167796183893250625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3887838166992831213365025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (58765784310154456419536980077537926658682665008590014110632557391934390625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (2667568602834291852040412262663633198011880001 : Int) * (51648510170519844841249 : Int) * (58765784310154456419536980077537926658682665008590014110632557391934390625 : Int) = (137775944114046335321718577178452652826083097302174162111535882961249 : Int) * 15115285612726177724418980787320167796183893250625 * 3887838166992831213365025 := rfl
  have hBridge15 : (q11EdgeS000G008082P03LogP2 * (q11EdgeS000G008082P03LogY ^ 2)) = N3.frac (137775944114046335321718577178452652826083097302174162111535882961249) (58765784310154456419536980077537926658682665008590014110632557391934390625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (58765784310154456419536980077537926658682665008590014110632557391934390625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (58765784310154456419536980077537926658682665008590014110632557391934390625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (137775944114046335321718577178452652826083097302174162111535882961249 : Int) * 58765784310154456419536980077537926658682665008590014110632557391934390625 = (137775944114046335321718577178452652826083097302174162111535882961249 : Int) * 58765784310154456419536980077537926658682665008590014110632557391934390625 := rfl
  have hBridge19 : (q11EdgeS000G008082P03LogP2 * (q11EdgeS000G008082P03LogY ^ 2)) = q11EdgeS000G008082P03LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G008082P03LogY ^ 2) 2 q11EdgeS000G008082P03LogP2 q11EdgeS000G008082P03LogP3 q11EdgeS000G008082P03LogP2_exact hBridge19
theorem q11EdgeS000G008082P03LogP4_exact : (q11EdgeS000G008082P03LogY ^ 2) ^ (4 : Nat) = q11EdgeS000G008082P03LogP4 := by
  have hBridge1 : q11EdgeS000G008082P03LogP4 = N3.frac (7115922250827295903510909668415590759446618965928279853852420672929419654111887530423760001) (228471859154286981963857576796012257859415620233837203666932521954454952493287580472625429062890625) := rfl
  have hBridge2 : q11EdgeS000G008082P03LogP3 = N3.frac (137775944114046335321718577178452652826083097302174162111535882961249) (58765784310154456419536980077537926658682665008590014110632557391934390625) := rfl
  have hBridge3 : q11EdgeS000G008082P03LogY = N3.frac (-227263085807) (1971760169745) := rfl
  have hInt4 : (1971760169745 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1971760169745 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3887838166992831213365025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-227263085807 : Int) * (-227263085807 : Int) * (3887838166992831213365025 : Int) = (51648510170519844841249 : Int) * 1971760169745 * 1971760169745 := rfl
  have hBridge8 : (q11EdgeS000G008082P03LogY * q11EdgeS000G008082P03LogY) = N3.frac (51648510170519844841249) (3887838166992831213365025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G008082P03LogY ^ 2) = (q11EdgeS000G008082P03LogY * q11EdgeS000G008082P03LogY) := pow_two q11EdgeS000G008082P03LogY
  have hBridge10 : (q11EdgeS000G008082P03LogY ^ 2) = N3.frac (51648510170519844841249) (3887838166992831213365025) := hBridge9.trans hBridge8
  have hInt11 : (58765784310154456419536980077537926658682665008590014110632557391934390625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3887838166992831213365025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (228471859154286981963857576796012257859415620233837203666932521954454952493287580472625429062890625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (137775944114046335321718577178452652826083097302174162111535882961249 : Int) * (51648510170519844841249 : Int) * (228471859154286981963857576796012257859415620233837203666932521954454952493287580472625429062890625 : Int) = (7115922250827295903510909668415590759446618965928279853852420672929419654111887530423760001 : Int) * 58765784310154456419536980077537926658682665008590014110632557391934390625 * 3887838166992831213365025 := rfl
  have hBridge15 : (q11EdgeS000G008082P03LogP3 * (q11EdgeS000G008082P03LogY ^ 2)) = N3.frac (7115922250827295903510909668415590759446618965928279853852420672929419654111887530423760001) (228471859154286981963857576796012257859415620233837203666932521954454952493287580472625429062890625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (228471859154286981963857576796012257859415620233837203666932521954454952493287580472625429062890625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (228471859154286981963857576796012257859415620233837203666932521954454952493287580472625429062890625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (7115922250827295903510909668415590759446618965928279853852420672929419654111887530423760001 : Int) * 228471859154286981963857576796012257859415620233837203666932521954454952493287580472625429062890625 = (7115922250827295903510909668415590759446618965928279853852420672929419654111887530423760001 : Int) * 228471859154286981963857576796012257859415620233837203666932521954454952493287580472625429062890625 := rfl
  have hBridge19 : (q11EdgeS000G008082P03LogP3 * (q11EdgeS000G008082P03LogY ^ 2)) = q11EdgeS000G008082P03LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G008082P03LogY ^ 2) 3 q11EdgeS000G008082P03LogP3 q11EdgeS000G008082P03LogP4 q11EdgeS000G008082P03LogP3_exact hBridge19
theorem q11EdgeS000G008082P03LogP5_exact : (q11EdgeS000G008082P03LogY ^ 2) ^ (5 : Nat) = q11EdgeS000G008082P03LogP5 := by
  have hBridge1 : q11EdgeS000G008082P03LogP5 = N3.frac (367526782744482058858904099112990543984153805241562724505735641985458931243389065344861247484624592345417521081249) (888261614103847404139952958496891898430652126305070893180056532338187967060832999239462463245165903251768999748759775390625) := rfl
  have hBridge2 : q11EdgeS000G008082P03LogP4 = N3.frac (7115922250827295903510909668415590759446618965928279853852420672929419654111887530423760001) (228471859154286981963857576796012257859415620233837203666932521954454952493287580472625429062890625) := rfl
  have hBridge3 : q11EdgeS000G008082P03LogY = N3.frac (-227263085807) (1971760169745) := rfl
  have hInt4 : (1971760169745 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1971760169745 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3887838166992831213365025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-227263085807 : Int) * (-227263085807 : Int) * (3887838166992831213365025 : Int) = (51648510170519844841249 : Int) * 1971760169745 * 1971760169745 := rfl
  have hBridge8 : (q11EdgeS000G008082P03LogY * q11EdgeS000G008082P03LogY) = N3.frac (51648510170519844841249) (3887838166992831213365025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G008082P03LogY ^ 2) = (q11EdgeS000G008082P03LogY * q11EdgeS000G008082P03LogY) := pow_two q11EdgeS000G008082P03LogY
  have hBridge10 : (q11EdgeS000G008082P03LogY ^ 2) = N3.frac (51648510170519844841249) (3887838166992831213365025) := hBridge9.trans hBridge8
  have hInt11 : (228471859154286981963857576796012257859415620233837203666932521954454952493287580472625429062890625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3887838166992831213365025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (888261614103847404139952958496891898430652126305070893180056532338187967060832999239462463245165903251768999748759775390625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7115922250827295903510909668415590759446618965928279853852420672929419654111887530423760001 : Int) * (51648510170519844841249 : Int) * (888261614103847404139952958496891898430652126305070893180056532338187967060832999239462463245165903251768999748759775390625 : Int) = (367526782744482058858904099112990543984153805241562724505735641985458931243389065344861247484624592345417521081249 : Int) * 228471859154286981963857576796012257859415620233837203666932521954454952493287580472625429062890625 * 3887838166992831213365025 := rfl
  have hBridge15 : (q11EdgeS000G008082P03LogP4 * (q11EdgeS000G008082P03LogY ^ 2)) = N3.frac (367526782744482058858904099112990543984153805241562724505735641985458931243389065344861247484624592345417521081249) (888261614103847404139952958496891898430652126305070893180056532338187967060832999239462463245165903251768999748759775390625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (888261614103847404139952958496891898430652126305070893180056532338187967060832999239462463245165903251768999748759775390625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (888261614103847404139952958496891898430652126305070893180056532338187967060832999239462463245165903251768999748759775390625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (367526782744482058858904099112990543984153805241562724505735641985458931243389065344861247484624592345417521081249 : Int) * 888261614103847404139952958496891898430652126305070893180056532338187967060832999239462463245165903251768999748759775390625 = (367526782744482058858904099112990543984153805241562724505735641985458931243389065344861247484624592345417521081249 : Int) * 888261614103847404139952958496891898430652126305070893180056532338187967060832999239462463245165903251768999748759775390625 := rfl
  have hBridge19 : (q11EdgeS000G008082P03LogP4 * (q11EdgeS000G008082P03LogY ^ 2)) = q11EdgeS000G008082P03LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G008082P03LogY ^ 2) 4 q11EdgeS000G008082P03LogP4 q11EdgeS000G008082P03LogP5 q11EdgeS000G008082P03LogP4_exact hBridge19
theorem q11EdgeS000G008082P03LogP6_exact : (q11EdgeS000G008082P03LogY ^ 2) ^ (6 : Nat) = q11EdgeS000G008082P03LogP6 := by
  have hBridge1 : q11EdgeS000G008082P03LogP6 = N3.frac (18982210776516819030387207946510215765572908059914132270184794967034814669239402884009489492803462059020977762237243284621434997235640001) (3453417405587595681371633939396257931338479009842012290006274431793477854814004399471189072030652374063141789996633810180094275773722804590087890625) := rfl
  have hBridge2 : q11EdgeS000G008082P03LogP5 = N3.frac (367526782744482058858904099112990543984153805241562724505735641985458931243389065344861247484624592345417521081249) (888261614103847404139952958496891898430652126305070893180056532338187967060832999239462463245165903251768999748759775390625) := rfl
  have hBridge3 : q11EdgeS000G008082P03LogY = N3.frac (-227263085807) (1971760169745) := rfl
  have hInt4 : (1971760169745 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1971760169745 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3887838166992831213365025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-227263085807 : Int) * (-227263085807 : Int) * (3887838166992831213365025 : Int) = (51648510170519844841249 : Int) * 1971760169745 * 1971760169745 := rfl
  have hBridge8 : (q11EdgeS000G008082P03LogY * q11EdgeS000G008082P03LogY) = N3.frac (51648510170519844841249) (3887838166992831213365025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G008082P03LogY ^ 2) = (q11EdgeS000G008082P03LogY * q11EdgeS000G008082P03LogY) := pow_two q11EdgeS000G008082P03LogY
  have hBridge10 : (q11EdgeS000G008082P03LogY ^ 2) = N3.frac (51648510170519844841249) (3887838166992831213365025) := hBridge9.trans hBridge8
  have hInt11 : (888261614103847404139952958496891898430652126305070893180056532338187967060832999239462463245165903251768999748759775390625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3887838166992831213365025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (3453417405587595681371633939396257931338479009842012290006274431793477854814004399471189072030652374063141789996633810180094275773722804590087890625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (367526782744482058858904099112990543984153805241562724505735641985458931243389065344861247484624592345417521081249 : Int) * (51648510170519844841249 : Int) * (3453417405587595681371633939396257931338479009842012290006274431793477854814004399471189072030652374063141789996633810180094275773722804590087890625 : Int) = (18982210776516819030387207946510215765572908059914132270184794967034814669239402884009489492803462059020977762237243284621434997235640001 : Int) * 888261614103847404139952958496891898430652126305070893180056532338187967060832999239462463245165903251768999748759775390625 * 3887838166992831213365025 := rfl
  have hBridge15 : (q11EdgeS000G008082P03LogP5 * (q11EdgeS000G008082P03LogY ^ 2)) = N3.frac (18982210776516819030387207946510215765572908059914132270184794967034814669239402884009489492803462059020977762237243284621434997235640001) (3453417405587595681371633939396257931338479009842012290006274431793477854814004399471189072030652374063141789996633810180094275773722804590087890625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (3453417405587595681371633939396257931338479009842012290006274431793477854814004399471189072030652374063141789996633810180094275773722804590087890625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (3453417405587595681371633939396257931338479009842012290006274431793477854814004399471189072030652374063141789996633810180094275773722804590087890625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (18982210776516819030387207946510215765572908059914132270184794967034814669239402884009489492803462059020977762237243284621434997235640001 : Int) * 3453417405587595681371633939396257931338479009842012290006274431793477854814004399471189072030652374063141789996633810180094275773722804590087890625 = (18982210776516819030387207946510215765572908059914132270184794967034814669239402884009489492803462059020977762237243284621434997235640001 : Int) * 3453417405587595681371633939396257931338479009842012290006274431793477854814004399471189072030652374063141789996633810180094275773722804590087890625 := rfl
  have hBridge19 : (q11EdgeS000G008082P03LogP5 * (q11EdgeS000G008082P03LogY ^ 2)) = q11EdgeS000G008082P03LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G008082P03LogY ^ 2) 5 q11EdgeS000G008082P03LogP5 q11EdgeS000G008082P03LogP6 q11EdgeS000G008082P03LogP5_exact hBridge19
def q11EdgeS000G008082P03LogPositive : QI := ⟨((1269658176025 : Rat) / 1099511627776), ((634829088015 : Rat) / 549755813888)⟩
theorem q11EdgeS000G008082P03LogPositive_exact : logPos q11EdgeS000G008082P03LogArgument q11EdgeS000G008082P03LogK = q11EdgeS000G008082P03LogPositive := by
  refine q11LogPos082_exact q11EdgeS000G008082P03LogArgument q11EdgeS000G008082P03LogK q11EdgeS000G008082P03LogDown q11EdgeS000G008082P03LogUp q11EdgeS000G008082P03LogY q11EdgeS000G008082P03LogH0 q11EdgeS000G008082P03LogP6 q11EdgeS000G008082P03LogPositive
    q11EdgeS000G008082P03LogDown_exact q11EdgeS000G008082P03LogUp_exact q11EdgeS000G008082P03LogY_exact q11EdgeS000G008082P03LogH0_exact q11EdgeS000G008082P03LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G008082P03LogDown = N3.frac (872248541969) (1099511627776) := rfl
  have hBridge5 : q11EdgeS000G008082P03LogUp = N3.frac (436124270985) (549755813888) := rfl
  have hBridge6 : q11EdgeS000G008082P03LogY = N3.frac (-227263085807) (1971760169745) := rfl
  have hBridge7 : q11EdgeS000G008082P03LogH0 = N3.frac (68701454163425985740684507058185475843414169730910523556135997195576315813948735341818067502731133264571514666491917763415068) (68396144285996250118776377804260676179160213725490458774864352990040473463684140941438609669877774550386212980654502705078125) := rfl
  have hBridge8 : q11EdgeS000G008082P03LogP6 = N3.frac (18982210776516819030387207946510215765572908059914132270184794967034814669239402884009489492803462059020977762237243284621434997235640001) (3453417405587595681371633939396257931338479009842012290006274431793477854814004399471189072030652374063141789996633810180094275773722804590087890625) := rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt11 : (0 : Int) * 1099511627776 < (872248541969 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 872248541968 rfl
  have hBridge12 : (0 : Rat) < q11EdgeS000G008082P03LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (1971760169745 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1971760169744 rfl
  have hInt14 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt15 : (-227263085807 : Int) * 1 < (0 : Int) * 1971760169745 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 227263085806 rfl
  have hBridge16 : q11EdgeS000G008082P03LogY < (0 : Rat) := by simpa only [hBridge6, hBridge1] using N3.lt hInt13 hInt14 hInt15
  have hBridge17 : (-q11EdgeS000G008082P03LogY) = N3.frac (227263085807) (1971760169745) := (congrArg (fun a : Rat => -a) hBridge6).trans (N3.neg (-227263085807) (1971760169745))
  have hInt18 : (1971760169745 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (68396144285996250118776377804260676179160213725490458774864352990040473463684140941438609669877774550386212980654502705078125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (134860793067259477960631987111025281247249421046923545827304461390991802251174009835755497107174999160872360362043044654963405423486328125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (-227263085807 : Int) * (68701454163425985740684507058185475843414169730910523556135997195576315813948735341818067502731133264571514666491917763415068 : Int) * (134860793067259477960631987111025281247249421046923545827304461390991802251174009835755497107174999160872360362043044654963405423486328125 : Int) = (-15613304472608357198478741578479902938322960151395580415177429912019771621642362487486732950256103745956668170738911694338986124240739876 : Int) * 1971760169745 * 68396144285996250118776377804260676179160213725490458774864352990040473463684140941438609669877774550386212980654502705078125 := rfl
  have hBridge22 : (q11EdgeS000G008082P03LogY * q11EdgeS000G008082P03LogH0) = N3.frac (-15613304472608357198478741578479902938322960151395580415177429912019771621642362487486732950256103745956668170738911694338986124240739876) (134860793067259477960631987111025281247249421046923545827304461390991802251174009835755497107174999160872360362043044654963405423486328125) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (134860793067259477960631987111025281247249421046923545827304461390991802251174009835755497107174999160872360362043044654963405423486328125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (134860793067259477960631987111025281247249421046923545827304461390991802251174009835755497107174999160872360362043044654963405423486328125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (2 : Int) * (-15613304472608357198478741578479902938322960151395580415177429912019771621642362487486732950256103745956668170738911694338986124240739876 : Int) * (134860793067259477960631987111025281247249421046923545827304461390991802251174009835755497107174999160872360362043044654963405423486328125 : Int) = (-31226608945216714396957483156959805876645920302791160830354859824039543243284724974973465900512207491913336341477823388677972248481479752 : Int) * 1 * 134860793067259477960631987111025281247249421046923545827304461390991802251174009835755497107174999160872360362043044654963405423486328125 := rfl
  have hBridge27 : ((2 : Rat) * (q11EdgeS000G008082P03LogY * q11EdgeS000G008082P03LogH0)) = N3.frac (-31226608945216714396957483156959805876645920302791160830354859824039543243284724974973465900512207491913336341477823388677972248481479752) (134860793067259477960631987111025281247249421046923545827304461390991802251174009835755497107174999160872360362043044654963405423486328125) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge22).trans (N3.mul hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (1971760169745 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (3453417405587595681371633939396257931338479009842012290006274431793477854814004399471189072030652374063141789996633810180094275773722804590087890625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (6809310889841735172167761870771968581513761927496205678575147840748161319791959780104488552904148156925827691191765824539308798219698518389129164363218994140625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (227263085807 : Int) * (18982210776516819030387207946510215765572908059914132270184794967034814669239402884009489492803462059020977762237243284621434997235640001 : Int) * (6809310889841735172167761870771968581513761927496205678575147840748161319791959780104488552904148156925827691191765824539308798219698518389129164363218994140625 : Int) = (4313955796510101943881578579982903431733480000934787339170954766339934822531696741054091878805258106905953367592361464884055705288236061345824565807 : Int) * 1971760169745 * 3453417405587595681371633939396257931338479009842012290006274431793477854814004399471189072030652374063141789996633810180094275773722804590087890625 := rfl
  have hBridge32 : ((-q11EdgeS000G008082P03LogY) * q11EdgeS000G008082P03LogP6) = N3.frac (4313955796510101943881578579982903431733480000934787339170954766339934822531696741054091878805258106905953367592361464884055705288236061345824565807) (6809310889841735172167761870771968581513761927496205678575147840748161319791959780104488552904148156925827691191765824539308798219698518389129164363218994140625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge8).trans (N3.mul hInt28 hInt29 hInt30 hInt31)
  have hInt33 : (1971760169745 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1971760169745 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (3887838166992831213365025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (-227263085807 : Int) * (-227263085807 : Int) * (3887838166992831213365025 : Int) = (51648510170519844841249 : Int) * 1971760169745 * 1971760169745 := rfl
  have hBridge37 : (q11EdgeS000G008082P03LogY * q11EdgeS000G008082P03LogY) = N3.frac (51648510170519844841249) (3887838166992831213365025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt33 hInt34 hInt35 hInt36)
  have hBridge38 : (q11EdgeS000G008082P03LogY ^ 2) = (q11EdgeS000G008082P03LogY * q11EdgeS000G008082P03LogY) := pow_two q11EdgeS000G008082P03LogY
  have hBridge39 : (q11EdgeS000G008082P03LogY ^ 2) = N3.frac (51648510170519844841249) (3887838166992831213365025) := hBridge38.trans hBridge37
  have hInt40 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (3887838166992831213365025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : (3887838166992831213365025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt43 : ((1 : Int) * 3887838166992831213365025 - (51648510170519844841249 : Int) * 1) * (3887838166992831213365025 : Int) = (3836189656822311368523776 : Int) * 1 * 3887838166992831213365025 := rfl
  have hBridge44 : ((1 : Rat) - (q11EdgeS000G008082P03LogY ^ 2)) = N3.frac (3836189656822311368523776) (3887838166992831213365025) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge39).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (6809310889841735172167761870771968581513761927496205678575147840748161319791959780104488552904148156925827691191765824539308798219698518389129164363218994140625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (3887838166992831213365025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (6718851681499673830232159847537799315186007195561968733693640819087129531362637970694077906463365343872740469939706987211719190781948767161956486348800000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt48 : (3836189656822311368523776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (4313955796510101943881578579982903431733480000934787339170954766339934822531696741054091878805258106905953367592361464884055705288236061345824565807 : Int) * 3887838166992831213365025 * (6718851681499673830232159847537799315186007195561968733693640819087129531362637970694077906463365343872740469939706987211719190781948767161956486348800000000000 : Int) = (4313955796510101943881578579982903431733480000934787339170954766339934822531696741054091878805258106905953367592361464884055705288236061345824565807 : Int) * 6809310889841735172167761870771968581513761927496205678575147840748161319791959780104488552904148156925827691191765824539308798219698518389129164363218994140625 * (3836189656822311368523776 : Int) := rfl
  have hBridge50 : (((-q11EdgeS000G008082P03LogY) * q11EdgeS000G008082P03LogP6) / ((1 : Rat) - (q11EdgeS000G008082P03LogY ^ 2))) = N3.frac (4313955796510101943881578579982903431733480000934787339170954766339934822531696741054091878805258106905953367592361464884055705288236061345824565807) (6718851681499673830232159847537799315186007195561968733693640819087129531362637970694077906463365343872740469939706987211719190781948767161956486348800000000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge32 hBridge44).trans (N3.div hInt45 hInt48 hInt46 hInt47 hInt49)
  have hInt51 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt52 : (6718851681499673830232159847537799315186007195561968733693640819087129531362637970694077906463365343872740469939706987211719190781948767161956486348800000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt53 : (3359425840749836915116079923768899657593003597780984366846820409543564765681318985347038953231682671936370234969853493605859595390974383580978243174400000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (2 : Int) * (4313955796510101943881578579982903431733480000934787339170954766339934822531696741054091878805258106905953367592361464884055705288236061345824565807 : Int) * (3359425840749836915116079923768899657593003597780984366846820409543564765681318985347038953231682671936370234969853493605859595390974383580978243174400000000000 : Int) = (4313955796510101943881578579982903431733480000934787339170954766339934822531696741054091878805258106905953367592361464884055705288236061345824565807 : Int) * 1 * 6718851681499673830232159847537799315186007195561968733693640819087129531362637970694077906463365343872740469939706987211719190781948767161956486348800000000000 := rfl
  have hBridge55 : ((2 : Rat) * (((-q11EdgeS000G008082P03LogY) * q11EdgeS000G008082P03LogP6) / ((1 : Rat) - (q11EdgeS000G008082P03LogY ^ 2)))) = N3.frac (4313955796510101943881578579982903431733480000934787339170954766339934822531696741054091878805258106905953367592361464884055705288236061345824565807) (3359425840749836915116079923768899657593003597780984366846820409543564765681318985347038953231682671936370234969853493605859595390974383580978243174400000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge50).trans (N3.mul hInt51 hInt52 hInt53 hInt54)
  have hInt56 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge57 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt56
  have hBridge58 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge60 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge61 : (q11EdgeS000G008082P03LogK : Rat) = (2 : Rat) := by simp only [q11EdgeS000G008082P03LogK, Int.cast_ofNat]
  have hBridge62 : (q11EdgeS000G008082P03LogK : Rat) = N3.frac (2) (1) := hBridge61.trans hBridge60
  have hInt63 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt64 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt65 : (0 : Int) * 1 ≤ (2 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hBridge66 : (0 : Rat) ≤ (q11EdgeS000G008082P03LogK : Rat) := by simpa only [hBridge1, hBridge62] using N3.le hInt63 hInt64 hInt65
  have hInt67 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt68 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : ((436124270985 : Int) * 1099511627776 - (872248541969 : Int) * 549755813888) * (1099511627776 : Int) = (1 : Int) * 549755813888 * 1099511627776 := rfl
  have hBridge71 : (q11EdgeS000G008082P03LogUp - q11EdgeS000G008082P03LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt67 hInt68 hInt69 hInt70)
  have hInt72 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt73 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (872248541969 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (872248541969 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : (1 : Int) * 1099511627776 * (872248541969 : Int) = (1 : Int) * 1099511627776 * (872248541969 : Int) := rfl
  have hBridge77 : ((q11EdgeS000G008082P03LogUp - q11EdgeS000G008082P03LogDown) / q11EdgeS000G008082P03LogDown) = N3.frac (1) (872248541969) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge71 hBridge4).trans (N3.div hInt72 hInt75 hInt73 hInt74 hInt76)
  have hInt78 : (134860793067259477960631987111025281247249421046923545827304461390991802251174009835755497107174999160872360362043044654963405423486328125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt79 : (3359425840749836915116079923768899657593003597780984366846820409543564765681318985347038953231682671936370234969853493605859595390974383580978243174400000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt80 : (1055819549949948744750767976041654178100658273588309372437572128713691783499843109680497956729957411180002073847668240847555872837163377696878876426240000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt81 : ((-31226608945216714396957483156959805876645920302791160830354859824039543243284724974973465900512207491913336341477823388677972248481479752 : Int) * 3359425840749836915116079923768899657593003597780984366846820409543564765681318985347038953231682671936370234969853493605859595390974383580978243174400000000000 - (4313955796510101943881578579982903431733480000934787339170954766339934822531696741054091878805258106905953367592361464884055705288236061345824565807 : Int) * 134860793067259477960631987111025281247249421046923545827304461390991802251174009835755497107174999160872360362043044654963405423486328125) * (1055819549949948744750767976041654178100658273588309372437572128713691783499843109680497956729957411180002073847668240847555872837163377696878876426240000000000 : Int) = (-244471825008040357503418514810200872705493546853293306702932466428111564737355196988050418101234453568128370589737577941509534833208013071741364888570027056567 : Int) * 134860793067259477960631987111025281247249421046923545827304461390991802251174009835755497107174999160872360362043044654963405423486328125 * 3359425840749836915116079923768899657593003597780984366846820409543564765681318985347038953231682671936370234969853493605859595390974383580978243174400000000000 := rfl
  have hBridge82 : (((2 : Rat) * (q11EdgeS000G008082P03LogY * q11EdgeS000G008082P03LogH0)) - ((2 : Rat) * (((-q11EdgeS000G008082P03LogY) * q11EdgeS000G008082P03LogP6) / ((1 : Rat) - (q11EdgeS000G008082P03LogY ^ 2))))) = N3.frac (-244471825008040357503418514810200872705493546853293306702932466428111564737355196988050418101234453568128370589737577941509534833208013071741364888570027056567) (1055819549949948744750767976041654178100658273588309372437572128713691783499843109680497956729957411180002073847668240847555872837163377696878876426240000000000) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge27 hBridge55).trans (N3.sub hInt78 hInt79 hInt80 hInt81)
  have hInt83 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt84 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt85 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt86 : (2 : Int) * (693147180559945309417 : Int) * (500000000000000000000 : Int) = (693147180559945309417 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge87 : ((q11EdgeS000G008082P03LogK : Rat) * L2.lo) = N3.frac (693147180559945309417) (500000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge58).trans (N3.mul hInt83 hInt84 hInt85 hInt86)
  have hInt88 : (1055819549949948744750767976041654178100658273588309372437572128713691783499843109680497956729957411180002073847668240847555872837163377696878876426240000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt90 : (51553688962399841052283592580158895415071204765054168576053326597348231616203276839868064293454951717773538762093175822634564103377118051605413888000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt91 : ((-244471825008040357503418514810200872705493546853293306702932466428111564737355196988050418101234453568128370589737577941509534833208013071741364888570027056567 : Int) * 500000000000000000000 + (693147180559945309417 : Int) * 1055819549949948744750767976041654178100658273588309372437572128713691783499843109680497956729957411180002073847668240847555872837163377696878876426240000000000) * (51553688962399841052283592580158895415071204765054168576053326597348231616203276839868064293454951717773538762093175822634564103377118051605413888000000000000000000000 : Int) = (59531487473032923769733115699730395373629019208187733544628275807999425965063738216761023034523112371801465303048120905431999275221009712694995970038222633845582419717 : Int) * 1055819549949948744750767976041654178100658273588309372437572128713691783499843109680497956729957411180002073847668240847555872837163377696878876426240000000000 * 500000000000000000000 := rfl
  have hBridge92 : ((((2 : Rat) * (q11EdgeS000G008082P03LogY * q11EdgeS000G008082P03LogH0)) - ((2 : Rat) * (((-q11EdgeS000G008082P03LogY) * q11EdgeS000G008082P03LogP6) / ((1 : Rat) - (q11EdgeS000G008082P03LogY ^ 2))))) + ((q11EdgeS000G008082P03LogK : Rat) * L2.lo)) = N3.frac (59531487473032923769733115699730395373629019208187733544628275807999425965063738216761023034523112371801465303048120905431999275221009712694995970038222633845582419717) (51553688962399841052283592580158895415071204765054168576053326597348231616203276839868064293454951717773538762093175822634564103377118051605413888000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge82 hBridge87).trans (N3.add hInt88 hInt89 hInt90 hInt91)
  have hInt93 : (134860793067259477960631987111025281247249421046923545827304461390991802251174009835755497107174999160872360362043044654963405423486328125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (3359425840749836915116079923768899657593003597780984366846820409543564765681318985347038953231682671936370234969853493605859595390974383580978243174400000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt95 : (12317894749416068688758959720485965411174346525196942678438341501659737474164836279605809495182836463766690861556129476554818516433572739796920224972800000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt96 : ((-31226608945216714396957483156959805876645920302791160830354859824039543243284724974973465900512207491913336341477823388677972248481479752 : Int) * 3359425840749836915116079923768899657593003597780984366846820409543564765681318985347038953231682671936370234969853493605859595390974383580978243174400000000000 + (4313955796510101943881578579982903431733480000934787339170954766339934822531696741054091878805258106905953367592361464884055705288236061345824565807 : Int) * 134860793067259477960631987111025281247249421046923545827304461390991802251174009835755497107174999160872360362043044654963405423486328125) * (12317894749416068688758959720485965411174346525196942678438341501659737474164836279605809495182836463766690861556129476554818516433572739796920224972800000000000 : Int) = (-2852171291728835161698808591863878605310883421455709724860690334507381253649317776162022435080005284516925764096294751288600588978277077331535525916780935510697 : Int) * 134860793067259477960631987111025281247249421046923545827304461390991802251174009835755497107174999160872360362043044654963405423486328125 * 3359425840749836915116079923768899657593003597780984366846820409543564765681318985347038953231682671936370234969853493605859595390974383580978243174400000000000 := rfl
  have hBridge97 : (((2 : Rat) * (q11EdgeS000G008082P03LogY * q11EdgeS000G008082P03LogH0)) + ((2 : Rat) * (((-q11EdgeS000G008082P03LogY) * q11EdgeS000G008082P03LogP6) / ((1 : Rat) - (q11EdgeS000G008082P03LogY ^ 2))))) = N3.frac (-2852171291728835161698808591863878605310883421455709724860690334507381253649317776162022435080005284516925764096294751288600588978277077331535525916780935510697) (12317894749416068688758959720485965411174346525196942678438341501659737474164836279605809495182836463766690861556129476554818516433572739796920224972800000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge27 hBridge55).trans (N3.add hInt93 hInt94 hInt95 hInt96)
  have hInt98 : (12317894749416068688758959720485965411174346525196942678438341501659737474164836279605809495182836463766690861556129476554818516433572739796920224972800000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (872248541969 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt100 : (12317894749416068688758959720485965411174346525196942678438341501659737474164836279605809495182836463766690861556129476554818516433572739796920224972800000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt101 : ((-2852171291728835161698808591863878605310883421455709724860690334507381253649317776162022435080005284516925764096294751288600588978277077331535525916780935510697 : Int) * 872248541969 + (1 : Int) * 12317894749416068688758959720485965411174346525196942678438341501659737474164836279605809495182836463766690861556129476554818516433572739796920224972800000000000) * (12317894749416068688758959720485965411174346525196942678438341501659737474164836279605809495182836463766690861556129476554818516433572739796920224972800000000000 : Int) = (-2852171291714713160736090042867320655501918006349000065959930667655038276417855267430950031578906564418730521957603112904806569100795375410117461225580935510697 : Int) * 12317894749416068688758959720485965411174346525196942678438341501659737474164836279605809495182836463766690861556129476554818516433572739796920224972800000000000 * 872248541969 := rfl
  have hBridge102 : ((((2 : Rat) * (q11EdgeS000G008082P03LogY * q11EdgeS000G008082P03LogH0)) + ((2 : Rat) * (((-q11EdgeS000G008082P03LogY) * q11EdgeS000G008082P03LogP6) / ((1 : Rat) - (q11EdgeS000G008082P03LogY ^ 2))))) + ((q11EdgeS000G008082P03LogUp - q11EdgeS000G008082P03LogDown) / q11EdgeS000G008082P03LogDown)) = N3.frac (-2852171291714713160736090042867320655501918006349000065959930667655038276417855267430950031578906564418730521957603112904806569100795375410117461225580935510697) (12317894749416068688758959720485965411174346525196942678438341501659737474164836279605809495182836463766690861556129476554818516433572739796920224972800000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge97 hBridge77).trans (N3.add hInt98 hInt99 hInt100 hInt101)
  have hInt103 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt105 : (250000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt106 : (2 : Int) * (693147180559945309418 : Int) * (250000000000000000000 : Int) = (346573590279972654709 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge107 : ((q11EdgeS000G008082P03LogK : Rat) * L2.hi) = N3.frac (346573590279972654709) (250000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge59).trans (N3.mul hInt103 hInt104 hInt105 hInt106)
  have hInt108 : (12317894749416068688758959720485965411174346525196942678438341501659737474164836279605809495182836463766690861556129476554818516433572739796920224972800000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (250000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt110 : (120291940912266295788661716020370755968499477785126393344124428727145873771140979293025483351394887341471590444884076919480649574546608787079299072000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt111 : ((-2852171291714713160736090042867320655501918006349000065959930667655038276417855267430950031578906564418730521957603112904806569100795375410117461225580935510697 : Int) * 250000000000000000000 + (346573590279972654709 : Int) * 12317894749416068688758959720485965411174346525196942678438341501659737474164836279605809495182836463766690861556129476554818516433572739796920224972800000000000) * (120291940912266295788661716020370755968499477785126393344124428727145873771140979293025483351394887341471590444884076919480649574546608787079299072000000000000000000000 : Int) = (138906804104190341108821557916075235657995946769434077910089318034973828529889920882399655842440241365277430309127591058055570434595217676431306672673201695400550129567 : Int) * 12317894749416068688758959720485965411174346525196942678438341501659737474164836279605809495182836463766690861556129476554818516433572739796920224972800000000000 * 250000000000000000000 := rfl
  have hBridge112 : (((((2 : Rat) * (q11EdgeS000G008082P03LogY * q11EdgeS000G008082P03LogH0)) + ((2 : Rat) * (((-q11EdgeS000G008082P03LogY) * q11EdgeS000G008082P03LogP6) / ((1 : Rat) - (q11EdgeS000G008082P03LogY ^ 2))))) + ((q11EdgeS000G008082P03LogUp - q11EdgeS000G008082P03LogDown) / q11EdgeS000G008082P03LogDown)) + ((q11EdgeS000G008082P03LogK : Rat) * L2.hi)) = N3.frac (138906804104190341108821557916075235657995946769434077910089318034973828529889920882399655842440241365277430309127591058055570434595217676431306672673201695400550129567) (120291940912266295788661716020370755968499477785126393344124428727145873771140979293025483351394887341471590444884076919480649574546608787079299072000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge102 hBridge107).trans (N3.add hInt108 hInt109 hInt110 hInt111)
  have hInt113 : 0 < (51553688962399841052283592580158895415071204765054168576053326597348231616203276839868064293454951717773538762093175822634564103377118051605413888000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt114 : (1269658176025 : Int) * 51553688962399841052283592580158895415071204765054168576053326597348231616203276839868064293454951717773538762093175822634564103377118051605413888000000000000000000000 ≤ (59531487473032923769733115699730395373629019208187733544628275807999425965063738216761023034523112371801465303048120905431999275221009712694995970038222633845582419717 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 40225920507477427743941504224861476446901202055655733766955129332940206167439450604093984320401438167566525123762913961573363237149490773202657877442356929807507259392 rfl
  have hInt115 : (59531487473032923769733115699730395373629019208187733544628275807999425965063738216761023034523112371801465303048120905431999275221009712694995970038222633845582419717 : Int) * 1099511627776 < ((1269658176025 : Int)+1) * 51553688962399841052283592580158895415071204765054168576053326597348231616203276839868064293454951717773538762093175822634564103377118051605413888000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 11327768454922413308342088355297418968170002709398434809098197264408025448763826235774079973053513550207013638330261861061200866227627278402756010557643070192492740607 rfl
  have hBridge116 : (rdn ((((2 : Rat) * (q11EdgeS000G008082P03LogY * q11EdgeS000G008082P03LogH0)) - ((2 : Rat) * (((-q11EdgeS000G008082P03LogY) * q11EdgeS000G008082P03LogP6) / ((1 : Rat) - (q11EdgeS000G008082P03LogY ^ 2))))) + ((q11EdgeS000G008082P03LogK : Rat) * L2.lo))) = N3.frac (1269658176025) 1099511627776 := root129_rdn_cert (1269658176025 : Int) hInt113 hBridge92 hInt114 hInt115
  have hInt117 : 0 < (120291940912266295788661716020370755968499477785126393344124428727145873771140979293025483351394887341471590444884076919480649574546608787079299072000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt118 : ((1269658176030 : Int)-1) * 120291940912266295788661716020370755968499477785126393344124428727145873771140979293025483351394887341471590444884076919480649574546608787079299072000000000000000000000 < (138906804104190341108821557916075235657995946769434077910089318034973828529889920882399655842440241365277430309127591058055570434595217676431306672673201695400550129567 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 104012031332641476099038124309009517768130206719682344454187693177648432103506751355519632653755592050054758783203729227045353827507588378250068315421805286099876052991 rfl
  have hInt119 : (138906804104190341108821557916075235657995946769434077910089318034973828529889920882399655842440241365277430309127591058055570434595217676431306672673201695400550129567 : Int) * 1099511627776 ≤ (1269658176030 : Int) * 120291940912266295788661716020370755968499477785126393344124428727145873771140979293025483351394887341471590444884076919480649574546608787079299072000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 16279909579624819689623591711361238200369271065444048889936735549497441667634227937505850697639295291416831661680347692435295747039020408829230756578194713900123947008 rfl
  have hBridge120 : (rup (((((2 : Rat) * (q11EdgeS000G008082P03LogY * q11EdgeS000G008082P03LogH0)) + ((2 : Rat) * (((-q11EdgeS000G008082P03LogY) * q11EdgeS000G008082P03LogP6) / ((1 : Rat) - (q11EdgeS000G008082P03LogY ^ 2))))) + ((q11EdgeS000G008082P03LogUp - q11EdgeS000G008082P03LogDown) / q11EdgeS000G008082P03LogDown)) + ((q11EdgeS000G008082P03LogK : Rat) * L2.hi))) = N3.frac (1269658176030) 1099511627776 := root129_rup_cert (1269658176030 : Int) hInt117 hBridge112 hInt118 hInt119
  have hBridge121 : q11EdgeS000G008082P03LogPositive.lo = N3.frac (1269658176025) (1099511627776) := rfl
  have hBridge122 : q11EdgeS000G008082P03LogPositive.hi = N3.frac (634829088015) (549755813888) := rfl
  have hInt123 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt124 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt125 : (1269658176025 : Int) * 1099511627776 = (1269658176025 : Int) * 1099511627776 := rfl
  have hBridge126 : (rdn ((((2 : Rat) * (q11EdgeS000G008082P03LogY * q11EdgeS000G008082P03LogH0)) - ((2 : Rat) * (((-q11EdgeS000G008082P03LogY) * q11EdgeS000G008082P03LogP6) / ((1 : Rat) - (q11EdgeS000G008082P03LogY ^ 2))))) + ((q11EdgeS000G008082P03LogK : Rat) * L2.lo))) = q11EdgeS000G008082P03LogPositive.lo := by simpa only [hBridge116, hBridge121] using N3.eq hInt123 hInt124 hInt125
  have hInt127 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt128 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt129 : (1269658176030 : Int) * 549755813888 = (634829088015 : Int) * 1099511627776 := rfl
  have hBridge130 : (rup (((((2 : Rat) * (q11EdgeS000G008082P03LogY * q11EdgeS000G008082P03LogH0)) + ((2 : Rat) * (((-q11EdgeS000G008082P03LogY) * q11EdgeS000G008082P03LogP6) / ((1 : Rat) - (q11EdgeS000G008082P03LogY ^ 2))))) + ((q11EdgeS000G008082P03LogUp - q11EdgeS000G008082P03LogDown) / q11EdgeS000G008082P03LogDown)) + ((q11EdgeS000G008082P03LogK : Rat) * L2.hi))) = q11EdgeS000G008082P03LogPositive.hi := by simpa only [hBridge120, hBridge122] using N3.eq hInt127 hInt128 hInt129
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge66, abs_of_neg hBridge16]
  exact ⟨hBridge126, hBridge130⟩
def q11EdgeS000G008082P03LogValue : QI := ⟨((1269658176025 : Rat) / 1099511627776), ((634829088015 : Rat) / 549755813888)⟩
theorem q11EdgeS000G008082P03LogValue_exact : logI q11EdgeS000G008082P03LogArgument = q11EdgeS000G008082P03LogValue := by
  refine q11LogI082_exact q11EdgeS000G008082P03LogArgument q11EdgeS000G008082P03LogK q11EdgeS000G008082P03LogPositive q11EdgeS000G008082P03LogValue q11EdgeS000G008082P03LogK_exact q11EdgeS000G008082P03LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G008082P03LogArgument = N3.frac (4958580414553892094171803724108199267926001) (1562632827896797298305122919955207251562500) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (1562632827896797298305122919955207251562500 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1562632827896797298305122919955207251562499 rfl
  have hInt7 : (0 : Int) * 1562632827896797298305122919955207251562500 < (4958580414553892094171803724108199267926001 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 4958580414553892094171803724108199267926000 rfl
  have hBridge8 : (0 : Rat) < q11EdgeS000G008082P03LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS000G008082P03LogPositive.lo = N3.frac (1269658176025) (1099511627776) := rfl
  have hBridge10 : q11EdgeS000G008082P03LogPositive.hi = N3.frac (634829088015) (549755813888) := rfl
  have hBridge11 : q11EdgeS000G008082P03LogValue.lo = N3.frac (1269658176025) (1099511627776) := rfl
  have hBridge12 : q11EdgeS000G008082P03LogValue.hi = N3.frac (634829088015) (549755813888) := rfl
  have hInt13 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1269658176025 : Int) * 1099511627776 = (1269658176025 : Int) * 1099511627776 := rfl
  have hBridge16 : q11EdgeS000G008082P03LogPositive.lo = q11EdgeS000G008082P03LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (634829088015 : Int) * 549755813888 = (634829088015 : Int) * 549755813888 := rfl
  have hBridge20 : q11EdgeS000G008082P03LogPositive.hi = q11EdgeS000G008082P03LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS000G008082P03AtanMagnitude : Rat := ((2226708813601054931751 : Rat) / 18662100237500000000)
def q11EdgeS000G008082P03AtanReduced : Rat := ((18662100237500000000 : Rat) / 2226708813601054931751)
def q11EdgeS000G008082P03AtanRatio : Rat := ((18662100237500000000 : Rat) / 2226708813601054931751)
def q11EdgeS000G008082P03AtanDown : Rat := ((4607516727 : Rat) / 549755813888)
def q11EdgeS000G008082P03AtanUp : Rat := ((9215033455 : Rat) / 1099511627776)
def q11EdgeS000G008082P03AtanIndex : Nat := 0
theorem q11EdgeS000G008082P03AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS000G008082P03AtanArgument = q11EdgeS000G008082P03AtanMagnitude := by
  have hBridge1 : q11EdgeS000G008082P03AtanArgument = N3.frac (2226708813601054931751) (18662100237500000000) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (18662100237500000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 18662100237499999999 rfl
  have hInt5 : (0 : Int) * 18662100237500000000 ≤ (2226708813601054931751 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2226708813601054931751 rfl
  have hBridge6 : (0 : Rat) ≤ q11EdgeS000G008082P03AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS000G008082P03AtanMagnitude = N3.frac (2226708813601054931751) (18662100237500000000) := rfl
  have hInt8 : (18662100237500000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (18662100237500000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (2226708813601054931751 : Int) * 18662100237500000000 = (2226708813601054931751 : Int) * 18662100237500000000 := rfl
  have hBridge11 : q11EdgeS000G008082P03AtanArgument = q11EdgeS000G008082P03AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS000G008082P03AtanReduced_exact : q11AtanPArg082 q11EdgeS000G008082P03AtanMagnitude = q11EdgeS000G008082P03AtanReduced := by
  have hBridge1 : q11EdgeS000G008082P03AtanMagnitude = N3.frac (2226708813601054931751) (18662100237500000000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (18662100237500000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 18662100237499999999 rfl
  have hInt5 : (1 : Int) * 18662100237500000000 < (2226708813601054931751 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2208046713363554931750 rfl
  have hBridge6 : (1 : Rat) < q11EdgeS000G008082P03AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (18662100237500000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (2226708813601054931751 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (2226708813601054931751 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) * 18662100237500000000 * (2226708813601054931751 : Int) = (18662100237500000000 : Int) * 1 * (2226708813601054931751 : Int) := rfl
  have hBridge12 : ((1 : Rat) / q11EdgeS000G008082P03AtanMagnitude) = N3.frac (18662100237500000000) (2226708813601054931751) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS000G008082P03AtanReduced = N3.frac (18662100237500000000) (2226708813601054931751) := rfl
  have hInt14 : (2226708813601054931751 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (2226708813601054931751 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (18662100237500000000 : Int) * 2226708813601054931751 = (18662100237500000000 : Int) * 2226708813601054931751 := rfl
  have hBridge17 : ((1 : Rat) / q11EdgeS000G008082P03AtanMagnitude) = q11EdgeS000G008082P03AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS000G008082P03AtanIndex_exact : atIdx q11EdgeS000G008082P03AtanReduced = q11EdgeS000G008082P03AtanIndex := by
  have hBridge1 : q11EdgeS000G008082P03AtanReduced = N3.frac (18662100237500000000) (2226708813601054931751) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (2226708813601054931751 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2226708813601054931750 rfl
  have hInt11 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt12 : (18662100237500000000 : Int) * 8 < (1 : Int) * 2226708813601054931751 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2077412011701054931750 rfl
  have hBridge13 : q11EdgeS000G008082P03AtanReduced < ((1 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge9] using N3.lt hInt10 hInt11 hInt12
  simp only [atIdx, if_pos hBridge13, q11EdgeS000G008082P03AtanIndex]
theorem q11EdgeS000G008082P03AtanRatio_exact : (q11EdgeS000G008082P03AtanReduced - (q11EdgeS000G008082P03AtanIndex : Rat) / 4) / (1 + q11EdgeS000G008082P03AtanReduced * ((q11EdgeS000G008082P03AtanIndex : Rat) / 4)) = q11EdgeS000G008082P03AtanRatio := by
  have hBridge1 : q11EdgeS000G008082P03AtanReduced = N3.frac (18662100237500000000) (2226708813601054931751) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge3 : (q11EdgeS000G008082P03AtanIndex : Rat) = (0 : Rat) := by simp only [q11EdgeS000G008082P03AtanIndex, Nat.cast_zero]
  have hBridge4 : (q11EdgeS000G008082P03AtanIndex : Rat) = N3.frac (0) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (0 : Int) * 1 * (1 : Int) = (0 : Int) * 1 * (4 : Int) := rfl
  have hBridge11 : ((q11EdgeS000G008082P03AtanIndex : Rat) / (4 : Rat)) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (2226708813601054931751 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (2226708813601054931751 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : ((18662100237500000000 : Int) * 1 - (0 : Int) * 2226708813601054931751) * (2226708813601054931751 : Int) = (18662100237500000000 : Int) * 2226708813601054931751 * 1 := rfl
  have hBridge16 : (q11EdgeS000G008082P03AtanReduced - ((q11EdgeS000G008082P03AtanIndex : Rat) / (4 : Rat))) = N3.frac (18662100237500000000) (2226708813601054931751) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (2226708813601054931751 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (18662100237500000000 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 2226708813601054931751 * 1 := rfl
  have hBridge22 : (q11EdgeS000G008082P03AtanReduced * ((q11EdgeS000G008082P03AtanIndex : Rat) / (4 : Rat))) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : ((1 : Int) * 1 + (0 : Int) * 1) * (1 : Int) = (1 : Int) * 1 * 1 := rfl
  have hBridge27 : ((1 : Rat) + (q11EdgeS000G008082P03AtanReduced * ((q11EdgeS000G008082P03AtanIndex : Rat) / (4 : Rat)))) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (2226708813601054931751 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (2226708813601054931751 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (18662100237500000000 : Int) * 1 * (2226708813601054931751 : Int) = (18662100237500000000 : Int) * 2226708813601054931751 * (1 : Int) := rfl
  have hBridge33 : ((q11EdgeS000G008082P03AtanReduced - ((q11EdgeS000G008082P03AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS000G008082P03AtanReduced * ((q11EdgeS000G008082P03AtanIndex : Rat) / (4 : Rat))))) = N3.frac (18662100237500000000) (2226708813601054931751) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS000G008082P03AtanRatio = N3.frac (18662100237500000000) (2226708813601054931751) := rfl
  have hInt35 : (2226708813601054931751 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (2226708813601054931751 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (18662100237500000000 : Int) * 2226708813601054931751 = (18662100237500000000 : Int) * 2226708813601054931751 := rfl
  have hBridge38 : ((q11EdgeS000G008082P03AtanReduced - ((q11EdgeS000G008082P03AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS000G008082P03AtanReduced * ((q11EdgeS000G008082P03AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS000G008082P03AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS000G008082P03AtanDown_exact : rdn q11EdgeS000G008082P03AtanRatio = q11EdgeS000G008082P03AtanDown := by
  have hBridge1 : q11EdgeS000G008082P03AtanRatio = N3.frac (18662100237500000000) (2226708813601054931751) := rfl
  have hInt2 : 0 < (2226708813601054931751 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : (9215033454 : Int) * 2226708813601054931751 ≤ (18662100237500000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 202129791022848202046 rfl
  have hInt4 : (18662100237500000000 : Int) * 1099511627776 < ((9215033454 : Int)+1) * 2226708813601054931751 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2024579022578206729704 rfl
  have hBridge5 : (rdn q11EdgeS000G008082P03AtanRatio) = N3.frac (9215033454) 1099511627776 := root129_rdn_cert (9215033454 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS000G008082P03AtanDown = N3.frac (4607516727) (549755813888) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (9215033454 : Int) * 549755813888 = (4607516727 : Int) * 1099511627776 := rfl
  have hBridge10 : (rdn q11EdgeS000G008082P03AtanRatio) = q11EdgeS000G008082P03AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS000G008082P03AtanUp_exact : rup q11EdgeS000G008082P03AtanRatio = q11EdgeS000G008082P03AtanUp := by
  have hBridge1 : q11EdgeS000G008082P03AtanRatio = N3.frac (18662100237500000000) (2226708813601054931751) := rfl
  have hInt2 : 0 < (2226708813601054931751 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : ((9215033455 : Int)-1) * 2226708813601054931751 < (18662100237500000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 202129791022848202045 rfl
  have hInt4 : (18662100237500000000 : Int) * 1099511627776 ≤ (9215033455 : Int) * 2226708813601054931751 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2024579022578206729705 rfl
  have hBridge5 : (rup q11EdgeS000G008082P03AtanRatio) = N3.frac (9215033455) 1099511627776 := root129_rup_cert (9215033455 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS000G008082P03AtanUp = N3.frac (9215033455) (1099511627776) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (9215033455 : Int) * 1099511627776 = (9215033455 : Int) * 1099511627776 := rfl
  have hBridge10 : (rup q11EdgeS000G008082P03AtanRatio) = q11EdgeS000G008082P03AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS000G008082P03AtanH0 : Rat := ((88258427448606143850323780817041058179428751278445096896637786906905619185658353602662980597726946286803310320374978343 : Rat) / (35 * 2 ^ 390))
def q11EdgeS000G008082P03AtanH1 : Rat := ((292017170620258912734287290015021843224977477084870516536593867819610897219337870991155684500379 : Rat) / (105 * 2 ^ 312))
def q11EdgeS000G008082P03AtanH2 : Rat := ((193239202450514006748643217228744772762324476244351700431056405640805063 : Rat) / (35 * 2 ^ 234))
def q11EdgeS000G008082P03AtanH3 : Rat := ((91338862292644341917322207173148275819951315605 : Rat) / (7 * 2 ^ 156))
def q11EdgeS000G008082P03AtanH4 : Rat := ((302214085549702178846293 : Rat) / (9 * 2 ^ 78))
def q11EdgeS000G008082P03AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS000G008082P03AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS000G008082P03AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS000G008082P03AtanP1 : Rat := ((21229210389584792529 : Rat) / (1 * 2 ^ 78))
def q11EdgeS000G008082P03AtanP2 : Rat := ((450679373765254898585454749863974215841 : Rat) / (1 * 2 ^ 156))
def q11EdgeS000G008082P03AtanP3 : Rat := ((9567567243908917271035797044575104365547901459821450251889 : Rat) / (1 * 2 ^ 234))
def q11EdgeS000G008082P03AtanP4 : Rat := ((203111897937442325344957726986170103891076564360357495537780403456070855337281 : Rat) / (1 * 2 ^ 312))
def q11EdgeS000G008082P03AtanP5 : Rat := ((4311905213941836605766321367730746655407985887591983888629593610209875724430037920108190703973649 : Rat) / (1 * 2 ^ 390))
def q11EdgeS000G008082P03AtanP6 : Rat := ((91538342966718875267744219573733119307376219366107458155617213621074464591025935562889903055656581728430501548068321 : Rat) / (1 * 2 ^ 468))
theorem q11EdgeS000G008082P03AtanH6_exact : hsum (-q11EdgeS000G008082P03AtanDown ^ 2) 6 0 = q11EdgeS000G008082P03AtanH6 := by
  have hBridge1 : q11EdgeS000G008082P03AtanDown = N3.frac (4607516727) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (4607516727 : Int) * (4607516727 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (21229210389584792529 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS000G008082P03AtanDown * q11EdgeS000G008082P03AtanDown) = N3.frac (21229210389584792529) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G008082P03AtanDown ^ 2) = (q11EdgeS000G008082P03AtanDown * q11EdgeS000G008082P03AtanDown) := pow_two q11EdgeS000G008082P03AtanDown
  have hBridge8 : (q11EdgeS000G008082P03AtanDown ^ 2) = N3.frac (21229210389584792529) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G008082P03AtanDown ^ 2)) = N3.frac (-21229210389584792529) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (21229210389584792529) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G008082P03AtanH6 = N3.frac (0) (1) := rfl
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge15 : (0 : Rat) = q11EdgeS000G008082P03AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS000G008082P03AtanH5_exact : hsum (-q11EdgeS000G008082P03AtanDown ^ 2) 5 1 = q11EdgeS000G008082P03AtanH5 := by
  have hBridge1 : q11EdgeS000G008082P03AtanDown = N3.frac (4607516727) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (4607516727 : Int) * (4607516727 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (21229210389584792529 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS000G008082P03AtanDown * q11EdgeS000G008082P03AtanDown) = N3.frac (21229210389584792529) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G008082P03AtanDown ^ 2) = (q11EdgeS000G008082P03AtanDown * q11EdgeS000G008082P03AtanDown) := pow_two q11EdgeS000G008082P03AtanDown
  have hBridge8 : (q11EdgeS000G008082P03AtanDown ^ 2) = N3.frac (21229210389584792529) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G008082P03AtanDown ^ 2)) = N3.frac (-21229210389584792529) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (21229210389584792529) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G008082P03AtanH5 = N3.frac (1) (11) := rfl
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G008082P03AtanH6 = N3.frac (0) (1) := rfl
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (-21229210389584792529 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS000G008082P03AtanDown ^ 2)) * q11EdgeS000G008082P03AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS000G008082P03AtanDown ^ 2)) * q11EdgeS000G008082P03AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS000G008082P03AtanDown ^ 2)) * q11EdgeS000G008082P03AtanH6)) = q11EdgeS000G008082P03AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G008082P03AtanDown ^ 2) 5 0 q11EdgeS000G008082P03AtanH6 q11EdgeS000G008082P03AtanH5 q11EdgeS000G008082P03AtanH6_exact hBridge33
private theorem root158SharedFracBridge_c02fb54eeffc6bb9 : q11EdgeS000G008082P03AtanH4 = N3.frac (302214085549702178846293) (((9 * 2 ^ 78 : Nat) : Int)) := by simp only [q11EdgeS000G008082P03AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G008082P03AtanH4_exact : hsum (-q11EdgeS000G008082P03AtanDown ^ 2) 4 2 = q11EdgeS000G008082P03AtanH4 := by
  have hBridge1 : q11EdgeS000G008082P03AtanDown = N3.frac (4607516727) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (4607516727 : Int) * (4607516727 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (21229210389584792529 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS000G008082P03AtanDown * q11EdgeS000G008082P03AtanDown) = N3.frac (21229210389584792529) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G008082P03AtanDown ^ 2) = (q11EdgeS000G008082P03AtanDown * q11EdgeS000G008082P03AtanDown) := pow_two q11EdgeS000G008082P03AtanDown
  have hBridge8 : (q11EdgeS000G008082P03AtanDown ^ 2) = N3.frac (21229210389584792529) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G008082P03AtanDown ^ 2)) = N3.frac (-21229210389584792529) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (21229210389584792529) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G008082P03AtanH4 = N3.frac (302214085549702178846293) (((9 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_c02fb54eeffc6bb9
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G008082P03AtanH5 = N3.frac (1) (11) := rfl
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt23 : (-21229210389584792529 : Int) * (1 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (-1929928217234981139 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS000G008082P03AtanDown ^ 2)) * q11EdgeS000G008082P03AtanH5) = N3.frac (-1929928217234981139) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt27 : (((9 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 8)
  have hInt28 : ((1 : Int) * ((1 * 2 ^ 78 : Nat) : Int) + (-1929928217234981139 : Int) * 9) * (((9 * 2 ^ 78 : Nat) : Int) : Int) = (302214085549702178846293 : Int) * 9 * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS000G008082P03AtanDown ^ 2)) * q11EdgeS000G008082P03AtanH5)) = N3.frac (302214085549702178846293) (((9 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((9 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 8)
  have hInt31 : (((9 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 8)
  have hInt32 : (302214085549702178846293 : Int) * ((9 * 2 ^ 78 : Nat) : Int) = (302214085549702178846293 : Int) * ((9 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS000G008082P03AtanDown ^ 2)) * q11EdgeS000G008082P03AtanH5)) = q11EdgeS000G008082P03AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G008082P03AtanDown ^ 2) 4 1 q11EdgeS000G008082P03AtanH5 q11EdgeS000G008082P03AtanH4 q11EdgeS000G008082P03AtanH5_exact hBridge33
private theorem root158SharedFracBridge_366a26734f67f5e2 : q11EdgeS000G008082P03AtanH3 = N3.frac (91338862292644341917322207173148275819951315605) (((7 * 2 ^ 156 : Nat) : Int)) := by simp only [q11EdgeS000G008082P03AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G008082P03AtanH3_exact : hsum (-q11EdgeS000G008082P03AtanDown ^ 2) 3 3 = q11EdgeS000G008082P03AtanH3 := by
  have hBridge1 : q11EdgeS000G008082P03AtanDown = N3.frac (4607516727) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (4607516727 : Int) * (4607516727 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (21229210389584792529 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS000G008082P03AtanDown * q11EdgeS000G008082P03AtanDown) = N3.frac (21229210389584792529) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G008082P03AtanDown ^ 2) = (q11EdgeS000G008082P03AtanDown * q11EdgeS000G008082P03AtanDown) := pow_two q11EdgeS000G008082P03AtanDown
  have hBridge8 : (q11EdgeS000G008082P03AtanDown ^ 2) = N3.frac (21229210389584792529) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G008082P03AtanDown ^ 2)) = N3.frac (-21229210389584792529) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (21229210389584792529) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G008082P03AtanH3 = N3.frac (91338862292644341917322207173148275819951315605) (((7 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_366a26734f67f5e2
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G008082P03AtanH4 = N3.frac (302214085549702178846293) (((9 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_c02fb54eeffc6bb9
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((9 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 8)
  have hInt22 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt23 : (-21229210389584792529 : Int) * (302214085549702178846293 : Int) * (((1 * 2 ^ 156 : Nat) : Int) : Int) = (-712862933870067201156410231344701220638333 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((9 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS000G008082P03AtanDown ^ 2)) * q11EdgeS000G008082P03AtanH4) = N3.frac (-712862933870067201156410231344701220638333) (((1 * 2 ^ 156 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt27 : (((7 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 7 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6)
  have hInt28 : ((1 : Int) * ((1 * 2 ^ 156 : Nat) : Int) + (-712862933870067201156410231344701220638333 : Int) * 7) * (((7 * 2 ^ 156 : Nat) : Int) : Int) = (91338862292644341917322207173148275819951315605 : Int) * 7 * ((1 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS000G008082P03AtanDown ^ 2)) * q11EdgeS000G008082P03AtanH4)) = N3.frac (91338862292644341917322207173148275819951315605) (((7 * 2 ^ 156 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((7 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 7 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6)
  have hInt31 : (((7 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 7 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6)
  have hInt32 : (91338862292644341917322207173148275819951315605 : Int) * ((7 * 2 ^ 156 : Nat) : Int) = (91338862292644341917322207173148275819951315605 : Int) * ((7 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS000G008082P03AtanDown ^ 2)) * q11EdgeS000G008082P03AtanH4)) = q11EdgeS000G008082P03AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G008082P03AtanDown ^ 2) 3 2 q11EdgeS000G008082P03AtanH4 q11EdgeS000G008082P03AtanH3 q11EdgeS000G008082P03AtanH4_exact hBridge33
private theorem root158SharedFracBridge_00cc7fdba946a2f9 : q11EdgeS000G008082P03AtanH2 = N3.frac (193239202450514006748643217228744772762324476244351700431056405640805063) (((35 * 2 ^ 234 : Nat) : Int)) := by simp only [q11EdgeS000G008082P03AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G008082P03AtanH2_exact : hsum (-q11EdgeS000G008082P03AtanDown ^ 2) 2 4 = q11EdgeS000G008082P03AtanH2 := by
  have hBridge1 : q11EdgeS000G008082P03AtanDown = N3.frac (4607516727) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (4607516727 : Int) * (4607516727 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (21229210389584792529 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS000G008082P03AtanDown * q11EdgeS000G008082P03AtanDown) = N3.frac (21229210389584792529) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G008082P03AtanDown ^ 2) = (q11EdgeS000G008082P03AtanDown * q11EdgeS000G008082P03AtanDown) := pow_two q11EdgeS000G008082P03AtanDown
  have hBridge8 : (q11EdgeS000G008082P03AtanDown ^ 2) = N3.frac (21229210389584792529) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G008082P03AtanDown ^ 2)) = N3.frac (-21229210389584792529) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (21229210389584792529) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G008082P03AtanH2 = N3.frac (193239202450514006748643217228744772762324476244351700431056405640805063) (((35 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_00cc7fdba946a2f9
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G008082P03AtanH3 = N3.frac (91338862292644341917322207173148275819951315605) (((7 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_366a26734f67f5e2
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((7 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 7 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6)
  have hInt22 : (((7 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 7 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6)
  have hInt23 : (-21229210389584792529 : Int) * (91338862292644341917322207173148275819951315605 : Int) * (((7 * 2 ^ 234 : Nat) : Int) : Int) = (-1939051924355859905989383002387981261314995283824622698854525115045 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((7 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS000G008082P03AtanDown ^ 2)) * q11EdgeS000G008082P03AtanH3) = N3.frac (-1939051924355859905989383002387981261314995283824622698854525115045) (((7 * 2 ^ 234 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((7 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 7 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6)
  have hInt27 : (((35 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 35 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 34)
  have hInt28 : ((1 : Int) * ((7 * 2 ^ 234 : Nat) : Int) + (-1939051924355859905989383002387981261314995283824622698854525115045 : Int) * 5) * (((35 * 2 ^ 234 : Nat) : Int) : Int) = (193239202450514006748643217228744772762324476244351700431056405640805063 : Int) * 5 * ((7 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS000G008082P03AtanDown ^ 2)) * q11EdgeS000G008082P03AtanH3)) = N3.frac (193239202450514006748643217228744772762324476244351700431056405640805063) (((35 * 2 ^ 234 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((35 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 35 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 34)
  have hInt31 : (((35 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 35 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 34)
  have hInt32 : (193239202450514006748643217228744772762324476244351700431056405640805063 : Int) * ((35 * 2 ^ 234 : Nat) : Int) = (193239202450514006748643217228744772762324476244351700431056405640805063 : Int) * ((35 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS000G008082P03AtanDown ^ 2)) * q11EdgeS000G008082P03AtanH3)) = q11EdgeS000G008082P03AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G008082P03AtanDown ^ 2) 2 3 q11EdgeS000G008082P03AtanH3 q11EdgeS000G008082P03AtanH2 q11EdgeS000G008082P03AtanH3_exact hBridge33
private theorem root158SharedFracBridge_d71f2d547072f360 : q11EdgeS000G008082P03AtanH1 = N3.frac (292017170620258912734287290015021843224977477084870516536593867819610897219337870991155684500379) (((105 * 2 ^ 312 : Nat) : Int)) := by simp only [q11EdgeS000G008082P03AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G008082P03AtanH1_exact : hsum (-q11EdgeS000G008082P03AtanDown ^ 2) 1 5 = q11EdgeS000G008082P03AtanH1 := by
  have hBridge1 : q11EdgeS000G008082P03AtanDown = N3.frac (4607516727) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (4607516727 : Int) * (4607516727 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (21229210389584792529 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS000G008082P03AtanDown * q11EdgeS000G008082P03AtanDown) = N3.frac (21229210389584792529) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G008082P03AtanDown ^ 2) = (q11EdgeS000G008082P03AtanDown * q11EdgeS000G008082P03AtanDown) := pow_two q11EdgeS000G008082P03AtanDown
  have hBridge8 : (q11EdgeS000G008082P03AtanDown ^ 2) = N3.frac (21229210389584792529) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G008082P03AtanDown ^ 2)) = N3.frac (-21229210389584792529) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (21229210389584792529) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G008082P03AtanH1 = N3.frac (292017170620258912734287290015021843224977477084870516536593867819610897219337870991155684500379) (((105 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_d71f2d547072f360
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G008082P03AtanH2 = N3.frac (193239202450514006748643217228744772762324476244351700431056405640805063) (((35 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_00cc7fdba946a2f9
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((35 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 35 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 34)
  have hInt22 : (((35 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 35 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 34)
  have hInt23 : (-21229210389584792529 : Int) * (193239202450514006748643217228744772762324476244351700431056405640805063 : Int) * (((35 * 2 ^ 312 : Nat) : Int) : Int) = (-4102315684337531052361291782203314453677277026034784867742333277735304911359735765387774327 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((35 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS000G008082P03AtanDown ^ 2)) * q11EdgeS000G008082P03AtanH2) = N3.frac (-4102315684337531052361291782203314453677277026034784867742333277735304911359735765387774327) (((35 * 2 ^ 312 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((35 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 35 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 34)
  have hInt27 : (((105 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 105 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 104)
  have hInt28 : ((1 : Int) * ((35 * 2 ^ 312 : Nat) : Int) + (-4102315684337531052361291782203314453677277026034784867742333277735304911359735765387774327 : Int) * 3) * (((105 * 2 ^ 312 : Nat) : Int) : Int) = (292017170620258912734287290015021843224977477084870516536593867819610897219337870991155684500379 : Int) * 3 * ((35 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS000G008082P03AtanDown ^ 2)) * q11EdgeS000G008082P03AtanH2)) = N3.frac (292017170620258912734287290015021843224977477084870516536593867819610897219337870991155684500379) (((105 * 2 ^ 312 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((105 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 105 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 104)
  have hInt31 : (((105 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 105 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 104)
  have hInt32 : (292017170620258912734287290015021843224977477084870516536593867819610897219337870991155684500379 : Int) * ((105 * 2 ^ 312 : Nat) : Int) = (292017170620258912734287290015021843224977477084870516536593867819610897219337870991155684500379 : Int) * ((105 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS000G008082P03AtanDown ^ 2)) * q11EdgeS000G008082P03AtanH2)) = q11EdgeS000G008082P03AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G008082P03AtanDown ^ 2) 1 4 q11EdgeS000G008082P03AtanH2 q11EdgeS000G008082P03AtanH1 q11EdgeS000G008082P03AtanH2_exact hBridge33
private theorem root158SharedFracBridge_bc5cd0651bfbc5fd : q11EdgeS000G008082P03AtanH0 = N3.frac (88258427448606143850323780817041058179428751278445096896637786906905619185658353602662980597726946286803310320374978343) (((35 * 2 ^ 390 : Nat) : Int)) := by simp only [q11EdgeS000G008082P03AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G008082P03AtanH0_exact : hsum (-q11EdgeS000G008082P03AtanDown ^ 2) 0 6 = q11EdgeS000G008082P03AtanH0 := by
  have hBridge1 : q11EdgeS000G008082P03AtanDown = N3.frac (4607516727) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (4607516727 : Int) * (4607516727 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (21229210389584792529 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS000G008082P03AtanDown * q11EdgeS000G008082P03AtanDown) = N3.frac (21229210389584792529) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G008082P03AtanDown ^ 2) = (q11EdgeS000G008082P03AtanDown * q11EdgeS000G008082P03AtanDown) := pow_two q11EdgeS000G008082P03AtanDown
  have hBridge8 : (q11EdgeS000G008082P03AtanDown ^ 2) = N3.frac (21229210389584792529) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G008082P03AtanDown ^ 2)) = N3.frac (-21229210389584792529) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (21229210389584792529) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G008082P03AtanH0 = N3.frac (88258427448606143850323780817041058179428751278445096896637786906905619185658353602662980597726946286803310320374978343) (((35 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_bc5cd0651bfbc5fd
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G008082P03AtanH1 = N3.frac (292017170620258912734287290015021843224977477084870516536593867819610897219337870991155684500379) (((105 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_d71f2d547072f360
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((105 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 105 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 104)
  have hInt22 : (((35 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 35 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 34)
  have hInt23 : (-21229210389584792529 : Int) * (292017170620258912734287290015021843224977477084870516536593867819610897219337870991155684500379 : Int) * (((35 * 2 ^ 390 : Nat) : Int) : Int) = (-2066431317489585181269007280636743949864687397503639566390318604797582495398166904975813215264748603536377912289497 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((105 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS000G008082P03AtanDown ^ 2)) * q11EdgeS000G008082P03AtanH1) = N3.frac (-2066431317489585181269007280636743949864687397503639566390318604797582495398166904975813215264748603536377912289497) (((35 * 2 ^ 390 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((35 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 35 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 34)
  have hInt27 : (((35 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 35 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 34)
  have hInt28 : ((1 : Int) * ((35 * 2 ^ 390 : Nat) : Int) + (-2066431317489585181269007280636743949864687397503639566390318604797582495398166904975813215264748603536377912289497 : Int) * 1) * (((35 * 2 ^ 390 : Nat) : Int) : Int) = (88258427448606143850323780817041058179428751278445096896637786906905619185658353602662980597726946286803310320374978343 : Int) * 1 * ((35 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS000G008082P03AtanDown ^ 2)) * q11EdgeS000G008082P03AtanH1)) = N3.frac (88258427448606143850323780817041058179428751278445096896637786906905619185658353602662980597726946286803310320374978343) (((35 * 2 ^ 390 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((35 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 35 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 34)
  have hInt31 : (((35 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 35 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 34)
  have hInt32 : (88258427448606143850323780817041058179428751278445096896637786906905619185658353602662980597726946286803310320374978343 : Int) * ((35 * 2 ^ 390 : Nat) : Int) = (88258427448606143850323780817041058179428751278445096896637786906905619185658353602662980597726946286803310320374978343 : Int) * ((35 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS000G008082P03AtanDown ^ 2)) * q11EdgeS000G008082P03AtanH1)) = q11EdgeS000G008082P03AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G008082P03AtanDown ^ 2) 0 5 q11EdgeS000G008082P03AtanH1 q11EdgeS000G008082P03AtanH0 q11EdgeS000G008082P03AtanH1_exact hBridge33
theorem q11EdgeS000G008082P03AtanP0_exact : (q11EdgeS000G008082P03AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS000G008082P03AtanP0 := by
  have hBridge1 : q11EdgeS000G008082P03AtanP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS000G008082P03AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_2f3de3eaf08399e3 : q11EdgeS000G008082P03AtanP1 = N3.frac (21229210389584792529) (((1 * 2 ^ 78 : Nat) : Int)) := by simp only [q11EdgeS000G008082P03AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G008082P03AtanP1_exact : (q11EdgeS000G008082P03AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS000G008082P03AtanP1 := by
  have hBridge1 : q11EdgeS000G008082P03AtanP1 = N3.frac (21229210389584792529) (((1 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_2f3de3eaf08399e3
  have hBridge2 : q11EdgeS000G008082P03AtanP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS000G008082P03AtanDown = N3.frac (4607516727) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (4607516727 : Int) * (4607516727 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (21229210389584792529 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS000G008082P03AtanDown * q11EdgeS000G008082P03AtanDown) = N3.frac (21229210389584792529) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G008082P03AtanDown ^ 2) = (q11EdgeS000G008082P03AtanDown * q11EdgeS000G008082P03AtanDown) := pow_two q11EdgeS000G008082P03AtanDown
  have hBridge10 : (q11EdgeS000G008082P03AtanDown ^ 2) = N3.frac (21229210389584792529) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (21229210389584792529 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (21229210389584792529 : Int) * 1 * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G008082P03AtanP0 * (q11EdgeS000G008082P03AtanDown ^ 2)) = N3.frac (21229210389584792529) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (21229210389584792529 : Int) * ((1 * 2 ^ 78 : Nat) : Int) = (21229210389584792529 : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G008082P03AtanP0 * (q11EdgeS000G008082P03AtanDown ^ 2)) = q11EdgeS000G008082P03AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G008082P03AtanDown ^ 2) 0 q11EdgeS000G008082P03AtanP0 q11EdgeS000G008082P03AtanP1 q11EdgeS000G008082P03AtanP0_exact hBridge19
private theorem root158SharedFracBridge_fd7de44e2ab50390 : q11EdgeS000G008082P03AtanP2 = N3.frac (450679373765254898585454749863974215841) (((1 * 2 ^ 156 : Nat) : Int)) := by simp only [q11EdgeS000G008082P03AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G008082P03AtanP2_exact : (q11EdgeS000G008082P03AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS000G008082P03AtanP2 := by
  have hBridge1 : q11EdgeS000G008082P03AtanP2 = N3.frac (450679373765254898585454749863974215841) (((1 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_fd7de44e2ab50390
  have hBridge2 : q11EdgeS000G008082P03AtanP1 = N3.frac (21229210389584792529) (((1 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_2f3de3eaf08399e3
  have hBridge3 : q11EdgeS000G008082P03AtanDown = N3.frac (4607516727) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (4607516727 : Int) * (4607516727 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (21229210389584792529 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS000G008082P03AtanDown * q11EdgeS000G008082P03AtanDown) = N3.frac (21229210389584792529) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G008082P03AtanDown ^ 2) = (q11EdgeS000G008082P03AtanDown * q11EdgeS000G008082P03AtanDown) := pow_two q11EdgeS000G008082P03AtanDown
  have hBridge10 : (q11EdgeS000G008082P03AtanDown ^ 2) = N3.frac (21229210389584792529) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (21229210389584792529 : Int) * (21229210389584792529 : Int) * (((1 * 2 ^ 156 : Nat) : Int) : Int) = (450679373765254898585454749863974215841 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G008082P03AtanP1 * (q11EdgeS000G008082P03AtanDown ^ 2)) = N3.frac (450679373765254898585454749863974215841) (((1 * 2 ^ 156 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (450679373765254898585454749863974215841 : Int) * ((1 * 2 ^ 156 : Nat) : Int) = (450679373765254898585454749863974215841 : Int) * ((1 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G008082P03AtanP1 * (q11EdgeS000G008082P03AtanDown ^ 2)) = q11EdgeS000G008082P03AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G008082P03AtanDown ^ 2) 1 q11EdgeS000G008082P03AtanP1 q11EdgeS000G008082P03AtanP2 q11EdgeS000G008082P03AtanP1_exact hBridge19
private theorem root158SharedFracBridge_3b1822fcedf188f7 : q11EdgeS000G008082P03AtanP3 = N3.frac (9567567243908917271035797044575104365547901459821450251889) (((1 * 2 ^ 234 : Nat) : Int)) := by simp only [q11EdgeS000G008082P03AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G008082P03AtanP3_exact : (q11EdgeS000G008082P03AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS000G008082P03AtanP3 := by
  have hBridge1 : q11EdgeS000G008082P03AtanP3 = N3.frac (9567567243908917271035797044575104365547901459821450251889) (((1 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_3b1822fcedf188f7
  have hBridge2 : q11EdgeS000G008082P03AtanP2 = N3.frac (450679373765254898585454749863974215841) (((1 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_fd7de44e2ab50390
  have hBridge3 : q11EdgeS000G008082P03AtanDown = N3.frac (4607516727) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (4607516727 : Int) * (4607516727 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (21229210389584792529 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS000G008082P03AtanDown * q11EdgeS000G008082P03AtanDown) = N3.frac (21229210389584792529) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G008082P03AtanDown ^ 2) = (q11EdgeS000G008082P03AtanDown * q11EdgeS000G008082P03AtanDown) := pow_two q11EdgeS000G008082P03AtanDown
  have hBridge10 : (q11EdgeS000G008082P03AtanDown ^ 2) = N3.frac (21229210389584792529) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (450679373765254898585454749863974215841 : Int) * (21229210389584792529 : Int) * (((1 * 2 ^ 234 : Nat) : Int) : Int) = (9567567243908917271035797044575104365547901459821450251889 : Int) * ((1 * 2 ^ 156 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G008082P03AtanP2 * (q11EdgeS000G008082P03AtanDown ^ 2)) = N3.frac (9567567243908917271035797044575104365547901459821450251889) (((1 * 2 ^ 234 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (9567567243908917271035797044575104365547901459821450251889 : Int) * ((1 * 2 ^ 234 : Nat) : Int) = (9567567243908917271035797044575104365547901459821450251889 : Int) * ((1 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G008082P03AtanP2 * (q11EdgeS000G008082P03AtanDown ^ 2)) = q11EdgeS000G008082P03AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G008082P03AtanDown ^ 2) 2 q11EdgeS000G008082P03AtanP2 q11EdgeS000G008082P03AtanP3 q11EdgeS000G008082P03AtanP2_exact hBridge19
private theorem root158SharedFracBridge_9b97119d19992e12 : q11EdgeS000G008082P03AtanP4 = N3.frac (203111897937442325344957726986170103891076564360357495537780403456070855337281) (((1 * 2 ^ 312 : Nat) : Int)) := by simp only [q11EdgeS000G008082P03AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G008082P03AtanP4_exact : (q11EdgeS000G008082P03AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS000G008082P03AtanP4 := by
  have hBridge1 : q11EdgeS000G008082P03AtanP4 = N3.frac (203111897937442325344957726986170103891076564360357495537780403456070855337281) (((1 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_9b97119d19992e12
  have hBridge2 : q11EdgeS000G008082P03AtanP3 = N3.frac (9567567243908917271035797044575104365547901459821450251889) (((1 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_3b1822fcedf188f7
  have hBridge3 : q11EdgeS000G008082P03AtanDown = N3.frac (4607516727) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (4607516727 : Int) * (4607516727 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (21229210389584792529 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS000G008082P03AtanDown * q11EdgeS000G008082P03AtanDown) = N3.frac (21229210389584792529) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G008082P03AtanDown ^ 2) = (q11EdgeS000G008082P03AtanDown * q11EdgeS000G008082P03AtanDown) := pow_two q11EdgeS000G008082P03AtanDown
  have hBridge10 : (q11EdgeS000G008082P03AtanDown ^ 2) = N3.frac (21229210389584792529) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (9567567243908917271035797044575104365547901459821450251889 : Int) * (21229210389584792529 : Int) * (((1 * 2 ^ 312 : Nat) : Int) : Int) = (203111897937442325344957726986170103891076564360357495537780403456070855337281 : Int) * ((1 * 2 ^ 234 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G008082P03AtanP3 * (q11EdgeS000G008082P03AtanDown ^ 2)) = N3.frac (203111897937442325344957726986170103891076564360357495537780403456070855337281) (((1 * 2 ^ 312 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (203111897937442325344957726986170103891076564360357495537780403456070855337281 : Int) * ((1 * 2 ^ 312 : Nat) : Int) = (203111897937442325344957726986170103891076564360357495537780403456070855337281 : Int) * ((1 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G008082P03AtanP3 * (q11EdgeS000G008082P03AtanDown ^ 2)) = q11EdgeS000G008082P03AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G008082P03AtanDown ^ 2) 3 q11EdgeS000G008082P03AtanP3 q11EdgeS000G008082P03AtanP4 q11EdgeS000G008082P03AtanP3_exact hBridge19
private theorem root158SharedFracBridge_438b5499c507a946 : q11EdgeS000G008082P03AtanP5 = N3.frac (4311905213941836605766321367730746655407985887591983888629593610209875724430037920108190703973649) (((1 * 2 ^ 390 : Nat) : Int)) := by simp only [q11EdgeS000G008082P03AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G008082P03AtanP5_exact : (q11EdgeS000G008082P03AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS000G008082P03AtanP5 := by
  have hBridge1 : q11EdgeS000G008082P03AtanP5 = N3.frac (4311905213941836605766321367730746655407985887591983888629593610209875724430037920108190703973649) (((1 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_438b5499c507a946
  have hBridge2 : q11EdgeS000G008082P03AtanP4 = N3.frac (203111897937442325344957726986170103891076564360357495537780403456070855337281) (((1 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_9b97119d19992e12
  have hBridge3 : q11EdgeS000G008082P03AtanDown = N3.frac (4607516727) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (4607516727 : Int) * (4607516727 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (21229210389584792529 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS000G008082P03AtanDown * q11EdgeS000G008082P03AtanDown) = N3.frac (21229210389584792529) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G008082P03AtanDown ^ 2) = (q11EdgeS000G008082P03AtanDown * q11EdgeS000G008082P03AtanDown) := pow_two q11EdgeS000G008082P03AtanDown
  have hBridge10 : (q11EdgeS000G008082P03AtanDown ^ 2) = N3.frac (21229210389584792529) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (203111897937442325344957726986170103891076564360357495537780403456070855337281 : Int) * (21229210389584792529 : Int) * (((1 * 2 ^ 390 : Nat) : Int) : Int) = (4311905213941836605766321367730746655407985887591983888629593610209875724430037920108190703973649 : Int) * ((1 * 2 ^ 312 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G008082P03AtanP4 * (q11EdgeS000G008082P03AtanDown ^ 2)) = N3.frac (4311905213941836605766321367730746655407985887591983888629593610209875724430037920108190703973649) (((1 * 2 ^ 390 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (4311905213941836605766321367730746655407985887591983888629593610209875724430037920108190703973649 : Int) * ((1 * 2 ^ 390 : Nat) : Int) = (4311905213941836605766321367730746655407985887591983888629593610209875724430037920108190703973649 : Int) * ((1 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G008082P03AtanP4 * (q11EdgeS000G008082P03AtanDown ^ 2)) = q11EdgeS000G008082P03AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G008082P03AtanDown ^ 2) 4 q11EdgeS000G008082P03AtanP4 q11EdgeS000G008082P03AtanP5 q11EdgeS000G008082P03AtanP4_exact hBridge19
private theorem root158SharedFracBridge_ad6ee705148c0400 : q11EdgeS000G008082P03AtanP6 = N3.frac (91538342966718875267744219573733119307376219366107458155617213621074464591025935562889903055656581728430501548068321) (((1 * 2 ^ 468 : Nat) : Int)) := by simp only [q11EdgeS000G008082P03AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G008082P03AtanP6_exact : (q11EdgeS000G008082P03AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS000G008082P03AtanP6 := by
  have hBridge1 : q11EdgeS000G008082P03AtanP6 = N3.frac (91538342966718875267744219573733119307376219366107458155617213621074464591025935562889903055656581728430501548068321) (((1 * 2 ^ 468 : Nat) : Int)) := root158SharedFracBridge_ad6ee705148c0400
  have hBridge2 : q11EdgeS000G008082P03AtanP5 = N3.frac (4311905213941836605766321367730746655407985887591983888629593610209875724430037920108190703973649) (((1 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_438b5499c507a946
  have hBridge3 : q11EdgeS000G008082P03AtanDown = N3.frac (4607516727) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (4607516727 : Int) * (4607516727 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (21229210389584792529 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS000G008082P03AtanDown * q11EdgeS000G008082P03AtanDown) = N3.frac (21229210389584792529) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G008082P03AtanDown ^ 2) = (q11EdgeS000G008082P03AtanDown * q11EdgeS000G008082P03AtanDown) := pow_two q11EdgeS000G008082P03AtanDown
  have hBridge10 : (q11EdgeS000G008082P03AtanDown ^ 2) = N3.frac (21229210389584792529) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (4311905213941836605766321367730746655407985887591983888629593610209875724430037920108190703973649 : Int) * (21229210389584792529 : Int) * (((1 * 2 ^ 468 : Nat) : Int) : Int) = (91538342966718875267744219573733119307376219366107458155617213621074464591025935562889903055656581728430501548068321 : Int) * ((1 * 2 ^ 390 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G008082P03AtanP5 * (q11EdgeS000G008082P03AtanDown ^ 2)) = N3.frac (91538342966718875267744219573733119307376219366107458155617213621074464591025935562889903055656581728430501548068321) (((1 * 2 ^ 468 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (91538342966718875267744219573733119307376219366107458155617213621074464591025935562889903055656581728430501548068321 : Int) * ((1 * 2 ^ 468 : Nat) : Int) = (91538342966718875267744219573733119307376219366107458155617213621074464591025935562889903055656581728430501548068321 : Int) * ((1 * 2 ^ 468 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G008082P03AtanP5 * (q11EdgeS000G008082P03AtanDown ^ 2)) = q11EdgeS000G008082P03AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G008082P03AtanDown ^ 2) 5 q11EdgeS000G008082P03AtanP5 q11EdgeS000G008082P03AtanP6 q11EdgeS000G008082P03AtanP5_exact hBridge19
def q11EdgeS000G008082P03AtanSeries : QI := ⟨((1597740043033012898983235794756220611162978245606316307496202067463554288935709345971061916160475868172333834304897588933920426621890673097469994025829147 : Rat) / (455 * 2 ^ 507)), ((1597740043206401032576226115451439223502823477994159848922707898538067433495359519217494282480077474659279728962282886840345553581787916972654562215247077 : Rat) / (455 * 2 ^ 507))⟩
def q11EdgeS000G008082P03AtanShifted : QI := ⟨((1597740043033012898983235794756220611162978245606316307496202067463554288935709345971061916160475868172333834304897588933920426621890673097469994025829147 : Rat) / (455 * 2 ^ 507)), ((1597740043206401032576226115451439223502823477994159848922707898538067433495359519217494282480077474659279728962282886840345553581787916972654562215247077 : Rat) / (455 * 2 ^ 507))⟩
def q11EdgeS000G008082P03AtanPositive : QI := ⟨((5681275097654709164424925805725332229641788073744233289208655558920519526595371424152197727837288623368942885757212389367594706599661331627739805447610733317492840941679 : Rat) / (8678436279296875 * 2 ^ 507)), ((5681275097658016280638651881197488279844876568466676687008185435531890635818874243588004508229604351306049097334488401568308118491175971225691096213288752964273413207953 : Rat) / (8678436279296875 * 2 ^ 507))⟩
def q11EdgeS000G008082P03AtanValue : QI := ⟨((858947004237 : Rat) / 549755813888), ((429473502119 : Rat) / 274877906944)⟩
private theorem root158SharedFracBridge_0db9b3ac15f361a4 : q11EdgeS000G008082P03AtanSeries.lo = N3.frac (1597740043033012898983235794756220611162978245606316307496202067463554288935709345971061916160475868172333834304897588933920426621890673097469994025829147) (((455 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS000G008082P03AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_389f148f0468478e : q11EdgeS000G008082P03AtanSeries.hi = N3.frac (1597740043206401032576226115451439223502823477994159848922707898538067433495359519217494282480077474659279728962282886840345553581787916972654562215247077) (((455 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS000G008082P03AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G008082P03AtanSeries_exact : atser q11EdgeS000G008082P03AtanRatio = q11EdgeS000G008082P03AtanSeries := by
  refine q11Atser082_exact q11EdgeS000G008082P03AtanRatio q11EdgeS000G008082P03AtanDown q11EdgeS000G008082P03AtanUp q11EdgeS000G008082P03AtanH0 q11EdgeS000G008082P03AtanP6 q11EdgeS000G008082P03AtanSeries
    q11EdgeS000G008082P03AtanDown_exact q11EdgeS000G008082P03AtanUp_exact q11EdgeS000G008082P03AtanH0_exact q11EdgeS000G008082P03AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G008082P03AtanDown = N3.frac (4607516727) (549755813888) := rfl
  have hBridge5 : q11EdgeS000G008082P03AtanUp = N3.frac (9215033455) (1099511627776) := rfl
  have hBridge6 : q11EdgeS000G008082P03AtanH0 = N3.frac (88258427448606143850323780817041058179428751278445096896637786906905619185658353602662980597726946286803310320374978343) (((35 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_bc5cd0651bfbc5fd
  have hBridge7 : q11EdgeS000G008082P03AtanP6 = N3.frac (91538342966718875267744219573733119307376219366107458155617213621074464591025935562889903055656581728430501548068321) (((1 * 2 ^ 468 : Nat) : Int)) := root158SharedFracBridge_ad6ee705148c0400
  have hInt8 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt9 : 0 < (549755813888 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 549755813887 rfl
  have hInt10 : (0 : Int) * 549755813888 ≤ (4607516727 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 4607516727 rfl
  have hBridge11 : (0 : Rat) ≤ q11EdgeS000G008082P03AtanDown := by simpa only [hBridge1, hBridge4] using N3.le hInt8 hInt9 hInt10
  have hInt12 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((35 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 35 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 34)
  have hInt14 : (((35 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 35 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 34)
  have hInt15 : (4607516727 : Int) * (88258427448606143850323780817041058179428751278445096896637786906905619185658353602662980597726946286803310320374978343 : Int) * (((35 * 2 ^ 429 : Nat) : Int) : Int) = (406652180768168740625335004480398402207498138820158418502394393233829232208212982731550394847703363195076791660099441627635243361 : Int) * 549755813888 * ((35 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS000G008082P03AtanDown * q11EdgeS000G008082P03AtanH0) = N3.frac (406652180768168740625335004480398402207498138820158418502394393233829232208212982731550394847703363195076791660099441627635243361) (((35 * 2 ^ 429 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hInt17 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt19 : (((1 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (4607516727 : Int) * (91538342966718875267744219573733119307376219366107458155617213621074464591025935562889903055656581728430501548068321 : Int) * (((1 * 2 ^ 507 : Nat) : Int) : Int) = (421764446381020022102758095243536157042622585211361450331458880768232835315721212196839388788346112281386107339724183546305367 : Int) * 549755813888 * ((1 * 2 ^ 468 : Nat) : Int) := rfl
  have hBridge21 : (q11EdgeS000G008082P03AtanDown * q11EdgeS000G008082P03AtanP6) = N3.frac (421764446381020022102758095243536157042622585211361450331458880768232835315721212196839388788346112281386107339724183546305367) (((1 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt23 : (((1 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (((13 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt26 : (13 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (421764446381020022102758095243536157042622585211361450331458880768232835315721212196839388788346112281386107339724183546305367 : Int) * 1 * (((13 * 2 ^ 507 : Nat) : Int) : Int) = (421764446381020022102758095243536157042622585211361450331458880768232835315721212196839388788346112281386107339724183546305367 : Int) * ((1 * 2 ^ 507 : Nat) : Int) * (13 : Int) := rfl
  have hBridge28 : ((q11EdgeS000G008082P03AtanDown * q11EdgeS000G008082P03AtanP6) / (13 : Rat)) = N3.frac (421764446381020022102758095243536157042622585211361450331458880768232835315721212196839388788346112281386107339724183546305367) (((13 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge21 hBridge22).trans (N3.div hInt23 hInt26 hInt24 hInt25 hInt27)
  have hInt29 : (((35 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 35 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 34)
  have hInt30 : (((13 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt31 : (((455 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 455 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 454)
  have hInt32 : ((406652180768168740625335004480398402207498138820158418502394393233829232208212982731550394847703363195076791660099441627635243361 : Int) * ((13 * 2 ^ 507 : Nat) : Int) - (421764446381020022102758095243536157042622585211361450331458880768232835315721212196839388788346112281386107339724183546305367 : Int) * ((35 * 2 ^ 429 : Nat) : Int)) * (((455 * 2 ^ 507 : Nat) : Int) : Int) = (1597740043033012898983235794756220611162978245606316307496202067463554288935709345971061916160475868172333834304897588933920426621890673097469994025829147 : Int) * ((35 * 2 ^ 429 : Nat) : Int) * ((13 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge33 : ((q11EdgeS000G008082P03AtanDown * q11EdgeS000G008082P03AtanH0) - ((q11EdgeS000G008082P03AtanDown * q11EdgeS000G008082P03AtanP6) / (13 : Rat))) = N3.frac (1597740043033012898983235794756220611162978245606316307496202067463554288935709345971061916160475868172333834304897588933920426621890673097469994025829147) (((455 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge28).trans (N3.sub hInt29 hInt30 hInt31 hInt32)
  have hInt34 : (((35 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 35 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 34)
  have hInt35 : (((13 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt36 : (((455 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 455 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 454)
  have hInt37 : ((406652180768168740625335004480398402207498138820158418502394393233829232208212982731550394847703363195076791660099441627635243361 : Int) * ((13 * 2 ^ 507 : Nat) : Int) + (421764446381020022102758095243536157042622585211361450331458880768232835315721212196839388788346112281386107339724183546305367 : Int) * ((35 * 2 ^ 429 : Nat) : Int)) * (((455 * 2 ^ 507 : Nat) : Int) : Int) = (1597740043033012898983235824279731857834379792799382974543733060447135253731010869173183569936774340272818688083654804118148286318918186878162842267204837 : Int) * ((35 * 2 ^ 429 : Nat) : Int) * ((13 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge38 : ((q11EdgeS000G008082P03AtanDown * q11EdgeS000G008082P03AtanH0) + ((q11EdgeS000G008082P03AtanDown * q11EdgeS000G008082P03AtanP6) / (13 : Rat))) = N3.frac (1597740043033012898983235824279731857834379792799382974543733060447135253731010869173183569936774340272818688083654804118148286318918186878162842267204837) (((455 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge28).trans (N3.add hInt34 hInt35 hInt36 hInt37)
  have hInt39 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((9215033455 : Int) * 549755813888 - (4607516727 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 549755813888 := rfl
  have hBridge43 : (q11EdgeS000G008082P03AtanUp - q11EdgeS000G008082P03AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (((455 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 455 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 454)
  have hInt45 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (((455 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 455 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 454)
  have hInt47 : ((1597740043033012898983235824279731857834379792799382974543733060447135253731010869173183569936774340272818688083654804118148286318918186878162842267204837 : Int) * 1099511627776 + (1 : Int) * ((455 * 2 ^ 507 : Nat) : Int)) * (((455 * 2 ^ 507 : Nat) : Int) : Int) = (1597740043206401032576226115451439223502823477994159848922707898538067433495359519217494282480077474659279728962282886840345553581787916972654562215247077 : Int) * ((455 * 2 ^ 507 : Nat) : Int) * 1099511627776 := rfl
  have hBridge48 : (((q11EdgeS000G008082P03AtanDown * q11EdgeS000G008082P03AtanH0) + ((q11EdgeS000G008082P03AtanDown * q11EdgeS000G008082P03AtanP6) / (13 : Rat))) + (q11EdgeS000G008082P03AtanUp - q11EdgeS000G008082P03AtanDown)) = N3.frac (1597740043206401032576226115451439223502823477994159848922707898538067433495359519217494282480077474659279728962282886840345553581787916972654562215247077) (((455 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge38 hBridge43).trans (N3.add hInt44 hInt45 hInt46 hInt47)
  have hInt49 : (2 : Nat) * 6 + 1 = 13 := rfl
  have hBridge50 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt49
  have hBridge51 : q11EdgeS000G008082P03AtanSeries.lo = N3.frac (1597740043033012898983235794756220611162978245606316307496202067463554288935709345971061916160475868172333834304897588933920426621890673097469994025829147) (((455 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_0db9b3ac15f361a4
  have hBridge52 : q11EdgeS000G008082P03AtanSeries.hi = N3.frac (1597740043206401032576226115451439223502823477994159848922707898538067433495359519217494282480077474659279728962282886840345553581787916972654562215247077) (((455 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_389f148f0468478e
  have hInt53 : (((455 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 455 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 454)
  have hInt54 : (((455 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 455 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 454)
  have hInt55 : (1597740043033012898983235794756220611162978245606316307496202067463554288935709345971061916160475868172333834304897588933920426621890673097469994025829147 : Int) * ((455 * 2 ^ 507 : Nat) : Int) = (1597740043033012898983235794756220611162978245606316307496202067463554288935709345971061916160475868172333834304897588933920426621890673097469994025829147 : Int) * ((455 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge56 : ((q11EdgeS000G008082P03AtanDown * q11EdgeS000G008082P03AtanH0) - ((q11EdgeS000G008082P03AtanDown * q11EdgeS000G008082P03AtanP6) / (13 : Rat))) = q11EdgeS000G008082P03AtanSeries.lo := by simpa only [hBridge33, hBridge51] using N3.eq hInt53 hInt54 hInt55
  have hInt57 : (((455 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 455 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 454)
  have hInt58 : (((455 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 455 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 454)
  have hInt59 : (1597740043206401032576226115451439223502823477994159848922707898538067433495359519217494282480077474659279728962282886840345553581787916972654562215247077 : Int) * ((455 * 2 ^ 507 : Nat) : Int) = (1597740043206401032576226115451439223502823477994159848922707898538067433495359519217494282480077474659279728962282886840345553581787916972654562215247077 : Int) * ((455 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge60 : (((q11EdgeS000G008082P03AtanDown * q11EdgeS000G008082P03AtanH0) + ((q11EdgeS000G008082P03AtanDown * q11EdgeS000G008082P03AtanP6) / (13 : Rat))) + (q11EdgeS000G008082P03AtanUp - q11EdgeS000G008082P03AtanDown)) = q11EdgeS000G008082P03AtanSeries.hi := by simpa only [hBridge48, hBridge52] using N3.eq hInt57 hInt58 hInt59
  simp only [q11QIFields082, q11AtserFinish082, abs_of_nonneg hBridge11, nAtan, hBridge50]
  exact ⟨hBridge56, hBridge60⟩
private theorem root158SharedFracBridge_f9f9533fde3513d0 : q11EdgeS000G008082P03AtanShifted.lo = N3.frac (1597740043033012898983235794756220611162978245606316307496202067463554288935709345971061916160475868172333834304897588933920426621890673097469994025829147) (((455 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS000G008082P03AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_68e89585f251271f : q11EdgeS000G008082P03AtanShifted.hi = N3.frac (1597740043206401032576226115451439223502823477994159848922707898538067433495359519217494282480077474659279728962282886840345553581787916972654562215247077) (((455 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS000G008082P03AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G008082P03AtanShifted_exact : atanS q11EdgeS000G008082P03AtanReduced = q11EdgeS000G008082P03AtanShifted := by
  refine q11AtanS082_exact q11EdgeS000G008082P03AtanReduced q11EdgeS000G008082P03AtanRatio q11EdgeS000G008082P03AtanIndex q11EdgeS000G008082P03AtanSeries q11EdgeS000G008082P03AtanShifted
    q11EdgeS000G008082P03AtanIndex_exact q11EdgeS000G008082P03AtanRatio_exact q11EdgeS000G008082P03AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G008082P03AtanSeries.lo = N3.frac (1597740043033012898983235794756220611162978245606316307496202067463554288935709345971061916160475868172333834304897588933920426621890673097469994025829147) (((455 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_0db9b3ac15f361a4
  have hBridge5 : q11EdgeS000G008082P03AtanSeries.hi = N3.frac (1597740043206401032576226115451439223502823477994159848922707898538067433495359519217494282480077474659279728962282886840345553581787916972654562215247077) (((455 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_389f148f0468478e
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (((455 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 455 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 454)
  have hInt8 : (((455 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 455 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 454)
  have hInt9 : ((0 : Int) * ((455 * 2 ^ 507 : Nat) : Int) + (1597740043033012898983235794756220611162978245606316307496202067463554288935709345971061916160475868172333834304897588933920426621890673097469994025829147 : Int) * 1) * (((455 * 2 ^ 507 : Nat) : Int) : Int) = (1597740043033012898983235794756220611162978245606316307496202067463554288935709345971061916160475868172333834304897588933920426621890673097469994025829147 : Int) * 1 * ((455 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge10 : ((0 : Rat) + q11EdgeS000G008082P03AtanSeries.lo) = N3.frac (1597740043033012898983235794756220611162978245606316307496202067463554288935709345971061916160475868172333834304897588933920426621890673097469994025829147) (((455 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge4).trans (N3.add hInt6 hInt7 hInt8 hInt9)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((455 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 455 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 454)
  have hInt13 : (((455 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 455 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 454)
  have hInt14 : ((0 : Int) * ((455 * 2 ^ 507 : Nat) : Int) + (1597740043206401032576226115451439223502823477994159848922707898538067433495359519217494282480077474659279728962282886840345553581787916972654562215247077 : Int) * 1) * (((455 * 2 ^ 507 : Nat) : Int) : Int) = (1597740043206401032576226115451439223502823477994159848922707898538067433495359519217494282480077474659279728962282886840345553581787916972654562215247077 : Int) * 1 * ((455 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge15 : ((0 : Rat) + q11EdgeS000G008082P03AtanSeries.hi) = N3.frac (1597740043206401032576226115451439223502823477994159848922707898538067433495359519217494282480077474659279728962282886840345553581787916972654562215247077) (((455 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge5).trans (N3.add hInt11 hInt12 hInt13 hInt14)
  have hBridge16 : q11EdgeS000G008082P03AtanShifted.lo = N3.frac (1597740043033012898983235794756220611162978245606316307496202067463554288935709345971061916160475868172333834304897588933920426621890673097469994025829147) (((455 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_f9f9533fde3513d0
  have hBridge17 : q11EdgeS000G008082P03AtanShifted.hi = N3.frac (1597740043206401032576226115451439223502823477994159848922707898538067433495359519217494282480077474659279728962282886840345553581787916972654562215247077) (((455 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_68e89585f251271f
  have hInt18 : (((455 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 455 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 454)
  have hInt19 : (((455 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 455 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 454)
  have hInt20 : (1597740043033012898983235794756220611162978245606316307496202067463554288935709345971061916160475868172333834304897588933920426621890673097469994025829147 : Int) * ((455 * 2 ^ 507 : Nat) : Int) = (1597740043033012898983235794756220611162978245606316307496202067463554288935709345971061916160475868172333834304897588933920426621890673097469994025829147 : Int) * ((455 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge21 : ((0 : Rat) + q11EdgeS000G008082P03AtanSeries.lo) = q11EdgeS000G008082P03AtanShifted.lo := by simpa only [hBridge10, hBridge16] using N3.eq hInt18 hInt19 hInt20
  have hInt22 : (((455 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 455 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 454)
  have hInt23 : (((455 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 455 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 454)
  have hInt24 : (1597740043206401032576226115451439223502823477994159848922707898538067433495359519217494282480077474659279728962282886840345553581787916972654562215247077 : Int) * ((455 * 2 ^ 507 : Nat) : Int) = (1597740043206401032576226115451439223502823477994159848922707898538067433495359519217494282480077474659279728962282886840345553581787916972654562215247077 : Int) * ((455 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge25 : ((0 : Rat) + q11EdgeS000G008082P03AtanSeries.hi) = q11EdgeS000G008082P03AtanShifted.hi := by simpa only [hBridge15, hBridge17] using N3.eq hInt22 hInt23 hInt24
  simp only [q11QIFields082, q11EdgeS000G008082P03AtanIndex, atTab, add, pt]
  exact ⟨hBridge21, hBridge25⟩
private theorem root158SharedFracBridge_a00425870aafd8c9 : q11EdgeS000G008082P03AtanPositive.lo = N3.frac (5681275097654709164424925805725332229641788073744233289208655558920519526595371424152197727837288623368942885757212389367594706599661331627739805447610733317492840941679) (((8678436279296875 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS000G008082P03AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_c935f81b476b4bc5 : q11EdgeS000G008082P03AtanPositive.hi = N3.frac (5681275097658016280638651881197488279844876568466676687008185435531890635818874243588004508229604351306049097334488401568308118491175971225691096213288752964273413207953) (((8678436279296875 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS000G008082P03AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G008082P03AtanPositive_exact : atanP q11EdgeS000G008082P03AtanMagnitude = q11EdgeS000G008082P03AtanPositive := by
  refine q11AtanP082_exact q11EdgeS000G008082P03AtanMagnitude q11EdgeS000G008082P03AtanReduced q11EdgeS000G008082P03AtanShifted q11EdgeS000G008082P03AtanPositive
    q11EdgeS000G008082P03AtanReduced_exact q11EdgeS000G008082P03AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G008082P03AtanMagnitude = N3.frac (2226708813601054931751) (18662100237500000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (18662100237500000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 18662100237499999999 rfl
  have hInt7 : (1 : Int) * 18662100237500000000 < (2226708813601054931751 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2208046713363554931750 rfl
  have hBridge8 : (1 : Rat) < q11EdgeS000G008082P03AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS000G008082P03AtanShifted.lo = N3.frac (1597740043033012898983235794756220611162978245606316307496202067463554288935709345971061916160475868172333834304897588933920426621890673097469994025829147) (((455 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_f9f9533fde3513d0
  have hBridge24 : q11EdgeS000G008082P03AtanShifted.hi = N3.frac (1597740043206401032576226115451439223502823477994159848922707898538067433495359519217494282480077474659279728962282886840345553581787916972654562215247077) (((455 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_68e89585f251271f
  have hInt25 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (((455 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 455 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 454)
  have hInt32 : (((8678436279296875 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 8678436279296875 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 8678436279296874)
  have hInt33 : ((157079632679489661923 : Int) * ((455 * 2 ^ 507 : Nat) : Int) - (1597740043206401032576226115451439223502823477994159848922707898538067433495359519217494282480077474659279728962282886840345553581787916972654562215247077 : Int) * 100000000000000000000) * (((8678436279296875 * 2 ^ 507 : Nat) : Int) : Int) = (5681275097654709164424925805725332229641788073744233289208655558920519526595371424152197727837288623368942885757212389367594706599661331627739805447610733317492840941679 : Int) * 100000000000000000000 * ((455 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS000G008082P03AtanShifted.hi) = N3.frac (5681275097654709164424925805725332229641788073744233289208655558920519526595371424152197727837288623368942885757212389367594706599661331627739805447610733317492840941679) (((8678436279296875 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (((455 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 455 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 454)
  have hInt42 : (((8678436279296875 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 8678436279296875 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 8678436279296874)
  have hInt43 : ((314159265358979323847 : Int) * ((455 * 2 ^ 507 : Nat) : Int) - (1597740043033012898983235794756220611162978245606316307496202067463554288935709345971061916160475868172333834304897588933920426621890673097469994025829147 : Int) * 200000000000000000000) * (((8678436279296875 * 2 ^ 507 : Nat) : Int) : Int) = (5681275097658016280638651881197488279844876568466676687008185435531890635818874243588004508229604351306049097334488401568308118491175971225691096213288752964273413207953 : Int) * 200000000000000000000 * ((455 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS000G008082P03AtanShifted.lo) = N3.frac (5681275097658016280638651881197488279844876568466676687008185435531890635818874243588004508229604351306049097334488401568308118491175971225691096213288752964273413207953) (((8678436279296875 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS000G008082P03AtanPositive.lo = N3.frac (5681275097654709164424925805725332229641788073744233289208655558920519526595371424152197727837288623368942885757212389367594706599661331627739805447610733317492840941679) (((8678436279296875 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_a00425870aafd8c9
  have hBridge46 : q11EdgeS000G008082P03AtanPositive.hi = N3.frac (5681275097658016280638651881197488279844876568466676687008185435531890635818874243588004508229604351306049097334488401568308118491175971225691096213288752964273413207953) (((8678436279296875 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_c935f81b476b4bc5
  have hInt47 : (((8678436279296875 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 8678436279296875 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 8678436279296874)
  have hInt48 : (((8678436279296875 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 8678436279296875 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 8678436279296874)
  have hInt49 : (5681275097654709164424925805725332229641788073744233289208655558920519526595371424152197727837288623368942885757212389367594706599661331627739805447610733317492840941679 : Int) * ((8678436279296875 * 2 ^ 507 : Nat) : Int) = (5681275097654709164424925805725332229641788073744233289208655558920519526595371424152197727837288623368942885757212389367594706599661331627739805447610733317492840941679 : Int) * ((8678436279296875 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS000G008082P03AtanShifted.hi) = q11EdgeS000G008082P03AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((8678436279296875 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 8678436279296875 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 8678436279296874)
  have hInt52 : (((8678436279296875 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 8678436279296875 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 8678436279296874)
  have hInt53 : (5681275097658016280638651881197488279844876568466676687008185435531890635818874243588004508229604351306049097334488401568308118491175971225691096213288752964273413207953 : Int) * ((8678436279296875 * 2 ^ 507 : Nat) : Int) = (5681275097658016280638651881197488279844876568466676687008185435531890635818874243588004508229604351306049097334488401568308118491175971225691096213288752964273413207953 : Int) * ((8678436279296875 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS000G008082P03AtanShifted.lo) = q11EdgeS000G008082P03AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS000G008082P03AtanValue_exact : atanI q11EdgeS000G008082P03AtanArgument = q11EdgeS000G008082P03AtanValue := by
  refine q11AtanI082_exact q11EdgeS000G008082P03AtanArgument q11EdgeS000G008082P03AtanMagnitude q11EdgeS000G008082P03AtanPositive q11EdgeS000G008082P03AtanValue
    q11EdgeS000G008082P03AtanMagnitude_exact q11EdgeS000G008082P03AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G008082P03AtanArgument = N3.frac (2226708813601054931751) (18662100237500000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (18662100237500000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 18662100237499999999 rfl
  have hInt7 : (0 : Int) * 18662100237500000000 ≤ (2226708813601054931751 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2226708813601054931751 rfl
  have hBridge8 : (0 : Rat) ≤ q11EdgeS000G008082P03AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS000G008082P03AtanPositive.lo = N3.frac (5681275097654709164424925805725332229641788073744233289208655558920519526595371424152197727837288623368942885757212389367594706599661331627739805447610733317492840941679) (((8678436279296875 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_a00425870aafd8c9
  have hBridge10 : q11EdgeS000G008082P03AtanPositive.hi = N3.frac (5681275097658016280638651881197488279844876568466676687008185435531890635818874243588004508229604351306049097334488401568308118491175971225691096213288752964273413207953) (((8678436279296875 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_c935f81b476b4bc5
  have hInt11 : 0 < ((8678436279296875 * 2 ^ 507) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 8678436279296875 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 8678436279296874)
  have hInt12 : (1717894008474 : Int) * ((8678436279296875 * 2 ^ 507 : Nat) : Int) ≤ (5681275097654709164424925805725332229641788073744233289208655558920519526595371424152197727837288623368942885757212389367594706599661331627739805447610733317492840941679 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 664975665744198113190175688476671570877072611918721809160769658459869848253421795981889411268966053618892081636823937685335928986067892054300661250390159012133972475904 rfl
  have hInt13 : (5681275097654709164424925805725332229641788073744233289208655558920519526595371424152197727837288623368942885757212389367594706599661331627739805447610733317492840941679 : Int) * 1099511627776 < ((1717894008474 : Int)+1) * ((8678436279296875 * 2 ^ 507 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 2971237045663869637923108764786408542058894504657436587359976368111763153123841198334243137579389394388074327733390496663281873085167102670466135754409840987866027524095 rfl
  have hBridge14 : (rdn q11EdgeS000G008082P03AtanPositive.lo) = N3.frac (1717894008474) 1099511627776 := root129_rdn_cert (1717894008474 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((8678436279296875 * 2 ^ 507) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 8678436279296875 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 8678436279296874)
  have hInt16 : ((1717894008476 : Int)-1) * ((8678436279296875 * 2 ^ 507 : Nat) : Int) < (5681275097658016280638651881197488279844876568466676687008185435531890635818874243588004508229604351306049097334488401568308118491175971225691096213288752964273413207953 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 664975685734489518643417758298197672792431129927954573153102885440509241265481850638582768674619847943330259111049040650734633392242801860450638381405729395861018902527 rfl
  have hInt17 : (5681275097658016280638651881197488279844876568466676687008185435531890635818874243588004508229604351306049097334488401568308118491175971225691096213288752964273413207953 : Int) * 1099511627776 ≤ (1717894008476 : Int) * ((8678436279296875 * 2 ^ 507 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 2971237025673578232469866694964882440143535986648203823367643141131123760111781143677549780173735600063636150259165393697883168678992192864316158623394270604138981097472 rfl
  have hBridge18 : (rup q11EdgeS000G008082P03AtanPositive.hi) = N3.frac (1717894008476) 1099511627776 := root129_rup_cert (1717894008476 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS000G008082P03AtanValue.lo = N3.frac (858947004237) (549755813888) := rfl
  have hBridge20 : q11EdgeS000G008082P03AtanValue.hi = N3.frac (429473502119) (274877906944) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1717894008474 : Int) * 549755813888 = (858947004237 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn q11EdgeS000G008082P03AtanPositive.lo) = q11EdgeS000G008082P03AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1717894008476 : Int) * 274877906944 = (429473502119 : Int) * 1099511627776 := rfl
  have hBridge28 : (rup q11EdgeS000G008082P03AtanPositive.hi) = q11EdgeS000G008082P03AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS000G008082P03 : EV := ⟨⟨((-802088465321 : Rat) / 1099511627776), ((-802088465315 : Rat) / 1099511627776)⟩, ⟨((1269658176025 : Rat) / 2199023255552), ((634829088015 : Rat) / 1099511627776)⟩, ⟨((858947004237 : Rat) / 549755813888), ((429473502119 : Rat) / 274877906944)⟩⟩
theorem q11EdgeS000G008082P03AtU_exact : edge q11EdgeS000G008082P03U q11EdgeS000G008082Y = q11EdgeS000G008082P03 := by
  refine q11Edge082_exact q11EdgeS000G008082P03U q11EdgeS000G008082Y q11EdgeS000G008082P03LogArgument q11EdgeS000G008082P03AtanArgument q11EdgeS000G008082P03LogValue q11EdgeS000G008082P03AtanValue q11EdgeS000G008082P03
    q11EdgeS000G008082P03LogArgument_exact q11EdgeS000G008082P03AtanArgument_exact q11EdgeS000G008082P03LogValue_exact q11EdgeS000G008082P03AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G008082P03U = N3.frac (2226708813601054931751) (1250053130029598901250) := rfl
  have hBridge5 : q11EdgeS000G008082Y = N3.frac (14929680190000000) (1000042504023679121) := rfl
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
  have hInt17 : 0 < (1250053130029598901250 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1250053130029598901249 rfl
  have hInt18 : (0 : Int) * 1250053130029598901250 ≤ (2226708813601054931751 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2226708813601054931751 rfl
  have hBridge19 : (0 : Rat) ≤ q11EdgeS000G008082P03U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt21 : 0 < (1000042504023679121 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1000042504023679120 rfl
  have hInt22 : (0 : Int) * 1000042504023679121 ≤ (14929680190000000 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 14929680190000000 rfl
  have hBridge23 : (0 : Rat) ≤ q11EdgeS000G008082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS000G008082P03LogValue.lo = N3.frac (1269658176025) (1099511627776) := rfl
  have hBridge25 : q11EdgeS000G008082P03LogValue.hi = N3.frac (634829088015) (549755813888) := rfl
  have hInt26 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) * (1269658176025 : Int) * (2199023255552 : Int) = (1269658176025 : Int) * 2 * 1099511627776 := rfl
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS000G008082P03LogValue.lo) = N3.frac (1269658176025) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1 : Int) * (634829088015 : Int) * (1099511627776 : Int) = (634829088015 : Int) * 2 * 549755813888 := rfl
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS000G008082P03LogValue.hi) = N3.frac (634829088015) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS000G008082P03AtanValue.lo = N3.frac (858947004237) (549755813888) := rfl
  have hBridge37 : q11EdgeS000G008082P03AtanValue.hi = N3.frac (429473502119) (274877906944) := rfl
  have hInt38 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : ((1269658176025 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (-929365079527 : Int) * 2199023255552 * 1 := rfl
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G008082P03LogValue.lo) - (1 : Rat)) = N3.frac (-929365079527) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (1250053130029598901250 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt44 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (2748895903610656149947537162240000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (2226708813601054931751 : Int) * (-929365079527 : Int) * (2748895903610656149947537162240000 : Int) = (-2069425413635816235897863672361777 : Int) * 1250053130029598901250 * 2199023255552 := rfl
  have hBridge47 : (q11EdgeS000G008082P03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G008082P03LogValue.lo) - (1 : Rat))) = N3.frac (-2069425413635816235897863672361777) (2748895903610656149947537162240000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (1000042504023679121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt50 : (4295149849391650234293026816 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (14929680190000000 : Int) * (858947004237 : Int) * (4295149849391650234293026816 : Int) = (100185969323570195039296875 : Int) * 1000042504023679121 * 549755813888 := rfl
  have hBridge52 : (q11EdgeS000G008082Y * q11EdgeS000G008082P03AtanValue.lo) = N3.frac (100185969323570195039296875) (4295149849391650234293026816) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (2748895903610656149947537162240000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (4295149849391650234293026816 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt55 : (2748895903610656149947537162240000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt56 : ((-2069425413635816235897863672361777 : Int) * 4295149849391650234293026816 + (100185969323570195039296875 : Int) * 2748895903610656149947537162240000) * (2748895903610656149947537162240000 : Int) = (-2005306393268731311072713672361777 : Int) * 2748895903610656149947537162240000 * 4295149849391650234293026816 := rfl
  have hBridge57 : ((q11EdgeS000G008082P03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G008082P03LogValue.lo) - (1 : Rat))) + (q11EdgeS000G008082Y * q11EdgeS000G008082P03AtanValue.lo)) = N3.frac (-2005306393268731311072713672361777) (2748895903610656149947537162240000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt59 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt60 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt61 : ((634829088015 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (-464682539761 : Int) * 1099511627776 * 1 := rfl
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G008082P03LogValue.hi) - (1 : Rat)) = N3.frac (-464682539761) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (1250053130029598901250 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt64 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt65 : (1374447951805328074973768581120000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt66 : (2226708813601054931751 : Int) * (-464682539761 : Int) * (1374447951805328074973768581120000 : Int) = (-1034712706812341345914929198851511 : Int) * 1250053130029598901250 * 1099511627776 := rfl
  have hBridge67 : (q11EdgeS000G008082P03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G008082P03LogValue.hi) - (1 : Rat))) = N3.frac (-1034712706812341345914929198851511) (1374447951805328074973768581120000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (1000042504023679121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : (2147574924695825117146513408 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt71 : (14929680190000000 : Int) * (429473502119 : Int) * (2147574924695825117146513408 : Int) = (50092984661843416582890625 : Int) * 1000042504023679121 * 274877906944 := rfl
  have hBridge72 : (q11EdgeS000G008082Y * q11EdgeS000G008082P03AtanValue.hi) = N3.frac (50092984661843416582890625) (2147574924695825117146513408) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (1374447951805328074973768581120000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (2147574924695825117146513408 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (1374447951805328074973768581120000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : ((-1034712706812341345914929198851511 : Int) * 2147574924695825117146513408 + (50092984661843416582890625 : Int) * 1374447951805328074973768581120000) * (1374447951805328074973768581120000 : Int) = (-1002653196628761559301879198851511 : Int) * 1374447951805328074973768581120000 * 2147574924695825117146513408 := rfl
  have hBridge77 : ((q11EdgeS000G008082P03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G008082P03LogValue.hi) - (1 : Rat))) + (q11EdgeS000G008082Y * q11EdgeS000G008082P03AtanValue.hi)) = N3.frac (-1002653196628761559301879198851511) (1374447951805328074973768581120000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (2748895903610656149947537162240000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt79 : (-802088465321 : Int) * 2748895903610656149947537162240000 ≤ (-2005306393268731311072713672361777 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1732360773312514528628819045122048 rfl
  have hInt80 : (-2005306393268731311072713672361777 : Int) * 1099511627776 < ((-802088465321 : Int)+1) * 2748895903610656149947537162240000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1016535130298141621318718117117951 rfl
  have hBridge81 : (rdn ((q11EdgeS000G008082P03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G008082P03LogValue.lo) - (1 : Rat))) + (q11EdgeS000G008082Y * q11EdgeS000G008082P03AtanValue.lo))) = N3.frac (-802088465321) 1099511627776 := root129_rdn_cert (-802088465321 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (1374447951805328074973768581120000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt83 : ((-802088465315 : Int)-1) * 1374447951805328074973768581120000 < (-1002653196628761559301879198851511 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 155709600613476082540003106750463 rfl
  have hInt84 : (-1002653196628761559301879198851511 : Int) * 1099511627776 ≤ (-802088465315 : Int) * 1374447951805328074973768581120000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1218738351191851992433765474369536 rfl
  have hBridge85 : (rup ((q11EdgeS000G008082P03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G008082P03LogValue.hi) - (1 : Rat))) + (q11EdgeS000G008082Y * q11EdgeS000G008082P03AtanValue.hi))) = N3.frac (-802088465315) 1099511627776 := root129_rup_cert (-802088465315 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS000G008082P03.g.lo = N3.frac (-802088465321) (1099511627776) := rfl
  have hInt87 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (-802088465321 : Int) * 1099511627776 = (-802088465321 : Int) * 1099511627776 := rfl
  have hBridge90 : (rdn ((q11EdgeS000G008082P03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G008082P03LogValue.lo) - (1 : Rat))) + (q11EdgeS000G008082Y * q11EdgeS000G008082P03AtanValue.lo))) = q11EdgeS000G008082P03.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS000G008082P03.g.hi = N3.frac (-802088465315) (1099511627776) := rfl
  have hInt92 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (-802088465315 : Int) * 1099511627776 = (-802088465315 : Int) * 1099511627776 := rfl
  have hBridge95 : (rup ((q11EdgeS000G008082P03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G008082P03LogValue.hi) - (1 : Rat))) + (q11EdgeS000G008082Y * q11EdgeS000G008082P03AtanValue.hi))) = q11EdgeS000G008082P03.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS000G008082P03.l.lo = N3.frac (1269658176025) (2199023255552) := rfl
  have hInt97 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (1269658176025 : Int) * 2199023255552 = (1269658176025 : Int) * 2199023255552 := rfl
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS000G008082P03LogValue.lo) = q11EdgeS000G008082P03.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS000G008082P03.l.hi = N3.frac (634829088015) (1099511627776) := rfl
  have hInt102 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (634829088015 : Int) * 1099511627776 = (634829088015 : Int) * 1099511627776 := rfl
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS000G008082P03LogValue.hi) = q11EdgeS000G008082P03.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS000G008082P03.a.lo = N3.frac (858947004237) (549755813888) := rfl
  have hInt107 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (858947004237 : Int) * 549755813888 = (858947004237 : Int) * 549755813888 := rfl
  have hBridge110 : q11EdgeS000G008082P03AtanValue.lo = q11EdgeS000G008082P03.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS000G008082P03.a.hi = N3.frac (429473502119) (274877906944) := rfl
  have hInt112 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt113 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt114 : (429473502119 : Int) * 274877906944 = (429473502119 : Int) * 274877906944 := rfl
  have hBridge115 : q11EdgeS000G008082P03AtanValue.hi = q11EdgeS000G008082P03.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS000G008082P03_exact : edge (q11EdgeS000G008082X - pinnedEdge 3) q11EdgeS000G008082Y = q11EdgeS000G008082P03 := by
  rw [q11EdgeS000G008082P03U_exact]
  exact q11EdgeS000G008082P03AtU_exact

end Li2Lean.P0.Q11Data
end
