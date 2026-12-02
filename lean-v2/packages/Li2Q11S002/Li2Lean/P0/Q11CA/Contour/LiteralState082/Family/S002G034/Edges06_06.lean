/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
import N3IntBridge
public import Li2Lean.P0.Q11CA.Contour.LiteralState082.S002G034.Coordinates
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
def q11EdgeS002G034082P06U : Rat := ((436713550293908200161 : Rat) / 314922578426440445000)
def q11EdgeS002G034082P06LogArgument : Rat := ((194688801112214992526880043221878440425921 : Rat) / 99176230402757532787585873131798025000000)
def q11EdgeS002G034082P06AtanArgument : Rat := ((145571183431302733387 : Rat) / 21002846637500000000)
theorem q11EdgeS002G034082P06U_exact : q11EdgeS002G034082X - pinnedEdge 6 = q11EdgeS002G034082P06U := by
  have hBridge1 : q11EdgeS002G034082X = N3.frac (751636128720348645161) (314922578426440445000) := rfl
  have hBridge2 : pinnedEdge 6 = N3.frac (32) (32) := by simp only [pinnedEdge, pinnedEdge32Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (314922578426440445000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (32 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (314922578426440445000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((751636128720348645161 : Int) * 32 - (32 : Int) * 314922578426440445000) * (314922578426440445000 : Int) = (436713550293908200161 : Int) * 314922578426440445000 * 32 := rfl
  have hBridge7 : (q11EdgeS002G034082X - pinnedEdge 6) = N3.frac (436713550293908200161) (314922578426440445000) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS002G034082P06U = N3.frac (436713550293908200161) (314922578426440445000) := rfl
  have hInt9 : (314922578426440445000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (314922578426440445000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (436713550293908200161 : Int) * 314922578426440445000 = (436713550293908200161 : Int) * 314922578426440445000 := rfl
  have hBridge12 : (q11EdgeS002G034082X - pinnedEdge 6) = q11EdgeS002G034082P06U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS002G034082P06LogArgument_exact : q11EdgeS002G034082P06U ^ 2 + q11EdgeS002G034082Y ^ 2 = q11EdgeS002G034082P06LogArgument := by
  have hBridge1 : q11EdgeS002G034082P06U = N3.frac (436713550293908200161) (314922578426440445000) := rfl
  have hInt2 : (314922578426440445000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (314922578426440445000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (99176230402757532787585873131798025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (436713550293908200161 : Int) * (436713550293908200161 : Int) * (99176230402757532787585873131798025000000 : Int) = (190718725010309887019223793221878440425921 : Int) * 314922578426440445000 * 314922578426440445000 := rfl
  have hBridge6 : (q11EdgeS002G034082P06U * q11EdgeS002G034082P06U) = N3.frac (190718725010309887019223793221878440425921) (99176230402757532787585873131798025000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G034082P06U ^ 2) = (q11EdgeS002G034082P06U * q11EdgeS002G034082P06U) := pow_two q11EdgeS002G034082P06U
  have hBridge8 : (q11EdgeS002G034082P06U ^ 2) = N3.frac (190718725010309887019223793221878440425921) (99176230402757532787585873131798025000000) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G034082Y = N3.frac (12601707982500000) (62984515685288089) := rfl
  have hInt10 : (62984515685288089 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (62984515685288089 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3967049216110301311503434925271921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (12601707982500000 : Int) * (12601707982500000 : Int) * (3967049216110301311503434925271921 : Int) = (158803044076204220306250000000000 : Int) * 62984515685288089 * 62984515685288089 := rfl
  have hBridge14 : (q11EdgeS002G034082Y * q11EdgeS002G034082Y) = N3.frac (158803044076204220306250000000000) (3967049216110301311503434925271921) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge9).trans (N3.mul hInt10 hInt11 hInt12 hInt13)
  have hBridge15 : (q11EdgeS002G034082Y ^ 2) = (q11EdgeS002G034082Y * q11EdgeS002G034082Y) := pow_two q11EdgeS002G034082Y
  have hBridge16 : (q11EdgeS002G034082Y ^ 2) = N3.frac (158803044076204220306250000000000) (3967049216110301311503434925271921) := hBridge15.trans hBridge14
  have hInt17 : (99176230402757532787585873131798025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (3967049216110301311503434925271921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (99176230402757532787585873131798025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : ((190718725010309887019223793221878440425921 : Int) * 3967049216110301311503434925271921 + (158803044076204220306250000000000 : Int) * 99176230402757532787585873131798025000000) * (99176230402757532787585873131798025000000 : Int) = (194688801112214992526880043221878440425921 : Int) * 99176230402757532787585873131798025000000 * 3967049216110301311503434925271921 := rfl
  have hBridge21 : ((q11EdgeS002G034082P06U ^ 2) + (q11EdgeS002G034082Y ^ 2)) = N3.frac (194688801112214992526880043221878440425921) (99176230402757532787585873131798025000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS002G034082P06LogArgument = N3.frac (194688801112214992526880043221878440425921) (99176230402757532787585873131798025000000) := rfl
  have hInt23 : (99176230402757532787585873131798025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (99176230402757532787585873131798025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (194688801112214992526880043221878440425921 : Int) * 99176230402757532787585873131798025000000 = (194688801112214992526880043221878440425921 : Int) * 99176230402757532787585873131798025000000 := rfl
  have hBridge26 : ((q11EdgeS002G034082P06U ^ 2) + (q11EdgeS002G034082Y ^ 2)) = q11EdgeS002G034082P06LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS002G034082P06AtanArgument_exact : q11EdgeS002G034082P06U / q11EdgeS002G034082Y = q11EdgeS002G034082P06AtanArgument := by
  have hBridge1 : q11EdgeS002G034082P06U = N3.frac (436713550293908200161) (314922578426440445000) := rfl
  have hBridge2 : q11EdgeS002G034082Y = N3.frac (12601707982500000) (62984515685288089) := rfl
  have hInt3 : (314922578426440445000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (62984515685288089 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (21002846637500000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (12601707982500000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (436713550293908200161 : Int) * 62984515685288089 * (21002846637500000000 : Int) = (145571183431302733387 : Int) * 314922578426440445000 * (12601707982500000 : Int) := rfl
  have hBridge8 : (q11EdgeS002G034082P06U / q11EdgeS002G034082Y) = N3.frac (145571183431302733387) (21002846637500000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS002G034082P06AtanArgument = N3.frac (145571183431302733387) (21002846637500000000) := rfl
  have hInt10 : (21002846637500000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (21002846637500000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (145571183431302733387 : Int) * 21002846637500000000 = (145571183431302733387 : Int) * 21002846637500000000 := rfl
  have hBridge13 : (q11EdgeS002G034082P06U / q11EdgeS002G034082Y) = q11EdgeS002G034082P06AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS002G034082P06LogK : Int := 1
def q11EdgeS002G034082P06LogDown : Rat := ((1079203150549 : Rat) / 1099511627776)
def q11EdgeS002G034082P06LogUp : Rat := ((539601575275 : Rat) / 549755813888)
def q11EdgeS002G034082P06LogY : Rat := ((-20308477227 : Rat) / 2178714778325)
theorem q11EdgeS002G034082P06LogK_exact : logRed q11EdgeS002G034082P06LogArgument = q11EdgeS002G034082P06LogK := by
  have hBridge1 : q11EdgeS002G034082P06LogArgument = N3.frac (194688801112214992526880043221878440425921) (99176230402757532787585873131798025000000) := rfl
  have hInt2 : (99176230402757532787585873131798025000000 : Nat) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.natNe0 _ rfl
  have hInt3 : (21253261010557837338148865285420162492481 : Int) * 194688801112214992526880043221878440425921 + (-41721407327813097334037639826794925406664 : Int) * 99176230402757532787585873131798025000000 = 1 := rfl
  have hBridge4 : q11EdgeS002G034082P06LogArgument.num = (194688801112214992526880043221878440425921 : Int) ∧ q11EdgeS002G034082P06LogArgument.den = (99176230402757532787585873131798025000000 : Nat) := N3.canonical hInt2 (21253261010557837338148865285420162492481) (-41721407327813097334037639826794925406664) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 137 ≤ 194688801112214992526880043221878440425921 := Nat.le_of_ble_eq_true rfl
  have hInt6 : (194688801112214992526880043221878440425921 : Nat) < 2 ^ (137 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge7 : Nat.log2 194688801112214992526880043221878440425921 = 137 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 136 ≤ 99176230402757532787585873131798025000000 := Nat.le_of_ble_eq_true rfl
  have hInt9 : (99176230402757532787585873131798025000000 : Nat) < 2 ^ (136 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge10 : Nat.log2 99176230402757532787585873131798025000000 = 136 := N3.log2 hInt8 hInt9
  have hBridge11 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt12 : 0 ≤ (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1 rfl
  have hInt13 : ((2 : Int) ^ 1) = 2 := rfl
  have hBridge14 : pow2z (1 : Int) = (2 : Rat) := by rw [root129_pow2z_nonneg _ hInt12]; exact_mod_cast hInt13
  have hBridge15 : pow2z (1 : Int) = (2 : Rat) := hBridge14
  have hBridge16 : pow2z (1 : Int) = N3.frac (2) (1) := hBridge15.trans hBridge11
  have hInt17 : (99176230402757532787585873131798025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (198352460805515065575171746263596050000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (194688801112214992526880043221878440425921 : Int) * 1 * (198352460805515065575171746263596050000000 : Int) = (194688801112214992526880043221878440425921 : Int) * 99176230402757532787585873131798025000000 * (2 : Int) := rfl
  have hBridge22 : (q11EdgeS002G034082P06LogArgument / pow2z (1 : Int)) = N3.frac (194688801112214992526880043221878440425921) (198352460805515065575171746263596050000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt39 : 0 < (198352460805515065575171746263596050000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 198352460805515065575171746263596049999999 rfl
  have hInt40 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt41 : (194688801112214992526880043221878440425921 : Int) * 3 ≤ (4 : Int) * 198352460805515065575171746263596050000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 209343439885415284720046855388748878722237 rfl
  have hBridge42 : (q11EdgeS002G034082P06LogArgument / pow2z (1 : Int)) ≤ ((4 : Rat) / (3 : Rat)) := by simpa only [hBridge22, hBridge30] using N3.le hInt39 hInt40 hInt41
  have hInt43 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt44 : 0 < (198352460805515065575171746263596050000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 198352460805515065575171746263596049999999 rfl
  have hInt45 : (2 : Int) * 198352460805515065575171746263596050000000 ≤ (194688801112214992526880043221878440425921 : Int) * 3 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 187361481725614846430296637138443221277763 rfl
  have hBridge46 : ((2 : Rat) / (3 : Rat)) ≤ (q11EdgeS002G034082P06LogArgument / pow2z (1 : Int)) := by simpa only [hBridge38, hBridge22] using N3.le hInt43 hInt44 hInt45
  have hInt47 : (137 : Int) - 136 = 1 := rfl
  have he : (Nat.log2 q11EdgeS002G034082P06LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS002G034082P06LogArgument.den : Int) = 1 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 194688801112214992526880043221878440425921 : Int) - (Nat.log2 99176230402757532787585873131798025000000 : Int)) = 1
    rw [hBridge7, hBridge10]
    exact hInt47
  exact root129_logRed_middle q11EdgeS002G034082P06LogArgument (1) he hBridge42 hBridge46
theorem q11EdgeS002G034082P06LogDown_exact : rdn (q11EdgeS002G034082P06LogArgument / pow2z q11EdgeS002G034082P06LogK) = q11EdgeS002G034082P06LogDown := by
  have hBridge1 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt2 : 0 ≤ (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1 rfl
  have hInt3 : ((2 : Int) ^ 1) = 2 := rfl
  have hBridge4 : pow2z (1 : Int) = (2 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (1 : Int) = (2 : Rat) := hBridge4
  have hBridge6 : pow2z (1 : Int) = N3.frac (2) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS002G034082P06LogK = pow2z (1 : Int) := by simp only [q11EdgeS002G034082P06LogK]
  have hBridge8 : pow2z q11EdgeS002G034082P06LogK = N3.frac (2) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G034082P06LogArgument = N3.frac (194688801112214992526880043221878440425921) (99176230402757532787585873131798025000000) := rfl
  have hInt10 : (99176230402757532787585873131798025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (198352460805515065575171746263596050000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (194688801112214992526880043221878440425921 : Int) * 1 * (198352460805515065575171746263596050000000 : Int) = (194688801112214992526880043221878440425921 : Int) * 99176230402757532787585873131798025000000 * (2 : Int) := rfl
  have hBridge15 : (q11EdgeS002G034082P06LogArgument / pow2z q11EdgeS002G034082P06LogK) = N3.frac (194688801112214992526880043221878440425921) (198352460805515065575171746263596050000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (198352460805515065575171746263596050000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : (1079203150549 : Int) * 198352460805515065575171746263596050000000 ≤ (194688801112214992526880043221878440425921 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 190528546691870398133923382832910003981696 rfl
  have hInt18 : (194688801112214992526880043221878440425921 : Int) * 1099511627776 < ((1079203150549 : Int)+1) * 198352460805515065575171746263596050000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7823914113644667441248363430686046018303 rfl
  have hBridge19 : (rdn (q11EdgeS002G034082P06LogArgument / pow2z q11EdgeS002G034082P06LogK)) = N3.frac (1079203150549) 1099511627776 := root129_rdn_cert (1079203150549 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS002G034082P06LogDown = N3.frac (1079203150549) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1079203150549 : Int) * 1099511627776 = (1079203150549 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn (q11EdgeS002G034082P06LogArgument / pow2z q11EdgeS002G034082P06LogK)) = q11EdgeS002G034082P06LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS002G034082P06LogUp_exact : rup (q11EdgeS002G034082P06LogArgument / pow2z q11EdgeS002G034082P06LogK) = q11EdgeS002G034082P06LogUp := by
  have hBridge1 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt2 : 0 ≤ (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1 rfl
  have hInt3 : ((2 : Int) ^ 1) = 2 := rfl
  have hBridge4 : pow2z (1 : Int) = (2 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (1 : Int) = (2 : Rat) := hBridge4
  have hBridge6 : pow2z (1 : Int) = N3.frac (2) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS002G034082P06LogK = pow2z (1 : Int) := by simp only [q11EdgeS002G034082P06LogK]
  have hBridge8 : pow2z q11EdgeS002G034082P06LogK = N3.frac (2) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G034082P06LogArgument = N3.frac (194688801112214992526880043221878440425921) (99176230402757532787585873131798025000000) := rfl
  have hInt10 : (99176230402757532787585873131798025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (198352460805515065575171746263596050000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (194688801112214992526880043221878440425921 : Int) * 1 * (198352460805515065575171746263596050000000 : Int) = (194688801112214992526880043221878440425921 : Int) * 99176230402757532787585873131798025000000 * (2 : Int) := rfl
  have hBridge15 : (q11EdgeS002G034082P06LogArgument / pow2z q11EdgeS002G034082P06LogK) = N3.frac (194688801112214992526880043221878440425921) (198352460805515065575171746263596050000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (198352460805515065575171746263596050000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : ((1079203150550 : Int)-1) * 198352460805515065575171746263596050000000 < (194688801112214992526880043221878440425921 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 190528546691870398133923382832910003981695 rfl
  have hInt18 : (194688801112214992526880043221878440425921 : Int) * 1099511627776 ≤ (1079203150550 : Int) * 198352460805515065575171746263596050000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 7823914113644667441248363430686046018304 rfl
  have hBridge19 : (rup (q11EdgeS002G034082P06LogArgument / pow2z q11EdgeS002G034082P06LogK)) = N3.frac (1079203150550) 1099511627776 := root129_rup_cert (1079203150550 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS002G034082P06LogUp = N3.frac (539601575275) (549755813888) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1079203150550 : Int) * 549755813888 = (539601575275 : Int) * 1099511627776 := rfl
  have hBridge24 : (rup (q11EdgeS002G034082P06LogArgument / pow2z q11EdgeS002G034082P06LogK)) = q11EdgeS002G034082P06LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS002G034082P06LogY_exact : logCoordinate q11EdgeS002G034082P06LogDown = q11EdgeS002G034082P06LogY := by
  have hBridge1 : q11EdgeS002G034082P06LogDown = N3.frac (1079203150549) (1099511627776) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((1079203150549 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (-20308477227 : Int) * 1099511627776 * 1 := rfl
  have hBridge7 : (q11EdgeS002G034082P06LogDown - (1 : Rat)) = N3.frac (-20308477227) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : ((1079203150549 : Int) * 1 + (1 : Int) * 1099511627776) * (1099511627776 : Int) = (2178714778325 : Int) * 1099511627776 * 1 := rfl
  have hBridge13 : (q11EdgeS002G034082P06LogDown + (1 : Rat)) = N3.frac (2178714778325) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (2178714778325 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (2178714778325 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (-20308477227 : Int) * 1099511627776 * (2178714778325 : Int) = (-20308477227 : Int) * 1099511627776 * (2178714778325 : Int) := rfl
  have hBridge19 : ((q11EdgeS002G034082P06LogDown - (1 : Rat)) / (q11EdgeS002G034082P06LogDown + (1 : Rat))) = N3.frac (-20308477227) (2178714778325) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS002G034082P06LogDown = ((q11EdgeS002G034082P06LogDown - (1 : Rat)) / (q11EdgeS002G034082P06LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS002G034082P06LogDown = N3.frac (-20308477227) (2178714778325) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS002G034082P06LogY = N3.frac (-20308477227) (2178714778325) := rfl
  have hInt23 : (2178714778325 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (2178714778325 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (-20308477227 : Int) * 2178714778325 = (-20308477227 : Int) * 2178714778325 := rfl
  have hBridge26 : logCoordinate q11EdgeS002G034082P06LogDown = q11EdgeS002G034082P06LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS002G034082P06LogH0 : Rat := ((185569713124935384063865603771581827075822737557793578404516671436439821780842359437454366274898137232793751080465198982308668 : Rat) / 185564338478913271004432847536951473494515111603373931264413812198467714939631051456478192913450063679630861623096466064453125)
def q11EdgeS002G034082P06LogH1 : Rat := ((39094566401051590844952163758666812901387522389687488758907356710719868611611163544624060055721789901 : Rat) / 117277584897004023593851306600510621632501676692446784634302654768903544296435156416995128021240234375)
def q11EdgeS002G034082P06LogH2 : Rat := ((1647213718463810289379907945154218342762042849140297650096708263426095610848 : Rat) / 8235557442422492525170471579824951524602054113096601869582642882376220703125)
def q11EdgeS002G034082P06LogH3 : Rat := ((247869763449797877414908278124051146332934900442887 : Rat) / 1734971088814768484366333098503818133698121686328125)
def q11EdgeS002G034082P06LogH4 : Rat := ((52218490846434808986347636 : Rat) / 469933010443883635090756875)
def q11EdgeS002G034082P06LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS002G034082P06LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS002G034082P06LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS002G034082P06LogP1 : Rat := ((412434247279577609529 : Rat) / 4746798085291753889805625)
def q11EdgeS002G034082P06LogP2 : Rat := ((170102008329071770806469919075949991601841 : Rat) / 22532092062529460835926403876672962775300281640625)
def q11EdgeS002G034082P06LogP3 : Rat := ((70155893765945156866246937079788199058261791895517332335542889 : Rat) / 106955291460032370456759371166557812007818884585670154150423933537353515625)
def q11EdgeS002G034082P06LogP4 : Rat := ((28934693237583602088880855594539064252665567903631234413283184266077718429074589281 : Rat) / 507695172714303132440914747188357669404769163170765301447197639692223135482403274532446441650390625)
def q11EdgeS002G034082P06LogP5 : Rat := ((11933658425708277394893747882147896875146218891530293071707385256547164945416633940274529209819466858649 : Rat) / 2409926473752120402654972045934434720707988462381479626810568989590489804410792876058158349525325502332868332767486572265625)
def q11EdgeS002G034082P06LogP6 : Rat := ((4921849430098582524625254185554334174173099225813659950755971924299673146848220292313416709906997854275567570293326358466321 : Rat) / 11439434371300473314874784788257492786790759300723615471148223625250853631154266737495044925995483452901511274170681277920460252127707004547119140625)
theorem q11EdgeS002G034082P06LogH6_exact : hsum (q11EdgeS002G034082P06LogY ^ 2) 6 0 = q11EdgeS002G034082P06LogH6 := by
  have hBridge1 : q11EdgeS002G034082P06LogY = N3.frac (-20308477227) (2178714778325) := rfl
  have hInt2 : (2178714778325 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2178714778325 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4746798085291753889805625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-20308477227 : Int) * (-20308477227 : Int) * (4746798085291753889805625 : Int) = (412434247279577609529 : Int) * 2178714778325 * 2178714778325 := rfl
  have hBridge6 : (q11EdgeS002G034082P06LogY * q11EdgeS002G034082P06LogY) = N3.frac (412434247279577609529) (4746798085291753889805625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G034082P06LogY ^ 2) = (q11EdgeS002G034082P06LogY * q11EdgeS002G034082P06LogY) := pow_two q11EdgeS002G034082P06LogY
  have hBridge8 : (q11EdgeS002G034082P06LogY ^ 2) = N3.frac (412434247279577609529) (4746798085291753889805625) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G034082P06LogH6 = N3.frac (0) (1) := rfl
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge14 : (0 : Rat) = q11EdgeS002G034082P06LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS002G034082P06LogH5_exact : hsum (q11EdgeS002G034082P06LogY ^ 2) 5 1 = q11EdgeS002G034082P06LogH5 := by
  have hBridge1 : q11EdgeS002G034082P06LogY = N3.frac (-20308477227) (2178714778325) := rfl
  have hInt2 : (2178714778325 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2178714778325 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4746798085291753889805625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-20308477227 : Int) * (-20308477227 : Int) * (4746798085291753889805625 : Int) = (412434247279577609529 : Int) * 2178714778325 * 2178714778325 := rfl
  have hBridge6 : (q11EdgeS002G034082P06LogY * q11EdgeS002G034082P06LogY) = N3.frac (412434247279577609529) (4746798085291753889805625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G034082P06LogY ^ 2) = (q11EdgeS002G034082P06LogY * q11EdgeS002G034082P06LogY) := pow_two q11EdgeS002G034082P06LogY
  have hBridge8 : (q11EdgeS002G034082P06LogY ^ 2) = N3.frac (412434247279577609529) (4746798085291753889805625) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G034082P06LogH5 = N3.frac (1) (11) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G034082P06LogH6 = N3.frac (0) (1) := rfl
  have hInt19 : (4746798085291753889805625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (412434247279577609529 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 4746798085291753889805625 * 1 := rfl
  have hBridge23 : ((q11EdgeS002G034082P06LogY ^ 2) * q11EdgeS002G034082P06LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS002G034082P06LogY ^ 2) * q11EdgeS002G034082P06LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS002G034082P06LogY ^ 2) * q11EdgeS002G034082P06LogH6)) = q11EdgeS002G034082P06LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G034082P06LogY ^ 2) 5 0 q11EdgeS002G034082P06LogH6 q11EdgeS002G034082P06LogH5 q11EdgeS002G034082P06LogH6_exact hBridge32
theorem q11EdgeS002G034082P06LogH4_exact : hsum (q11EdgeS002G034082P06LogY ^ 2) 4 2 = q11EdgeS002G034082P06LogH4 := by
  have hBridge1 : q11EdgeS002G034082P06LogY = N3.frac (-20308477227) (2178714778325) := rfl
  have hInt2 : (2178714778325 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2178714778325 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4746798085291753889805625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-20308477227 : Int) * (-20308477227 : Int) * (4746798085291753889805625 : Int) = (412434247279577609529 : Int) * 2178714778325 * 2178714778325 := rfl
  have hBridge6 : (q11EdgeS002G034082P06LogY * q11EdgeS002G034082P06LogY) = N3.frac (412434247279577609529) (4746798085291753889805625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G034082P06LogY ^ 2) = (q11EdgeS002G034082P06LogY * q11EdgeS002G034082P06LogY) := pow_two q11EdgeS002G034082P06LogY
  have hBridge8 : (q11EdgeS002G034082P06LogY ^ 2) = N3.frac (412434247279577609529) (4746798085291753889805625) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G034082P06LogH4 = N3.frac (52218490846434808986347636) (469933010443883635090756875) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G034082P06LogH5 = N3.frac (1) (11) := rfl
  have hInt19 : (4746798085291753889805625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (52214778938209292787861875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (412434247279577609529 : Int) * (1 : Int) * (52214778938209292787861875 : Int) = (412434247279577609529 : Int) * 4746798085291753889805625 * 11 := rfl
  have hBridge23 : ((q11EdgeS002G034082P06LogY ^ 2) * q11EdgeS002G034082P06LogH5) = N3.frac (412434247279577609529) (52214778938209292787861875) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (52214778938209292787861875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (469933010443883635090756875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 52214778938209292787861875 + (412434247279577609529 : Int) * 9) * (469933010443883635090756875 : Int) = (52218490846434808986347636 : Int) * 9 * 52214778938209292787861875 := rfl
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS002G034082P06LogY ^ 2) * q11EdgeS002G034082P06LogH5)) = N3.frac (52218490846434808986347636) (469933010443883635090756875) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (469933010443883635090756875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (469933010443883635090756875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (52218490846434808986347636 : Int) * 469933010443883635090756875 = (52218490846434808986347636 : Int) * 469933010443883635090756875 := rfl
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS002G034082P06LogY ^ 2) * q11EdgeS002G034082P06LogH5)) = q11EdgeS002G034082P06LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G034082P06LogY ^ 2) 4 1 q11EdgeS002G034082P06LogH5 q11EdgeS002G034082P06LogH4 q11EdgeS002G034082P06LogH5_exact hBridge32
theorem q11EdgeS002G034082P06LogH3_exact : hsum (q11EdgeS002G034082P06LogY ^ 2) 3 3 = q11EdgeS002G034082P06LogH3 := by
  have hBridge1 : q11EdgeS002G034082P06LogY = N3.frac (-20308477227) (2178714778325) := rfl
  have hInt2 : (2178714778325 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2178714778325 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4746798085291753889805625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-20308477227 : Int) * (-20308477227 : Int) * (4746798085291753889805625 : Int) = (412434247279577609529 : Int) * 2178714778325 * 2178714778325 := rfl
  have hBridge6 : (q11EdgeS002G034082P06LogY * q11EdgeS002G034082P06LogY) = N3.frac (412434247279577609529) (4746798085291753889805625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G034082P06LogY ^ 2) = (q11EdgeS002G034082P06LogY * q11EdgeS002G034082P06LogY) := pow_two q11EdgeS002G034082P06LogY
  have hBridge8 : (q11EdgeS002G034082P06LogY ^ 2) = N3.frac (412434247279577609529) (4746798085291753889805625) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G034082P06LogH3 = N3.frac (247869763449797877414908278124051146332934900442887) (1734971088814768484366333098503818133698121686328125) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G034082P06LogH4 = N3.frac (52218490846434808986347636) (469933010443883635090756875) := rfl
  have hInt19 : (4746798085291753889805625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (469933010443883635090756875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (247853012687824069195190442643402590528303098046875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (412434247279577609529 : Int) * (52218490846434808986347636 : Int) * (247853012687824069195190442643402590528303098046875 : Int) = (2392965996258317102547925806936543518828913716 : Int) * 4746798085291753889805625 * 469933010443883635090756875 := rfl
  have hBridge23 : ((q11EdgeS002G034082P06LogY ^ 2) * q11EdgeS002G034082P06LogH4) = N3.frac (2392965996258317102547925806936543518828913716) (247853012687824069195190442643402590528303098046875) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (247853012687824069195190442643402590528303098046875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1734971088814768484366333098503818133698121686328125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 247853012687824069195190442643402590528303098046875 + (2392965996258317102547925806936543518828913716 : Int) * 7) * (1734971088814768484366333098503818133698121686328125 : Int) = (247869763449797877414908278124051146332934900442887 : Int) * 7 * 247853012687824069195190442643402590528303098046875 := rfl
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS002G034082P06LogY ^ 2) * q11EdgeS002G034082P06LogH4)) = N3.frac (247869763449797877414908278124051146332934900442887) (1734971088814768484366333098503818133698121686328125) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (1734971088814768484366333098503818133698121686328125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (1734971088814768484366333098503818133698121686328125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (247869763449797877414908278124051146332934900442887 : Int) * 1734971088814768484366333098503818133698121686328125 = (247869763449797877414908278124051146332934900442887 : Int) * 1734971088814768484366333098503818133698121686328125 := rfl
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS002G034082P06LogY ^ 2) * q11EdgeS002G034082P06LogH4)) = q11EdgeS002G034082P06LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G034082P06LogY ^ 2) 3 2 q11EdgeS002G034082P06LogH4 q11EdgeS002G034082P06LogH3 q11EdgeS002G034082P06LogH4_exact hBridge32
theorem q11EdgeS002G034082P06LogH2_exact : hsum (q11EdgeS002G034082P06LogY ^ 2) 2 4 = q11EdgeS002G034082P06LogH2 := by
  have hBridge1 : q11EdgeS002G034082P06LogY = N3.frac (-20308477227) (2178714778325) := rfl
  have hInt2 : (2178714778325 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2178714778325 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4746798085291753889805625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-20308477227 : Int) * (-20308477227 : Int) * (4746798085291753889805625 : Int) = (412434247279577609529 : Int) * 2178714778325 * 2178714778325 := rfl
  have hBridge6 : (q11EdgeS002G034082P06LogY * q11EdgeS002G034082P06LogY) = N3.frac (412434247279577609529) (4746798085291753889805625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G034082P06LogY ^ 2) = (q11EdgeS002G034082P06LogY * q11EdgeS002G034082P06LogY) := pow_two q11EdgeS002G034082P06LogY
  have hBridge8 : (q11EdgeS002G034082P06LogY ^ 2) = N3.frac (412434247279577609529) (4746798085291753889805625) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G034082P06LogH2 = N3.frac (1647213718463810289379907945154218342762042849140297650096708263426095610848) (8235557442422492525170471579824951524602054113096601869582642882376220703125) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G034082P06LogH3 = N3.frac (247869763449797877414908278124051146332934900442887) (1734971088814768484366333098503818133698121686328125) := rfl
  have hInt19 : (4746798085291753889805625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1734971088814768484366333098503818133698121686328125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (8235557442422492525170471579824951524602054113096601869582642882376220703125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (412434247279577609529 : Int) * (247869763449797877414908278124051146332934900442887 : Int) * (8235557442422492525170471579824951524602054113096601869582642882376220703125 : Int) = (102229979311784345813629189228037841632026520977276180179686950851470223 : Int) * 4746798085291753889805625 * 1734971088814768484366333098503818133698121686328125 := rfl
  have hBridge23 : ((q11EdgeS002G034082P06LogY ^ 2) * q11EdgeS002G034082P06LogH3) = N3.frac (102229979311784345813629189228037841632026520977276180179686950851470223) (8235557442422492525170471579824951524602054113096601869582642882376220703125) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (8235557442422492525170471579824951524602054113096601869582642882376220703125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (8235557442422492525170471579824951524602054113096601869582642882376220703125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 8235557442422492525170471579824951524602054113096601869582642882376220703125 + (102229979311784345813629189228037841632026520977276180179686950851470223 : Int) * 5) * (8235557442422492525170471579824951524602054113096601869582642882376220703125 : Int) = (1647213718463810289379907945154218342762042849140297650096708263426095610848 : Int) * 5 * 8235557442422492525170471579824951524602054113096601869582642882376220703125 := rfl
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS002G034082P06LogY ^ 2) * q11EdgeS002G034082P06LogH3)) = N3.frac (1647213718463810289379907945154218342762042849140297650096708263426095610848) (8235557442422492525170471579824951524602054113096601869582642882376220703125) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (8235557442422492525170471579824951524602054113096601869582642882376220703125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (8235557442422492525170471579824951524602054113096601869582642882376220703125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1647213718463810289379907945154218342762042849140297650096708263426095610848 : Int) * 8235557442422492525170471579824951524602054113096601869582642882376220703125 = (1647213718463810289379907945154218342762042849140297650096708263426095610848 : Int) * 8235557442422492525170471579824951524602054113096601869582642882376220703125 := rfl
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS002G034082P06LogY ^ 2) * q11EdgeS002G034082P06LogH3)) = q11EdgeS002G034082P06LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G034082P06LogY ^ 2) 2 3 q11EdgeS002G034082P06LogH3 q11EdgeS002G034082P06LogH2 q11EdgeS002G034082P06LogH3_exact hBridge32
theorem q11EdgeS002G034082P06LogH1_exact : hsum (q11EdgeS002G034082P06LogY ^ 2) 1 5 = q11EdgeS002G034082P06LogH1 := by
  have hBridge1 : q11EdgeS002G034082P06LogY = N3.frac (-20308477227) (2178714778325) := rfl
  have hInt2 : (2178714778325 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2178714778325 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4746798085291753889805625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-20308477227 : Int) * (-20308477227 : Int) * (4746798085291753889805625 : Int) = (412434247279577609529 : Int) * 2178714778325 * 2178714778325 := rfl
  have hBridge6 : (q11EdgeS002G034082P06LogY * q11EdgeS002G034082P06LogY) = N3.frac (412434247279577609529) (4746798085291753889805625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G034082P06LogY ^ 2) = (q11EdgeS002G034082P06LogY * q11EdgeS002G034082P06LogY) := pow_two q11EdgeS002G034082P06LogY
  have hBridge8 : (q11EdgeS002G034082P06LogY ^ 2) = N3.frac (412434247279577609529) (4746798085291753889805625) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G034082P06LogH1 = N3.frac (39094566401051590844952163758666812901387522389687488758907356710719868611611163544624060055721789901) (117277584897004023593851306600510621632501676692446784634302654768903544296435156416995128021240234375) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G034082P06LogH2 = N3.frac (1647213718463810289379907945154218342762042849140297650096708263426095610848) (8235557442422492525170471579824951524602054113096601869582642882376220703125) := rfl
  have hInt19 : (4746798085291753889805625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (8235557442422492525170471579824951524602054113096601869582642882376220703125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (39092528299001341197950435533503540544167225564148928211434218256301181432145052138998376007080078125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (412434247279577609529 : Int) * (1647213718463810289379907945154218342762042849140297650096708263426095610848 : Int) * (39092528299001341197950435533503540544167225564148928211434218256301181432145052138998376007080078125 : Int) = (679367350083215667242741721090785740098941846186849157712818139562393155370468541894682880570592 : Int) * 4746798085291753889805625 * 8235557442422492525170471579824951524602054113096601869582642882376220703125 := rfl
  have hBridge23 : ((q11EdgeS002G034082P06LogY ^ 2) * q11EdgeS002G034082P06LogH2) = N3.frac (679367350083215667242741721090785740098941846186849157712818139562393155370468541894682880570592) (39092528299001341197950435533503540544167225564148928211434218256301181432145052138998376007080078125) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (39092528299001341197950435533503540544167225564148928211434218256301181432145052138998376007080078125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (117277584897004023593851306600510621632501676692446784634302654768903544296435156416995128021240234375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 39092528299001341197950435533503540544167225564148928211434218256301181432145052138998376007080078125 + (679367350083215667242741721090785740098941846186849157712818139562393155370468541894682880570592 : Int) * 3) * (117277584897004023593851306600510621632501676692446784634302654768903544296435156416995128021240234375 : Int) = (39094566401051590844952163758666812901387522389687488758907356710719868611611163544624060055721789901 : Int) * 3 * 39092528299001341197950435533503540544167225564148928211434218256301181432145052138998376007080078125 := rfl
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS002G034082P06LogY ^ 2) * q11EdgeS002G034082P06LogH2)) = N3.frac (39094566401051590844952163758666812901387522389687488758907356710719868611611163544624060055721789901) (117277584897004023593851306600510621632501676692446784634302654768903544296435156416995128021240234375) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (117277584897004023593851306600510621632501676692446784634302654768903544296435156416995128021240234375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (117277584897004023593851306600510621632501676692446784634302654768903544296435156416995128021240234375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (39094566401051590844952163758666812901387522389687488758907356710719868611611163544624060055721789901 : Int) * 117277584897004023593851306600510621632501676692446784634302654768903544296435156416995128021240234375 = (39094566401051590844952163758666812901387522389687488758907356710719868611611163544624060055721789901 : Int) * 117277584897004023593851306600510621632501676692446784634302654768903544296435156416995128021240234375 := rfl
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS002G034082P06LogY ^ 2) * q11EdgeS002G034082P06LogH2)) = q11EdgeS002G034082P06LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G034082P06LogY ^ 2) 1 4 q11EdgeS002G034082P06LogH2 q11EdgeS002G034082P06LogH1 q11EdgeS002G034082P06LogH2_exact hBridge32
theorem q11EdgeS002G034082P06LogH0_exact : hsum (q11EdgeS002G034082P06LogY ^ 2) 0 6 = q11EdgeS002G034082P06LogH0 := by
  have hBridge1 : q11EdgeS002G034082P06LogY = N3.frac (-20308477227) (2178714778325) := rfl
  have hInt2 : (2178714778325 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2178714778325 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4746798085291753889805625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-20308477227 : Int) * (-20308477227 : Int) * (4746798085291753889805625 : Int) = (412434247279577609529 : Int) * 2178714778325 * 2178714778325 := rfl
  have hBridge6 : (q11EdgeS002G034082P06LogY * q11EdgeS002G034082P06LogY) = N3.frac (412434247279577609529) (4746798085291753889805625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G034082P06LogY ^ 2) = (q11EdgeS002G034082P06LogY * q11EdgeS002G034082P06LogY) := pow_two q11EdgeS002G034082P06LogY
  have hBridge8 : (q11EdgeS002G034082P06LogY ^ 2) = N3.frac (412434247279577609529) (4746798085291753889805625) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G034082P06LogH0 = N3.frac (185569713124935384063865603771581827075822737557793578404516671436439821780842359437454366274898137232793751080465198982308668) (185564338478913271004432847536951473494515111603373931264413812198467714939631051456478192913450063679630861623096466064453125) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G034082P06LogH1 = N3.frac (39094566401051590844952163758666812901387522389687488758907356710719868611611163544624060055721789901) (117277584897004023593851306600510621632501676692446784634302654768903544296435156416995128021240234375) := rfl
  have hInt19 : (4746798085291753889805625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (117277584897004023593851306600510621632501676692446784634302654768903544296435156416995128021240234375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (185564338478913271004432847536951473494515111603373931264413812198467714939631051456478192913450063679630861623096466064453125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (412434247279577609529 : Int) * (39094566401051590844952163758666812901387522389687488758907356710719868611611163544624060055721789901 : Int) * (185564338478913271004432847536951473494515111603373931264413812198467714939631051456478192913450063679630861623096466064453125 : Int) = (5374646022113059432756234630353581307625954419647140102859237972106841211307980976173361448073553162889457368732917855543 : Int) * 4746798085291753889805625 * 117277584897004023593851306600510621632501676692446784634302654768903544296435156416995128021240234375 := rfl
  have hBridge23 : ((q11EdgeS002G034082P06LogY ^ 2) * q11EdgeS002G034082P06LogH1) = N3.frac (5374646022113059432756234630353581307625954419647140102859237972106841211307980976173361448073553162889457368732917855543) (185564338478913271004432847536951473494515111603373931264413812198467714939631051456478192913450063679630861623096466064453125) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (185564338478913271004432847536951473494515111603373931264413812198467714939631051456478192913450063679630861623096466064453125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (185564338478913271004432847536951473494515111603373931264413812198467714939631051456478192913450063679630861623096466064453125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 185564338478913271004432847536951473494515111603373931264413812198467714939631051456478192913450063679630861623096466064453125 + (5374646022113059432756234630353581307625954419647140102859237972106841211307980976173361448073553162889457368732917855543 : Int) * 1) * (185564338478913271004432847536951473494515111603373931264413812198467714939631051456478192913450063679630861623096466064453125 : Int) = (185569713124935384063865603771581827075822737557793578404516671436439821780842359437454366274898137232793751080465198982308668 : Int) * 1 * 185564338478913271004432847536951473494515111603373931264413812198467714939631051456478192913450063679630861623096466064453125 := rfl
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS002G034082P06LogY ^ 2) * q11EdgeS002G034082P06LogH1)) = N3.frac (185569713124935384063865603771581827075822737557793578404516671436439821780842359437454366274898137232793751080465198982308668) (185564338478913271004432847536951473494515111603373931264413812198467714939631051456478192913450063679630861623096466064453125) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (185564338478913271004432847536951473494515111603373931264413812198467714939631051456478192913450063679630861623096466064453125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (185564338478913271004432847536951473494515111603373931264413812198467714939631051456478192913450063679630861623096466064453125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (185569713124935384063865603771581827075822737557793578404516671436439821780842359437454366274898137232793751080465198982308668 : Int) * 185564338478913271004432847536951473494515111603373931264413812198467714939631051456478192913450063679630861623096466064453125 = (185569713124935384063865603771581827075822737557793578404516671436439821780842359437454366274898137232793751080465198982308668 : Int) * 185564338478913271004432847536951473494515111603373931264413812198467714939631051456478192913450063679630861623096466064453125 := rfl
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS002G034082P06LogY ^ 2) * q11EdgeS002G034082P06LogH1)) = q11EdgeS002G034082P06LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G034082P06LogY ^ 2) 0 5 q11EdgeS002G034082P06LogH1 q11EdgeS002G034082P06LogH0 q11EdgeS002G034082P06LogH1_exact hBridge32
theorem q11EdgeS002G034082P06LogP0_exact : (q11EdgeS002G034082P06LogY ^ 2) ^ (0 : Nat) = q11EdgeS002G034082P06LogP0 := by
  have hBridge1 : q11EdgeS002G034082P06LogP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS002G034082P06LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS002G034082P06LogP1_exact : (q11EdgeS002G034082P06LogY ^ 2) ^ (1 : Nat) = q11EdgeS002G034082P06LogP1 := by
  have hBridge1 : q11EdgeS002G034082P06LogP1 = N3.frac (412434247279577609529) (4746798085291753889805625) := rfl
  have hBridge2 : q11EdgeS002G034082P06LogP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS002G034082P06LogY = N3.frac (-20308477227) (2178714778325) := rfl
  have hInt4 : (2178714778325 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2178714778325 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4746798085291753889805625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-20308477227 : Int) * (-20308477227 : Int) * (4746798085291753889805625 : Int) = (412434247279577609529 : Int) * 2178714778325 * 2178714778325 := rfl
  have hBridge8 : (q11EdgeS002G034082P06LogY * q11EdgeS002G034082P06LogY) = N3.frac (412434247279577609529) (4746798085291753889805625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G034082P06LogY ^ 2) = (q11EdgeS002G034082P06LogY * q11EdgeS002G034082P06LogY) := pow_two q11EdgeS002G034082P06LogY
  have hBridge10 : (q11EdgeS002G034082P06LogY ^ 2) = N3.frac (412434247279577609529) (4746798085291753889805625) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4746798085291753889805625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4746798085291753889805625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) * (412434247279577609529 : Int) * (4746798085291753889805625 : Int) = (412434247279577609529 : Int) * 1 * 4746798085291753889805625 := rfl
  have hBridge15 : (q11EdgeS002G034082P06LogP0 * (q11EdgeS002G034082P06LogY ^ 2)) = N3.frac (412434247279577609529) (4746798085291753889805625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (4746798085291753889805625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (4746798085291753889805625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (412434247279577609529 : Int) * 4746798085291753889805625 = (412434247279577609529 : Int) * 4746798085291753889805625 := rfl
  have hBridge19 : (q11EdgeS002G034082P06LogP0 * (q11EdgeS002G034082P06LogY ^ 2)) = q11EdgeS002G034082P06LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G034082P06LogY ^ 2) 0 q11EdgeS002G034082P06LogP0 q11EdgeS002G034082P06LogP1 q11EdgeS002G034082P06LogP0_exact hBridge19
theorem q11EdgeS002G034082P06LogP2_exact : (q11EdgeS002G034082P06LogY ^ 2) ^ (2 : Nat) = q11EdgeS002G034082P06LogP2 := by
  have hBridge1 : q11EdgeS002G034082P06LogP2 = N3.frac (170102008329071770806469919075949991601841) (22532092062529460835926403876672962775300281640625) := rfl
  have hBridge2 : q11EdgeS002G034082P06LogP1 = N3.frac (412434247279577609529) (4746798085291753889805625) := rfl
  have hBridge3 : q11EdgeS002G034082P06LogY = N3.frac (-20308477227) (2178714778325) := rfl
  have hInt4 : (2178714778325 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2178714778325 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4746798085291753889805625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-20308477227 : Int) * (-20308477227 : Int) * (4746798085291753889805625 : Int) = (412434247279577609529 : Int) * 2178714778325 * 2178714778325 := rfl
  have hBridge8 : (q11EdgeS002G034082P06LogY * q11EdgeS002G034082P06LogY) = N3.frac (412434247279577609529) (4746798085291753889805625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G034082P06LogY ^ 2) = (q11EdgeS002G034082P06LogY * q11EdgeS002G034082P06LogY) := pow_two q11EdgeS002G034082P06LogY
  have hBridge10 : (q11EdgeS002G034082P06LogY ^ 2) = N3.frac (412434247279577609529) (4746798085291753889805625) := hBridge9.trans hBridge8
  have hInt11 : (4746798085291753889805625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4746798085291753889805625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (22532092062529460835926403876672962775300281640625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (412434247279577609529 : Int) * (412434247279577609529 : Int) * (22532092062529460835926403876672962775300281640625 : Int) = (170102008329071770806469919075949991601841 : Int) * 4746798085291753889805625 * 4746798085291753889805625 := rfl
  have hBridge15 : (q11EdgeS002G034082P06LogP1 * (q11EdgeS002G034082P06LogY ^ 2)) = N3.frac (170102008329071770806469919075949991601841) (22532092062529460835926403876672962775300281640625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (22532092062529460835926403876672962775300281640625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (22532092062529460835926403876672962775300281640625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (170102008329071770806469919075949991601841 : Int) * 22532092062529460835926403876672962775300281640625 = (170102008329071770806469919075949991601841 : Int) * 22532092062529460835926403876672962775300281640625 := rfl
  have hBridge19 : (q11EdgeS002G034082P06LogP1 * (q11EdgeS002G034082P06LogY ^ 2)) = q11EdgeS002G034082P06LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G034082P06LogY ^ 2) 1 q11EdgeS002G034082P06LogP1 q11EdgeS002G034082P06LogP2 q11EdgeS002G034082P06LogP1_exact hBridge19
theorem q11EdgeS002G034082P06LogP3_exact : (q11EdgeS002G034082P06LogY ^ 2) ^ (3 : Nat) = q11EdgeS002G034082P06LogP3 := by
  have hBridge1 : q11EdgeS002G034082P06LogP3 = N3.frac (70155893765945156866246937079788199058261791895517332335542889) (106955291460032370456759371166557812007818884585670154150423933537353515625) := rfl
  have hBridge2 : q11EdgeS002G034082P06LogP2 = N3.frac (170102008329071770806469919075949991601841) (22532092062529460835926403876672962775300281640625) := rfl
  have hBridge3 : q11EdgeS002G034082P06LogY = N3.frac (-20308477227) (2178714778325) := rfl
  have hInt4 : (2178714778325 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2178714778325 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4746798085291753889805625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-20308477227 : Int) * (-20308477227 : Int) * (4746798085291753889805625 : Int) = (412434247279577609529 : Int) * 2178714778325 * 2178714778325 := rfl
  have hBridge8 : (q11EdgeS002G034082P06LogY * q11EdgeS002G034082P06LogY) = N3.frac (412434247279577609529) (4746798085291753889805625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G034082P06LogY ^ 2) = (q11EdgeS002G034082P06LogY * q11EdgeS002G034082P06LogY) := pow_two q11EdgeS002G034082P06LogY
  have hBridge10 : (q11EdgeS002G034082P06LogY ^ 2) = N3.frac (412434247279577609529) (4746798085291753889805625) := hBridge9.trans hBridge8
  have hInt11 : (22532092062529460835926403876672962775300281640625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4746798085291753889805625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (106955291460032370456759371166557812007818884585670154150423933537353515625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (170102008329071770806469919075949991601841 : Int) * (412434247279577609529 : Int) * (106955291460032370456759371166557812007818884585670154150423933537353515625 : Int) = (70155893765945156866246937079788199058261791895517332335542889 : Int) * 22532092062529460835926403876672962775300281640625 * 4746798085291753889805625 := rfl
  have hBridge15 : (q11EdgeS002G034082P06LogP2 * (q11EdgeS002G034082P06LogY ^ 2)) = N3.frac (70155893765945156866246937079788199058261791895517332335542889) (106955291460032370456759371166557812007818884585670154150423933537353515625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (106955291460032370456759371166557812007818884585670154150423933537353515625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (106955291460032370456759371166557812007818884585670154150423933537353515625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (70155893765945156866246937079788199058261791895517332335542889 : Int) * 106955291460032370456759371166557812007818884585670154150423933537353515625 = (70155893765945156866246937079788199058261791895517332335542889 : Int) * 106955291460032370456759371166557812007818884585670154150423933537353515625 := rfl
  have hBridge19 : (q11EdgeS002G034082P06LogP2 * (q11EdgeS002G034082P06LogY ^ 2)) = q11EdgeS002G034082P06LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G034082P06LogY ^ 2) 2 q11EdgeS002G034082P06LogP2 q11EdgeS002G034082P06LogP3 q11EdgeS002G034082P06LogP2_exact hBridge19
theorem q11EdgeS002G034082P06LogP4_exact : (q11EdgeS002G034082P06LogY ^ 2) ^ (4 : Nat) = q11EdgeS002G034082P06LogP4 := by
  have hBridge1 : q11EdgeS002G034082P06LogP4 = N3.frac (28934693237583602088880855594539064252665567903631234413283184266077718429074589281) (507695172714303132440914747188357669404769163170765301447197639692223135482403274532446441650390625) := rfl
  have hBridge2 : q11EdgeS002G034082P06LogP3 = N3.frac (70155893765945156866246937079788199058261791895517332335542889) (106955291460032370456759371166557812007818884585670154150423933537353515625) := rfl
  have hBridge3 : q11EdgeS002G034082P06LogY = N3.frac (-20308477227) (2178714778325) := rfl
  have hInt4 : (2178714778325 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2178714778325 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4746798085291753889805625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-20308477227 : Int) * (-20308477227 : Int) * (4746798085291753889805625 : Int) = (412434247279577609529 : Int) * 2178714778325 * 2178714778325 := rfl
  have hBridge8 : (q11EdgeS002G034082P06LogY * q11EdgeS002G034082P06LogY) = N3.frac (412434247279577609529) (4746798085291753889805625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G034082P06LogY ^ 2) = (q11EdgeS002G034082P06LogY * q11EdgeS002G034082P06LogY) := pow_two q11EdgeS002G034082P06LogY
  have hBridge10 : (q11EdgeS002G034082P06LogY ^ 2) = N3.frac (412434247279577609529) (4746798085291753889805625) := hBridge9.trans hBridge8
  have hInt11 : (106955291460032370456759371166557812007818884585670154150423933537353515625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4746798085291753889805625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (507695172714303132440914747188357669404769163170765301447197639692223135482403274532446441650390625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (70155893765945156866246937079788199058261791895517332335542889 : Int) * (412434247279577609529 : Int) * (507695172714303132440914747188357669404769163170765301447197639692223135482403274532446441650390625 : Int) = (28934693237583602088880855594539064252665567903631234413283184266077718429074589281 : Int) * 106955291460032370456759371166557812007818884585670154150423933537353515625 * 4746798085291753889805625 := rfl
  have hBridge15 : (q11EdgeS002G034082P06LogP3 * (q11EdgeS002G034082P06LogY ^ 2)) = N3.frac (28934693237583602088880855594539064252665567903631234413283184266077718429074589281) (507695172714303132440914747188357669404769163170765301447197639692223135482403274532446441650390625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (507695172714303132440914747188357669404769163170765301447197639692223135482403274532446441650390625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (507695172714303132440914747188357669404769163170765301447197639692223135482403274532446441650390625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (28934693237583602088880855594539064252665567903631234413283184266077718429074589281 : Int) * 507695172714303132440914747188357669404769163170765301447197639692223135482403274532446441650390625 = (28934693237583602088880855594539064252665567903631234413283184266077718429074589281 : Int) * 507695172714303132440914747188357669404769163170765301447197639692223135482403274532446441650390625 := rfl
  have hBridge19 : (q11EdgeS002G034082P06LogP3 * (q11EdgeS002G034082P06LogY ^ 2)) = q11EdgeS002G034082P06LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G034082P06LogY ^ 2) 3 q11EdgeS002G034082P06LogP3 q11EdgeS002G034082P06LogP4 q11EdgeS002G034082P06LogP3_exact hBridge19
theorem q11EdgeS002G034082P06LogP5_exact : (q11EdgeS002G034082P06LogY ^ 2) ^ (5 : Nat) = q11EdgeS002G034082P06LogP5 := by
  have hBridge1 : q11EdgeS002G034082P06LogP5 = N3.frac (11933658425708277394893747882147896875146218891530293071707385256547164945416633940274529209819466858649) (2409926473752120402654972045934434720707988462381479626810568989590489804410792876058158349525325502332868332767486572265625) := rfl
  have hBridge2 : q11EdgeS002G034082P06LogP4 = N3.frac (28934693237583602088880855594539064252665567903631234413283184266077718429074589281) (507695172714303132440914747188357669404769163170765301447197639692223135482403274532446441650390625) := rfl
  have hBridge3 : q11EdgeS002G034082P06LogY = N3.frac (-20308477227) (2178714778325) := rfl
  have hInt4 : (2178714778325 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2178714778325 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4746798085291753889805625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-20308477227 : Int) * (-20308477227 : Int) * (4746798085291753889805625 : Int) = (412434247279577609529 : Int) * 2178714778325 * 2178714778325 := rfl
  have hBridge8 : (q11EdgeS002G034082P06LogY * q11EdgeS002G034082P06LogY) = N3.frac (412434247279577609529) (4746798085291753889805625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G034082P06LogY ^ 2) = (q11EdgeS002G034082P06LogY * q11EdgeS002G034082P06LogY) := pow_two q11EdgeS002G034082P06LogY
  have hBridge10 : (q11EdgeS002G034082P06LogY ^ 2) = N3.frac (412434247279577609529) (4746798085291753889805625) := hBridge9.trans hBridge8
  have hInt11 : (507695172714303132440914747188357669404769163170765301447197639692223135482403274532446441650390625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4746798085291753889805625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2409926473752120402654972045934434720707988462381479626810568989590489804410792876058158349525325502332868332767486572265625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (28934693237583602088880855594539064252665567903631234413283184266077718429074589281 : Int) * (412434247279577609529 : Int) * (2409926473752120402654972045934434720707988462381479626810568989590489804410792876058158349525325502332868332767486572265625 : Int) = (11933658425708277394893747882147896875146218891530293071707385256547164945416633940274529209819466858649 : Int) * 507695172714303132440914747188357669404769163170765301447197639692223135482403274532446441650390625 * 4746798085291753889805625 := rfl
  have hBridge15 : (q11EdgeS002G034082P06LogP4 * (q11EdgeS002G034082P06LogY ^ 2)) = N3.frac (11933658425708277394893747882147896875146218891530293071707385256547164945416633940274529209819466858649) (2409926473752120402654972045934434720707988462381479626810568989590489804410792876058158349525325502332868332767486572265625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (2409926473752120402654972045934434720707988462381479626810568989590489804410792876058158349525325502332868332767486572265625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (2409926473752120402654972045934434720707988462381479626810568989590489804410792876058158349525325502332868332767486572265625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (11933658425708277394893747882147896875146218891530293071707385256547164945416633940274529209819466858649 : Int) * 2409926473752120402654972045934434720707988462381479626810568989590489804410792876058158349525325502332868332767486572265625 = (11933658425708277394893747882147896875146218891530293071707385256547164945416633940274529209819466858649 : Int) * 2409926473752120402654972045934434720707988462381479626810568989590489804410792876058158349525325502332868332767486572265625 := rfl
  have hBridge19 : (q11EdgeS002G034082P06LogP4 * (q11EdgeS002G034082P06LogY ^ 2)) = q11EdgeS002G034082P06LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G034082P06LogY ^ 2) 4 q11EdgeS002G034082P06LogP4 q11EdgeS002G034082P06LogP5 q11EdgeS002G034082P06LogP4_exact hBridge19
theorem q11EdgeS002G034082P06LogP6_exact : (q11EdgeS002G034082P06LogY ^ 2) ^ (6 : Nat) = q11EdgeS002G034082P06LogP6 := by
  have hBridge1 : q11EdgeS002G034082P06LogP6 = N3.frac (4921849430098582524625254185554334174173099225813659950755971924299673146848220292313416709906997854275567570293326358466321) (11439434371300473314874784788257492786790759300723615471148223625250853631154266737495044925995483452901511274170681277920460252127707004547119140625) := rfl
  have hBridge2 : q11EdgeS002G034082P06LogP5 = N3.frac (11933658425708277394893747882147896875146218891530293071707385256547164945416633940274529209819466858649) (2409926473752120402654972045934434720707988462381479626810568989590489804410792876058158349525325502332868332767486572265625) := rfl
  have hBridge3 : q11EdgeS002G034082P06LogY = N3.frac (-20308477227) (2178714778325) := rfl
  have hInt4 : (2178714778325 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2178714778325 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4746798085291753889805625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-20308477227 : Int) * (-20308477227 : Int) * (4746798085291753889805625 : Int) = (412434247279577609529 : Int) * 2178714778325 * 2178714778325 := rfl
  have hBridge8 : (q11EdgeS002G034082P06LogY * q11EdgeS002G034082P06LogY) = N3.frac (412434247279577609529) (4746798085291753889805625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G034082P06LogY ^ 2) = (q11EdgeS002G034082P06LogY * q11EdgeS002G034082P06LogY) := pow_two q11EdgeS002G034082P06LogY
  have hBridge10 : (q11EdgeS002G034082P06LogY ^ 2) = N3.frac (412434247279577609529) (4746798085291753889805625) := hBridge9.trans hBridge8
  have hInt11 : (2409926473752120402654972045934434720707988462381479626810568989590489804410792876058158349525325502332868332767486572265625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4746798085291753889805625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (11439434371300473314874784788257492786790759300723615471148223625250853631154266737495044925995483452901511274170681277920460252127707004547119140625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11933658425708277394893747882147896875146218891530293071707385256547164945416633940274529209819466858649 : Int) * (412434247279577609529 : Int) * (11439434371300473314874784788257492786790759300723615471148223625250853631154266737495044925995483452901511274170681277920460252127707004547119140625 : Int) = (4921849430098582524625254185554334174173099225813659950755971924299673146848220292313416709906997854275567570293326358466321 : Int) * 2409926473752120402654972045934434720707988462381479626810568989590489804410792876058158349525325502332868332767486572265625 * 4746798085291753889805625 := rfl
  have hBridge15 : (q11EdgeS002G034082P06LogP5 * (q11EdgeS002G034082P06LogY ^ 2)) = N3.frac (4921849430098582524625254185554334174173099225813659950755971924299673146848220292313416709906997854275567570293326358466321) (11439434371300473314874784788257492786790759300723615471148223625250853631154266737495044925995483452901511274170681277920460252127707004547119140625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (11439434371300473314874784788257492786790759300723615471148223625250853631154266737495044925995483452901511274170681277920460252127707004547119140625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (11439434371300473314874784788257492786790759300723615471148223625250853631154266737495044925995483452901511274170681277920460252127707004547119140625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (4921849430098582524625254185554334174173099225813659950755971924299673146848220292313416709906997854275567570293326358466321 : Int) * 11439434371300473314874784788257492786790759300723615471148223625250853631154266737495044925995483452901511274170681277920460252127707004547119140625 = (4921849430098582524625254185554334174173099225813659950755971924299673146848220292313416709906997854275567570293326358466321 : Int) * 11439434371300473314874784788257492786790759300723615471148223625250853631154266737495044925995483452901511274170681277920460252127707004547119140625 := rfl
  have hBridge19 : (q11EdgeS002G034082P06LogP5 * (q11EdgeS002G034082P06LogY ^ 2)) = q11EdgeS002G034082P06LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G034082P06LogY ^ 2) 5 q11EdgeS002G034082P06LogP5 q11EdgeS002G034082P06LogP6 q11EdgeS002G034082P06LogP5_exact hBridge19
def q11EdgeS002G034082P06LogPositive : QI := ⟨((46351563265 : Rat) / 68719476736), ((370812506121 : Rat) / 549755813888)⟩
theorem q11EdgeS002G034082P06LogPositive_exact : logPos q11EdgeS002G034082P06LogArgument q11EdgeS002G034082P06LogK = q11EdgeS002G034082P06LogPositive := by
  refine q11LogPos082_exact q11EdgeS002G034082P06LogArgument q11EdgeS002G034082P06LogK q11EdgeS002G034082P06LogDown q11EdgeS002G034082P06LogUp q11EdgeS002G034082P06LogY q11EdgeS002G034082P06LogH0 q11EdgeS002G034082P06LogP6 q11EdgeS002G034082P06LogPositive
    q11EdgeS002G034082P06LogDown_exact q11EdgeS002G034082P06LogUp_exact q11EdgeS002G034082P06LogY_exact q11EdgeS002G034082P06LogH0_exact q11EdgeS002G034082P06LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G034082P06LogDown = N3.frac (1079203150549) (1099511627776) := rfl
  have hBridge5 : q11EdgeS002G034082P06LogUp = N3.frac (539601575275) (549755813888) := rfl
  have hBridge6 : q11EdgeS002G034082P06LogY = N3.frac (-20308477227) (2178714778325) := rfl
  have hBridge7 : q11EdgeS002G034082P06LogH0 = N3.frac (185569713124935384063865603771581827075822737557793578404516671436439821780842359437454366274898137232793751080465198982308668) (185564338478913271004432847536951473494515111603373931264413812198467714939631051456478192913450063679630861623096466064453125) := rfl
  have hBridge8 : q11EdgeS002G034082P06LogP6 = N3.frac (4921849430098582524625254185554334174173099225813659950755971924299673146848220292313416709906997854275567570293326358466321) (11439434371300473314874784788257492786790759300723615471148223625250853631154266737495044925995483452901511274170681277920460252127707004547119140625) := rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt11 : (0 : Int) * 1099511627776 < (1079203150549 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1079203150548 rfl
  have hBridge12 : (0 : Rat) < q11EdgeS002G034082P06LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (2178714778325 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2178714778324 rfl
  have hInt14 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt15 : (-20308477227 : Int) * 1 < (0 : Int) * 2178714778325 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 20308477226 rfl
  have hBridge16 : q11EdgeS002G034082P06LogY < (0 : Rat) := by simpa only [hBridge6, hBridge1] using N3.lt hInt13 hInt14 hInt15
  have hBridge17 : (-q11EdgeS002G034082P06LogY) = N3.frac (20308477227) (2178714778325) := (congrArg (fun a : Rat => -a) hBridge6).trans (N3.neg (-20308477227) (2178714778325))
  have hInt18 : (2178714778325 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (185564338478913271004432847536951473494515111603373931264413812198467714939631051456478192913450063679630861623096466064453125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (404291766574110794923323561513817751820884604480307469976831125805052768459367557031287554458623941400724086498993366761705875396728515625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (-20308477227 : Int) * (185569713124935384063865603771581827075822737557793578404516671436439821780842359437454366274898137232793751080465198982308668 : Int) * (404291766574110794923323561513817751820884604480307469976831125805052768459367557031287554458623941400724086498993366761705875396728515625 : Int) = (-3768638293018673253107513327783774844936398067981248483394965815808779498592175641512490528345485641736912691405534138098239159962703636 : Int) * 2178714778325 * 185564338478913271004432847536951473494515111603373931264413812198467714939631051456478192913450063679630861623096466064453125 := rfl
  have hBridge22 : (q11EdgeS002G034082P06LogY * q11EdgeS002G034082P06LogH0) = N3.frac (-3768638293018673253107513327783774844936398067981248483394965815808779498592175641512490528345485641736912691405534138098239159962703636) (404291766574110794923323561513817751820884604480307469976831125805052768459367557031287554458623941400724086498993366761705875396728515625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (404291766574110794923323561513817751820884604480307469976831125805052768459367557031287554458623941400724086498993366761705875396728515625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (404291766574110794923323561513817751820884604480307469976831125805052768459367557031287554458623941400724086498993366761705875396728515625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (2 : Int) * (-3768638293018673253107513327783774844936398067981248483394965815808779498592175641512490528345485641736912691405534138098239159962703636 : Int) * (404291766574110794923323561513817751820884604480307469976831125805052768459367557031287554458623941400724086498993366761705875396728515625 : Int) = (-7537276586037346506215026655567549689872796135962496966789931631617558997184351283024981056690971283473825382811068276196478319925407272 : Int) * 1 * 404291766574110794923323561513817751820884604480307469976831125805052768459367557031287554458623941400724086498993366761705875396728515625 := rfl
  have hBridge27 : ((2 : Rat) * (q11EdgeS002G034082P06LogY * q11EdgeS002G034082P06LogH0)) = N3.frac (-7537276586037346506215026655567549689872796135962496966789931631617558997184351283024981056690971283473825382811068276196478319925407272) (404291766574110794923323561513817751820884604480307469976831125805052768459367557031287554458623941400724086498993366761705875396728515625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge22).trans (N3.mul hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (2178714778325 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (11439434371300473314874784788257492786790759300723615471148223625250853631154266737495044925995483452901511274170681277920460252127707004547119140625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (24923264720431296460184994665080505459993115638034483893315242468905941441517289568859437771726165761039521713762264158638703275196390776002426445484161376953125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (20308477227 : Int) * (4921849430098582524625254185554334174173099225813659950755971924299673146848220292313416709906997854275567570293326358466321 : Int) * (24923264720431296460184994665080505459993115638034483893315242468905941441517289568859437771726165761039521713762264158638703275196390776002426445484161376953125 : Int) = (99955267065879991566332141336416627947342237183448043655449597258891280026310508631926306399707531211493228583801740060992118674971867 : Int) * 2178714778325 * 11439434371300473314874784788257492786790759300723615471148223625250853631154266737495044925995483452901511274170681277920460252127707004547119140625 := rfl
  have hBridge32 : ((-q11EdgeS002G034082P06LogY) * q11EdgeS002G034082P06LogP6) = N3.frac (99955267065879991566332141336416627947342237183448043655449597258891280026310508631926306399707531211493228583801740060992118674971867) (24923264720431296460184994665080505459993115638034483893315242468905941441517289568859437771726165761039521713762264158638703275196390776002426445484161376953125) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge8).trans (N3.mul hInt28 hInt29 hInt30 hInt31)
  have hInt33 : (2178714778325 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (2178714778325 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (4746798085291753889805625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (-20308477227 : Int) * (-20308477227 : Int) * (4746798085291753889805625 : Int) = (412434247279577609529 : Int) * 2178714778325 * 2178714778325 := rfl
  have hBridge37 : (q11EdgeS002G034082P06LogY * q11EdgeS002G034082P06LogY) = N3.frac (412434247279577609529) (4746798085291753889805625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt33 hInt34 hInt35 hInt36)
  have hBridge38 : (q11EdgeS002G034082P06LogY ^ 2) = (q11EdgeS002G034082P06LogY * q11EdgeS002G034082P06LogY) := pow_two q11EdgeS002G034082P06LogY
  have hBridge39 : (q11EdgeS002G034082P06LogY ^ 2) = N3.frac (412434247279577609529) (4746798085291753889805625) := hBridge38.trans hBridge37
  have hInt40 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (4746798085291753889805625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : (4746798085291753889805625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt43 : ((1 : Int) * 4746798085291753889805625 - (412434247279577609529 : Int) * 1) * (4746798085291753889805625 : Int) = (4746385651044474312196096 : Int) * 1 * 4746798085291753889805625 := rfl
  have hBridge44 : ((1 : Rat) - (q11EdgeS002G034082P06LogY ^ 2)) = N3.frac (4746385651044474312196096) (4746798085291753889805625) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge39).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (24923264720431296460184994665080505459993115638034483893315242468905941441517289568859437771726165761039521713762264158638703275196390776002426445484161376953125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (4746798085291753889805625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (24921099216919240303288243772383183819022423233199686797959305683728946459822199917857411769807651501191933009201932239009463797543159726080000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt48 : (4746385651044474312196096 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (99955267065879991566332141336416627947342237183448043655449597258891280026310508631926306399707531211493228583801740060992118674971867 : Int) * 4746798085291753889805625 * (24921099216919240303288243772383183819022423233199686797959305683728946459822199917857411769807651501191933009201932239009463797543159726080000000000000000000000 : Int) = (99955267065879991566332141336416627947342237183448043655449597258891280026310508631926306399707531211493228583801740060992118674971867 : Int) * 24923264720431296460184994665080505459993115638034483893315242468905941441517289568859437771726165761039521713762264158638703275196390776002426445484161376953125 * (4746385651044474312196096 : Int) := rfl
  have hBridge50 : (((-q11EdgeS002G034082P06LogY) * q11EdgeS002G034082P06LogP6) / ((1 : Rat) - (q11EdgeS002G034082P06LogY ^ 2))) = N3.frac (99955267065879991566332141336416627947342237183448043655449597258891280026310508631926306399707531211493228583801740060992118674971867) (24921099216919240303288243772383183819022423233199686797959305683728946459822199917857411769807651501191933009201932239009463797543159726080000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge32 hBridge44).trans (N3.div hInt45 hInt48 hInt46 hInt47 hInt49)
  have hInt51 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt52 : (24921099216919240303288243772383183819022423233199686797959305683728946459822199917857411769807651501191933009201932239009463797543159726080000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt53 : (12460549608459620151644121886191591909511211616599843398979652841864473229911099958928705884903825750595966504600966119504731898771579863040000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (2 : Int) * (99955267065879991566332141336416627947342237183448043655449597258891280026310508631926306399707531211493228583801740060992118674971867 : Int) * (12460549608459620151644121886191591909511211616599843398979652841864473229911099958928705884903825750595966504600966119504731898771579863040000000000000000000000 : Int) = (99955267065879991566332141336416627947342237183448043655449597258891280026310508631926306399707531211493228583801740060992118674971867 : Int) * 1 * 24921099216919240303288243772383183819022423233199686797959305683728946459822199917857411769807651501191933009201932239009463797543159726080000000000000000000000 := rfl
  have hBridge55 : ((2 : Rat) * (((-q11EdgeS002G034082P06LogY) * q11EdgeS002G034082P06LogP6) / ((1 : Rat) - (q11EdgeS002G034082P06LogY ^ 2)))) = N3.frac (99955267065879991566332141336416627947342237183448043655449597258891280026310508631926306399707531211493228583801740060992118674971867) (12460549608459620151644121886191591909511211616599843398979652841864473229911099958928705884903825750595966504600966119504731898771579863040000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge50).trans (N3.mul hInt51 hInt52 hInt53 hInt54)
  have hInt56 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge57 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt56
  have hBridge58 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge60 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge61 : (q11EdgeS002G034082P06LogK : Rat) = (1 : Rat) := by simp only [q11EdgeS002G034082P06LogK, Int.cast_ofNat, Int.cast_one]
  have hBridge62 : (q11EdgeS002G034082P06LogK : Rat) = N3.frac (1) (1) := hBridge61.trans hBridge60
  have hInt63 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt64 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt65 : (0 : Int) * 1 ≤ (1 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1 rfl
  have hBridge66 : (0 : Rat) ≤ (q11EdgeS002G034082P06LogK : Rat) := by simpa only [hBridge1, hBridge62] using N3.le hInt63 hInt64 hInt65
  have hInt67 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt68 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : ((539601575275 : Int) * 1099511627776 - (1079203150549 : Int) * 549755813888) * (1099511627776 : Int) = (1 : Int) * 549755813888 * 1099511627776 := rfl
  have hBridge71 : (q11EdgeS002G034082P06LogUp - q11EdgeS002G034082P06LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt67 hInt68 hInt69 hInt70)
  have hInt72 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt73 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (1079203150549 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (1079203150549 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : (1 : Int) * 1099511627776 * (1079203150549 : Int) = (1 : Int) * 1099511627776 * (1079203150549 : Int) := rfl
  have hBridge77 : ((q11EdgeS002G034082P06LogUp - q11EdgeS002G034082P06LogDown) / q11EdgeS002G034082P06LogDown) = N3.frac (1) (1079203150549) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge71 hBridge4).trans (N3.div hInt72 hInt75 hInt73 hInt74 hInt76)
  have hInt78 : (404291766574110794923323561513817751820884604480307469976831125805052768459367557031287554458623941400724086498993366761705875396728515625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt79 : (12460549608459620151644121886191591909511211616599843398979652841864473229911099958928705884903825750595966504600966119504731898771579863040000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt80 : (191892463970278150335319477047350515406472658895637588344286653764712887740630939367502070627518916559177884170854878240372871241082329890816000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt81 : ((-7537276586037346506215026655567549689872796135962496966789931631617558997184351283024981056690971283473825382811068276196478319925407272 : Int) * 12460549608459620151644121886191591909511211616599843398979652841864473229911099958928705884903825750595966504600966119504731898771579863040000000000000000000000 - (99955267065879991566332141336416627947342237183448043655449597258891280026310508631926306399707531211493228583801740060992118674971867 : Int) * 404291766574110794923323561513817751820884604480307469976831125805052768459367557031287554458623941400724086498993366761705875396728515625) * (191892463970278150335319477047350515406472658895637588344286653764712887740630939367502070627518916559177884170854878240372871241082329890816000000000000000000000 : Int) = (-3577482143592114359920974981326456178981121041916348668511194525976289705792334408748404864087268355345697817744235012379281827422032596641044645715236547407763 : Int) * 404291766574110794923323561513817751820884604480307469976831125805052768459367557031287554458623941400724086498993366761705875396728515625 * 12460549608459620151644121886191591909511211616599843398979652841864473229911099958928705884903825750595966504600966119504731898771579863040000000000000000000000 := rfl
  have hBridge82 : (((2 : Rat) * (q11EdgeS002G034082P06LogY * q11EdgeS002G034082P06LogH0)) - ((2 : Rat) * (((-q11EdgeS002G034082P06LogY) * q11EdgeS002G034082P06LogP6) / ((1 : Rat) - (q11EdgeS002G034082P06LogY ^ 2))))) = N3.frac (-3577482143592114359920974981326456178981121041916348668511194525976289705792334408748404864087268355345697817744235012379281827422032596641044645715236547407763) (191892463970278150335319477047350515406472658895637588344286653764712887740630939367502070627518916559177884170854878240372871241082329890816000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge27 hBridge55).trans (N3.sub hInt78 hInt79 hInt80 hInt81)
  have hInt83 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt84 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt85 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt86 : (1 : Int) * (693147180559945309417 : Int) * (1000000000000000000000 : Int) = (693147180559945309417 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge87 : ((q11EdgeS002G034082P06LogK : Rat) * L2.lo) = N3.frac (693147180559945309417) (1000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge58).trans (N3.mul hInt83 hInt84 hInt85 hInt86)
  have hInt88 : (191892463970278150335319477047350515406472658895637588344286653764712887740630939367502070627518916559177884170854878240372871241082329890816000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt90 : (191892463970278150335319477047350515406472658895637588344286653764712887740630939367502070627518916559177884170854878240372871241082329890816000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt91 : ((-3577482143592114359920974981326456178981121041916348668511194525976289705792334408748404864087268355345697817744235012379281827422032596641044645715236547407763 : Int) * 1000000000000000000000 + (693147180559945309417 : Int) * 191892463970278150335319477047350515406472658895637588344286653764712887740630939367502070627518916559177884170854878240372871241082329890816000000000000000000000) * (191892463970278150335319477047350515406472658895637588344286653764712887740630939367502070627518916559177884170854878240372871241082329890816000000000000000000000 : Int) = (129432238228107074473249698114184186925387270128028518504200455559608095007708278476681816422477612266218022801399927372371257311546732403548319665848996399206509 : Int) * 191892463970278150335319477047350515406472658895637588344286653764712887740630939367502070627518916559177884170854878240372871241082329890816000000000000000000000 * 1000000000000000000000 := rfl
  have hBridge92 : ((((2 : Rat) * (q11EdgeS002G034082P06LogY * q11EdgeS002G034082P06LogH0)) - ((2 : Rat) * (((-q11EdgeS002G034082P06LogY) * q11EdgeS002G034082P06LogP6) / ((1 : Rat) - (q11EdgeS002G034082P06LogY ^ 2))))) + ((q11EdgeS002G034082P06LogK : Rat) * L2.lo)) = N3.frac (129432238228107074473249698114184186925387270128028518504200455559608095007708278476681816422477612266218022801399927372371257311546732403548319665848996399206509) (191892463970278150335319477047350515406472658895637588344286653764712887740630939367502070627518916559177884170854878240372871241082329890816000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge82 hBridge87).trans (N3.add hInt88 hInt89 hInt90 hInt91)
  have hInt93 : (404291766574110794923323561513817751820884604480307469976831125805052768459367557031287554458623941400724086498993366761705875396728515625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (12460549608459620151644121886191591909511211616599843398979652841864473229911099958928705884903825750595966504600966119504731898771579863040000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt95 : (959462319851390751676597385236752577032363294478187941721433268823564438703154696837510353137594582795889420854274391201864356205411649454080000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt96 : ((-7537276586037346506215026655567549689872796135962496966789931631617558997184351283024981056690971283473825382811068276196478319925407272 : Int) * 12460549608459620151644121886191591909511211616599843398979652841864473229911099958928705884903825750595966504600966119504731898771579863040000000000000000000000 + (99955267065879991566332141336416627947342237183448043655449597258891280026310508631926306399707531211493228583801740060992118674971867 : Int) * 404291766574110794923323561513817751820884604480307469976831125805052768459367557031287554458623941400724086498993366761705875396728515625) * (959462319851390751676597385236752577032363294478187941721433268823564438703154696837510353137594582795889420854274391201864356205411649454080000000000000000000000 : Int) = (-17887410717960571799604859513521152749386903994431977534395268739176922277962949104504046451179217724910159772069989506936602567152961077737253835789906791371297 : Int) * 404291766574110794923323561513817751820884604480307469976831125805052768459367557031287554458623941400724086498993366761705875396728515625 * 12460549608459620151644121886191591909511211616599843398979652841864473229911099958928705884903825750595966504600966119504731898771579863040000000000000000000000 := rfl
  have hBridge97 : (((2 : Rat) * (q11EdgeS002G034082P06LogY * q11EdgeS002G034082P06LogH0)) + ((2 : Rat) * (((-q11EdgeS002G034082P06LogY) * q11EdgeS002G034082P06LogP6) / ((1 : Rat) - (q11EdgeS002G034082P06LogY ^ 2))))) = N3.frac (-17887410717960571799604859513521152749386903994431977534395268739176922277962949104504046451179217724910159772069989506936602567152961077737253835789906791371297) (959462319851390751676597385236752577032363294478187941721433268823564438703154696837510353137594582795889420854274391201864356205411649454080000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge27 hBridge55).trans (N3.add hInt93 hInt94 hInt95 hInt96)
  have hInt98 : (959462319851390751676597385236752577032363294478187941721433268823564438703154696837510353137594582795889420854274391201864356205411649454080000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (1079203150549 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt100 : (959462319851390751676597385236752577032363294478187941721433268823564438703154696837510353137594582795889420854274391201864356205411649454080000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt101 : ((-17887410717960571799604859513521152749386903994431977534395268739176922277962949104504046451179217724910159772069989506936602567152961077737253835789906791371297 : Int) * 1079203150549 + (1 : Int) * 959462319851390751676597385236752577032363294478187941721433268823564438703154696837510353137594582795889420854274391201864356205411649454080000000000000000000000) * (959462319851390751676597385236752577032363294478187941721433268823564438703154696837510353137594582795889420854274391201864356205411649454080000000000000000000000 : Int) = (-17887410717071524802880189139389319136930921148390406295466467121474526597682596688715377542485306738582296059568879551233484923805781475817253835789906791371297 : Int) * 959462319851390751676597385236752577032363294478187941721433268823564438703154696837510353137594582795889420854274391201864356205411649454080000000000000000000000 * 1079203150549 := rfl
  have hBridge102 : ((((2 : Rat) * (q11EdgeS002G034082P06LogY * q11EdgeS002G034082P06LogH0)) + ((2 : Rat) * (((-q11EdgeS002G034082P06LogY) * q11EdgeS002G034082P06LogP6) / ((1 : Rat) - (q11EdgeS002G034082P06LogY ^ 2))))) + ((q11EdgeS002G034082P06LogUp - q11EdgeS002G034082P06LogDown) / q11EdgeS002G034082P06LogDown)) = N3.frac (-17887410717071524802880189139389319136930921148390406295466467121474526597682596688715377542485306738582296059568879551233484923805781475817253835789906791371297) (959462319851390751676597385236752577032363294478187941721433268823564438703154696837510353137594582795889420854274391201864356205411649454080000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge97 hBridge77).trans (N3.add hInt98 hInt99 hInt100 hInt101)
  have hInt103 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt105 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt106 : (1 : Int) * (693147180559945309418 : Int) * (500000000000000000000 : Int) = (346573590279972654709 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge107 : ((q11EdgeS002G034082P06LogK : Rat) * L2.hi) = N3.frac (346573590279972654709) (500000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge59).trans (N3.mul hInt103 hInt104 hInt105 hInt106)
  have hInt108 : (959462319851390751676597385236752577032363294478187941721433268823564438703154696837510353137594582795889420854274391201864356205411649454080000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt110 : (959462319851390751676597385236752577032363294478187941721433268823564438703154696837510353137594582795889420854274391201864356205411649454080000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt111 : ((-17887410717071524802880189139389319136930921148390406295466467121474526597682596688715377542485306738582296059568879551233484923805781475817253835789906791371297 : Int) * 500000000000000000000 + (346573590279972654709 : Int) * 959462319851390751676597385236752577032363294478187941721433268823564438703154696837510353137594582795889420854274391201864356205411649454080000000000000000000000) * (959462319851390751676597385236752577032363294478187941721433268823564438703154696837510353137594582795889420854274391201864356205411649454080000000000000000000000 : Int) = (647161191141424419363932638658015287136587632086570682145124146600925584911541901007259293329042251066073817389289526955315100191892317916331432078236669591154143 : Int) * 959462319851390751676597385236752577032363294478187941721433268823564438703154696837510353137594582795889420854274391201864356205411649454080000000000000000000000 * 500000000000000000000 := rfl
  have hBridge112 : (((((2 : Rat) * (q11EdgeS002G034082P06LogY * q11EdgeS002G034082P06LogH0)) + ((2 : Rat) * (((-q11EdgeS002G034082P06LogY) * q11EdgeS002G034082P06LogP6) / ((1 : Rat) - (q11EdgeS002G034082P06LogY ^ 2))))) + ((q11EdgeS002G034082P06LogUp - q11EdgeS002G034082P06LogDown) / q11EdgeS002G034082P06LogDown)) + ((q11EdgeS002G034082P06LogK : Rat) * L2.hi)) = N3.frac (647161191141424419363932638658015287136587632086570682145124146600925584911541901007259293329042251066073817389289526955315100191892317916331432078236669591154143) (959462319851390751676597385236752577032363294478187941721433268823564438703154696837510353137594582795889420854274391201864356205411649454080000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge102 hBridge107).trans (N3.add hInt108 hInt109 hInt110 hInt111)
  have hInt113 : 0 < (191892463970278150335319477047350515406472658895637588344286653764712887740630939367502070627518916559177884170854878240372871241082329890816000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt114 : (741625012240 : Int) * 191892463970278150335319477047350515406472658895637588344286653764712887740630939367502070627518916559177884170854878240372871241082329890816000000000000000000000 ≤ (129432238228107074473249698114184186925387270128028518504200455559608095007708278476681816422477612266218022801399927372371257311546732403548319665848996399206509 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 155731210668166072475527832716019808955084963867508653421608087820622181500708646539707403715325473127966390483859319282862409195164010479382427907511425364393984 rfl
  have hInt115 : (129432238228107074473249698114184186925387270128028518504200455559608095007708278476681816422477612266218022801399927372371257311546732403548319665848996399206509 : Int) * 1099511627776 < ((741625012240 : Int)+1) * 191892463970278150335319477047350515406472658895637588344286653764712887740630939367502070627518916559177884170854878240372871241082329890816000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 36161253302112077859791644331330706451387695028128934922678565944090706239922292827794666912193443431211493686995558957510462045918319411433572092488574635606015 rfl
  have hBridge116 : (rdn ((((2 : Rat) * (q11EdgeS002G034082P06LogY * q11EdgeS002G034082P06LogH0)) - ((2 : Rat) * (((-q11EdgeS002G034082P06LogY) * q11EdgeS002G034082P06LogP6) / ((1 : Rat) - (q11EdgeS002G034082P06LogY ^ 2))))) + ((q11EdgeS002G034082P06LogK : Rat) * L2.lo))) = N3.frac (741625012240) 1099511627776 := root129_rdn_cert (741625012240 : Int) hInt113 hBridge92 hInt114 hInt115
  have hInt117 : 0 < (959462319851390751676597385236752577032363294478187941721433268823564438703154696837510353137594582795889420854274391201864356205411649454080000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt118 : ((741625012242 : Int)-1) * 959462319851390751676597385236752577032363294478187941721433268823564438703154696837510353137594582795889420854274391201864356205411649454080000000000000000000000 < (647161191141424419363932638658015287136587632086570682145124146600925584911541901007259293329042251066073817389289526955315100191892317916331432078236669591154143 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 796711245082502976253989924326777681029518088407607287445926811854944339085859967085888221441314541538256398532059154120053593069180491261903165942972180456275967 rfl
  have hInt119 : (647161191141424419363932638658015287136587632086570682145124146600925584911541901007259293329042251066073817389289526955315100191892317916331432078236669591154143 : Int) * 1099511627776 ≤ (741625012242 : Int) * 959462319851390751676597385236752577032363294478187941721433268823564438703154696837510353137594582795889420854274391201864356205411649454080000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 162751074768887775422607460909974896002845206070580654275506456968620099617294729751622131696280041257633022322215237081810763136231158192176834057027819543724032 rfl
  have hBridge120 : (rup (((((2 : Rat) * (q11EdgeS002G034082P06LogY * q11EdgeS002G034082P06LogH0)) + ((2 : Rat) * (((-q11EdgeS002G034082P06LogY) * q11EdgeS002G034082P06LogP6) / ((1 : Rat) - (q11EdgeS002G034082P06LogY ^ 2))))) + ((q11EdgeS002G034082P06LogUp - q11EdgeS002G034082P06LogDown) / q11EdgeS002G034082P06LogDown)) + ((q11EdgeS002G034082P06LogK : Rat) * L2.hi))) = N3.frac (741625012242) 1099511627776 := root129_rup_cert (741625012242 : Int) hInt117 hBridge112 hInt118 hInt119
  have hBridge121 : q11EdgeS002G034082P06LogPositive.lo = N3.frac (46351563265) (68719476736) := rfl
  have hBridge122 : q11EdgeS002G034082P06LogPositive.hi = N3.frac (370812506121) (549755813888) := rfl
  have hInt123 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt124 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt125 : (741625012240 : Int) * 68719476736 = (46351563265 : Int) * 1099511627776 := rfl
  have hBridge126 : (rdn ((((2 : Rat) * (q11EdgeS002G034082P06LogY * q11EdgeS002G034082P06LogH0)) - ((2 : Rat) * (((-q11EdgeS002G034082P06LogY) * q11EdgeS002G034082P06LogP6) / ((1 : Rat) - (q11EdgeS002G034082P06LogY ^ 2))))) + ((q11EdgeS002G034082P06LogK : Rat) * L2.lo))) = q11EdgeS002G034082P06LogPositive.lo := by simpa only [hBridge116, hBridge121] using N3.eq hInt123 hInt124 hInt125
  have hInt127 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt128 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt129 : (741625012242 : Int) * 549755813888 = (370812506121 : Int) * 1099511627776 := rfl
  have hBridge130 : (rup (((((2 : Rat) * (q11EdgeS002G034082P06LogY * q11EdgeS002G034082P06LogH0)) + ((2 : Rat) * (((-q11EdgeS002G034082P06LogY) * q11EdgeS002G034082P06LogP6) / ((1 : Rat) - (q11EdgeS002G034082P06LogY ^ 2))))) + ((q11EdgeS002G034082P06LogUp - q11EdgeS002G034082P06LogDown) / q11EdgeS002G034082P06LogDown)) + ((q11EdgeS002G034082P06LogK : Rat) * L2.hi))) = q11EdgeS002G034082P06LogPositive.hi := by simpa only [hBridge120, hBridge122] using N3.eq hInt127 hInt128 hInt129
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge66, abs_of_neg hBridge16]
  exact ⟨hBridge126, hBridge130⟩
def q11EdgeS002G034082P06LogValue : QI := ⟨((46351563265 : Rat) / 68719476736), ((370812506121 : Rat) / 549755813888)⟩
theorem q11EdgeS002G034082P06LogValue_exact : logI q11EdgeS002G034082P06LogArgument = q11EdgeS002G034082P06LogValue := by
  refine q11LogI082_exact q11EdgeS002G034082P06LogArgument q11EdgeS002G034082P06LogK q11EdgeS002G034082P06LogPositive q11EdgeS002G034082P06LogValue q11EdgeS002G034082P06LogK_exact q11EdgeS002G034082P06LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G034082P06LogArgument = N3.frac (194688801112214992526880043221878440425921) (99176230402757532787585873131798025000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (99176230402757532787585873131798025000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 99176230402757532787585873131798024999999 rfl
  have hInt7 : (0 : Int) * 99176230402757532787585873131798025000000 < (194688801112214992526880043221878440425921 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 194688801112214992526880043221878440425920 rfl
  have hBridge8 : (0 : Rat) < q11EdgeS002G034082P06LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS002G034082P06LogPositive.lo = N3.frac (46351563265) (68719476736) := rfl
  have hBridge10 : q11EdgeS002G034082P06LogPositive.hi = N3.frac (370812506121) (549755813888) := rfl
  have hBridge11 : q11EdgeS002G034082P06LogValue.lo = N3.frac (46351563265) (68719476736) := rfl
  have hBridge12 : q11EdgeS002G034082P06LogValue.hi = N3.frac (370812506121) (549755813888) := rfl
  have hInt13 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (46351563265 : Int) * 68719476736 = (46351563265 : Int) * 68719476736 := rfl
  have hBridge16 : q11EdgeS002G034082P06LogPositive.lo = q11EdgeS002G034082P06LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (370812506121 : Int) * 549755813888 = (370812506121 : Int) * 549755813888 := rfl
  have hBridge20 : q11EdgeS002G034082P06LogPositive.hi = q11EdgeS002G034082P06LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS002G034082P06AtanMagnitude : Rat := ((145571183431302733387 : Rat) / 21002846637500000000)
def q11EdgeS002G034082P06AtanReduced : Rat := ((21002846637500000000 : Rat) / 145571183431302733387)
def q11EdgeS002G034082P06AtanRatio : Rat := ((-61559796881302733387 : Rat) / 603287580362710933548)
def q11EdgeS002G034082P06AtanDown : Rat := ((-56097385955 : Rat) / 549755813888)
def q11EdgeS002G034082P06AtanUp : Rat := ((-112194771909 : Rat) / 1099511627776)
def q11EdgeS002G034082P06AtanIndex : Nat := 1
theorem q11EdgeS002G034082P06AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS002G034082P06AtanArgument = q11EdgeS002G034082P06AtanMagnitude := by
  have hBridge1 : q11EdgeS002G034082P06AtanArgument = N3.frac (145571183431302733387) (21002846637500000000) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (21002846637500000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 21002846637499999999 rfl
  have hInt5 : (0 : Int) * 21002846637500000000 ≤ (145571183431302733387 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 145571183431302733387 rfl
  have hBridge6 : (0 : Rat) ≤ q11EdgeS002G034082P06AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS002G034082P06AtanMagnitude = N3.frac (145571183431302733387) (21002846637500000000) := rfl
  have hInt8 : (21002846637500000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (21002846637500000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (145571183431302733387 : Int) * 21002846637500000000 = (145571183431302733387 : Int) * 21002846637500000000 := rfl
  have hBridge11 : q11EdgeS002G034082P06AtanArgument = q11EdgeS002G034082P06AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS002G034082P06AtanReduced_exact : q11AtanPArg082 q11EdgeS002G034082P06AtanMagnitude = q11EdgeS002G034082P06AtanReduced := by
  have hBridge1 : q11EdgeS002G034082P06AtanMagnitude = N3.frac (145571183431302733387) (21002846637500000000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (21002846637500000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 21002846637499999999 rfl
  have hInt5 : (1 : Int) * 21002846637500000000 < (145571183431302733387 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 124568336793802733386 rfl
  have hBridge6 : (1 : Rat) < q11EdgeS002G034082P06AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (21002846637500000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (145571183431302733387 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (145571183431302733387 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) * 21002846637500000000 * (145571183431302733387 : Int) = (21002846637500000000 : Int) * 1 * (145571183431302733387 : Int) := rfl
  have hBridge12 : ((1 : Rat) / q11EdgeS002G034082P06AtanMagnitude) = N3.frac (21002846637500000000) (145571183431302733387) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS002G034082P06AtanReduced = N3.frac (21002846637500000000) (145571183431302733387) := rfl
  have hInt14 : (145571183431302733387 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (145571183431302733387 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (21002846637500000000 : Int) * 145571183431302733387 = (21002846637500000000 : Int) * 145571183431302733387 := rfl
  have hBridge17 : ((1 : Rat) / q11EdgeS002G034082P06AtanMagnitude) = q11EdgeS002G034082P06AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS002G034082P06AtanIndex_exact : atIdx q11EdgeS002G034082P06AtanReduced = q11EdgeS002G034082P06AtanIndex := by
  have hBridge1 : q11EdgeS002G034082P06AtanReduced = N3.frac (21002846637500000000) (145571183431302733387) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt11 : 0 < (145571183431302733387 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 145571183431302733386 rfl
  have hInt12 : (1 : Int) * 145571183431302733387 ≤ (21002846637500000000 : Int) * 8 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 22451589668697266613 rfl
  have hBridge13 : ((1 : Rat) / (8 : Rat)) ≤ q11EdgeS002G034082P06AtanReduced := by simpa only [hBridge9, hBridge1] using N3.le hInt10 hInt11 hInt12
  have hBridge14 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hBridge15 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (3 : Int) * 1 * (8 : Int) = (3 : Int) * 1 * (8 : Int) := rfl
  have hBridge21 : ((3 : Rat) / (8 : Rat)) = N3.frac (3) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge14 hBridge15).trans (N3.div hInt16 hInt19 hInt17 hInt18 hInt20)
  have hInt22 : 0 < (145571183431302733387 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 145571183431302733386 rfl
  have hInt23 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt24 : (21002846637500000000 : Int) * 8 < (3 : Int) * 145571183431302733387 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 268690777193908200160 rfl
  have hBridge25 : q11EdgeS002G034082P06AtanReduced < ((3 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge21] using N3.lt hInt22 hInt23 hInt24
  simp only [atIdx, if_neg (not_lt_of_ge hBridge13), if_pos hBridge25, q11EdgeS002G034082P06AtanIndex]
theorem q11EdgeS002G034082P06AtanRatio_exact : (q11EdgeS002G034082P06AtanReduced - (q11EdgeS002G034082P06AtanIndex : Rat) / 4) / (1 + q11EdgeS002G034082P06AtanReduced * ((q11EdgeS002G034082P06AtanIndex : Rat) / 4)) = q11EdgeS002G034082P06AtanRatio := by
  have hBridge1 : q11EdgeS002G034082P06AtanReduced = N3.frac (21002846637500000000) (145571183431302733387) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (q11EdgeS002G034082P06AtanIndex : Rat) = (1 : Rat) := by simp only [q11EdgeS002G034082P06AtanIndex, Nat.cast_one]
  have hBridge4 : (q11EdgeS002G034082P06AtanIndex : Rat) = N3.frac (1) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) * 1 * (4 : Int) = (1 : Int) * 1 * (4 : Int) := rfl
  have hBridge11 : ((q11EdgeS002G034082P06AtanIndex : Rat) / (4 : Rat)) = N3.frac (1) (4) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (145571183431302733387 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (582284733725210933548 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : ((21002846637500000000 : Int) * 4 - (1 : Int) * 145571183431302733387) * (582284733725210933548 : Int) = (-61559796881302733387 : Int) * 145571183431302733387 * 4 := rfl
  have hBridge16 : (q11EdgeS002G034082P06AtanReduced - ((q11EdgeS002G034082P06AtanIndex : Rat) / (4 : Rat))) = N3.frac (-61559796881302733387) (582284733725210933548) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (145571183431302733387 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (145571183431302733387 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (21002846637500000000 : Int) * (1 : Int) * (145571183431302733387 : Int) = (5250711659375000000 : Int) * 145571183431302733387 * 4 := rfl
  have hBridge22 : (q11EdgeS002G034082P06AtanReduced * ((q11EdgeS002G034082P06AtanIndex : Rat) / (4 : Rat))) = N3.frac (5250711659375000000) (145571183431302733387) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (145571183431302733387 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (145571183431302733387 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : ((1 : Int) * 145571183431302733387 + (5250711659375000000 : Int) * 1) * (145571183431302733387 : Int) = (150821895090677733387 : Int) * 1 * 145571183431302733387 := rfl
  have hBridge27 : ((1 : Rat) + (q11EdgeS002G034082P06AtanReduced * ((q11EdgeS002G034082P06AtanIndex : Rat) / (4 : Rat)))) = N3.frac (150821895090677733387) (145571183431302733387) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (582284733725210933548 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (145571183431302733387 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (603287580362710933548 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (150821895090677733387 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (-61559796881302733387 : Int) * 145571183431302733387 * (603287580362710933548 : Int) = (-61559796881302733387 : Int) * 582284733725210933548 * (150821895090677733387 : Int) := rfl
  have hBridge33 : ((q11EdgeS002G034082P06AtanReduced - ((q11EdgeS002G034082P06AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS002G034082P06AtanReduced * ((q11EdgeS002G034082P06AtanIndex : Rat) / (4 : Rat))))) = N3.frac (-61559796881302733387) (603287580362710933548) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS002G034082P06AtanRatio = N3.frac (-61559796881302733387) (603287580362710933548) := rfl
  have hInt35 : (603287580362710933548 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (603287580362710933548 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (-61559796881302733387 : Int) * 603287580362710933548 = (-61559796881302733387 : Int) * 603287580362710933548 := rfl
  have hBridge38 : ((q11EdgeS002G034082P06AtanReduced - ((q11EdgeS002G034082P06AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS002G034082P06AtanReduced * ((q11EdgeS002G034082P06AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS002G034082P06AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS002G034082P06AtanDown_exact : rdn q11EdgeS002G034082P06AtanRatio = q11EdgeS002G034082P06AtanDown := by
  have hBridge1 : q11EdgeS002G034082P06AtanRatio = N3.frac (-61559796881302733387) (603287580362710933548) := rfl
  have hInt2 : 0 < (603287580362710933548 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : (-112194771910 : Int) * 603287580362710933548 ≤ (-61559796881302733387 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 409051612902515279368 rfl
  have hInt4 : (-61559796881302733387 : Int) * 1099511627776 < ((-112194771910 : Int)+1) * 603287580362710933548 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 194235967460195654179 rfl
  have hBridge5 : (rdn q11EdgeS002G034082P06AtanRatio) = N3.frac (-112194771910) 1099511627776 := root129_rdn_cert (-112194771910 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS002G034082P06AtanDown = N3.frac (-56097385955) (549755813888) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (-112194771910 : Int) * 549755813888 = (-56097385955 : Int) * 1099511627776 := rfl
  have hBridge10 : (rdn q11EdgeS002G034082P06AtanRatio) = q11EdgeS002G034082P06AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS002G034082P06AtanUp_exact : rup q11EdgeS002G034082P06AtanRatio = q11EdgeS002G034082P06AtanUp := by
  have hBridge1 : q11EdgeS002G034082P06AtanRatio = N3.frac (-61559796881302733387) (603287580362710933548) := rfl
  have hInt2 : 0 < (603287580362710933548 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : ((-112194771909 : Int)-1) * 603287580362710933548 < (-61559796881302733387 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 409051612902515279367 rfl
  have hInt4 : (-61559796881302733387 : Int) * 1099511627776 ≤ (-112194771909 : Int) * 603287580362710933548 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 194235967460195654180 rfl
  have hBridge5 : (rup q11EdgeS002G034082P06AtanRatio) = N3.frac (-112194771909) 1099511627776 := root129_rup_cert (-112194771909 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS002G034082P06AtanUp = N3.frac (-112194771909) (1099511627776) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (-112194771909 : Int) * 1099511627776 = (-112194771909 : Int) * 1099511627776 := rfl
  have hBridge10 : (rup q11EdgeS002G034082P06AtanRatio) = q11EdgeS002G034082P06AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS002G034082P06AtanH0 : Rat := ((1741530041594500078944091565015985041148520591044678257928302662191899454560303040216105315734410915810815889604172556457 : Rat) / (693 * 2 ^ 390))
def q11EdgeS002G034082P06AtanH1 : Rat := ((1915442250806385319000465795339164751222949778356121050958926657241533325756497657951934824012191 : Rat) / (693 * 2 ^ 312))
def q11EdgeS002G034082P06AtanH2 : Rat := ((18990494880519383705138629828798800438046531393820897851299254200784328637 : Rat) / (3465 * 2 ^ 234))
def q11EdgeS002G034082P06AtanH3 : Rat := ((8970430789692824221285284204811610692145075945839 : Rat) / (693 * 2 ^ 156))
def q11EdgeS002G034082P06AtanH4 : Rat := ((3296223753541372149083759 : Rat) / (99 * 2 ^ 78))
def q11EdgeS002G034082P06AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS002G034082P06AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS002G034082P06AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS002G034082P06AtanP1 : Rat := ((3146916710984231262025 : Rat) / (1 * 2 ^ 78))
def q11EdgeS002G034082P06AtanP2 : Rat := ((9903084785871811710910433052647324207100625 : Rat) / (1 * 2 ^ 156))
def q11EdgeS002G034082P06AtanP3 : Rat := ((31164183002953701827776921216814724269258806635537730609916265625 : Rat) / (1 * 2 ^ 234))
def q11EdgeS002G034082P06AtanP4 : Rat := ((98071088276165746805163911782146217146367632634167555458064732808813452845668875390625 : Rat) / (1 * 2 ^ 312))
def q11EdgeS002G034082P06AtanP5 : Rat := ((308621546560675714333015222982324899081520357104652306422973920181540518969395322830756094624727308603515625 : Rat) / (1 * 2 ^ 390))
def q11EdgeS002G034082P06AtanP6 : Rat := ((971206302241588408585273266442206213608130483669383106251337571863006727600801362105872267049742913135185762776913573945556640625 : Rat) / (1 * 2 ^ 468))
theorem q11EdgeS002G034082P06AtanH6_exact : hsum (-q11EdgeS002G034082P06AtanDown ^ 2) 6 0 = q11EdgeS002G034082P06AtanH6 := by
  have hBridge1 : q11EdgeS002G034082P06AtanDown = N3.frac (-56097385955) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-56097385955 : Int) * (-56097385955 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (3146916710984231262025 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS002G034082P06AtanDown * q11EdgeS002G034082P06AtanDown) = N3.frac (3146916710984231262025) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G034082P06AtanDown ^ 2) = (q11EdgeS002G034082P06AtanDown * q11EdgeS002G034082P06AtanDown) := pow_two q11EdgeS002G034082P06AtanDown
  have hBridge8 : (q11EdgeS002G034082P06AtanDown ^ 2) = N3.frac (3146916710984231262025) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G034082P06AtanDown ^ 2)) = N3.frac (-3146916710984231262025) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (3146916710984231262025) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G034082P06AtanH6 = N3.frac (0) (1) := rfl
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge15 : (0 : Rat) = q11EdgeS002G034082P06AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS002G034082P06AtanH5_exact : hsum (-q11EdgeS002G034082P06AtanDown ^ 2) 5 1 = q11EdgeS002G034082P06AtanH5 := by
  have hBridge1 : q11EdgeS002G034082P06AtanDown = N3.frac (-56097385955) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-56097385955 : Int) * (-56097385955 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (3146916710984231262025 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS002G034082P06AtanDown * q11EdgeS002G034082P06AtanDown) = N3.frac (3146916710984231262025) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G034082P06AtanDown ^ 2) = (q11EdgeS002G034082P06AtanDown * q11EdgeS002G034082P06AtanDown) := pow_two q11EdgeS002G034082P06AtanDown
  have hBridge8 : (q11EdgeS002G034082P06AtanDown ^ 2) = N3.frac (3146916710984231262025) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G034082P06AtanDown ^ 2)) = N3.frac (-3146916710984231262025) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (3146916710984231262025) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G034082P06AtanH5 = N3.frac (1) (11) := rfl
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G034082P06AtanH6 = N3.frac (0) (1) := rfl
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (-3146916710984231262025 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS002G034082P06AtanDown ^ 2)) * q11EdgeS002G034082P06AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS002G034082P06AtanDown ^ 2)) * q11EdgeS002G034082P06AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS002G034082P06AtanDown ^ 2)) * q11EdgeS002G034082P06AtanH6)) = q11EdgeS002G034082P06AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G034082P06AtanDown ^ 2) 5 0 q11EdgeS002G034082P06AtanH6 q11EdgeS002G034082P06AtanH5 q11EdgeS002G034082P06AtanH6_exact hBridge33
private theorem root158SharedFracBridge_dc6a5f587175bf7c : q11EdgeS002G034082P06AtanH4 = N3.frac (3296223753541372149083759) (((99 * 2 ^ 78 : Nat) : Int)) := by simp only [q11EdgeS002G034082P06AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G034082P06AtanH4_exact : hsum (-q11EdgeS002G034082P06AtanDown ^ 2) 4 2 = q11EdgeS002G034082P06AtanH4 := by
  have hBridge1 : q11EdgeS002G034082P06AtanDown = N3.frac (-56097385955) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-56097385955 : Int) * (-56097385955 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (3146916710984231262025 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS002G034082P06AtanDown * q11EdgeS002G034082P06AtanDown) = N3.frac (3146916710984231262025) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G034082P06AtanDown ^ 2) = (q11EdgeS002G034082P06AtanDown * q11EdgeS002G034082P06AtanDown) := pow_two q11EdgeS002G034082P06AtanDown
  have hBridge8 : (q11EdgeS002G034082P06AtanDown ^ 2) = N3.frac (3146916710984231262025) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G034082P06AtanDown ^ 2)) = N3.frac (-3146916710984231262025) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (3146916710984231262025) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G034082P06AtanH4 = N3.frac (3296223753541372149083759) (((99 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_dc6a5f587175bf7c
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G034082P06AtanH5 = N3.frac (1) (11) := rfl
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (((11 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-3146916710984231262025 : Int) * (1 : Int) * (((11 * 2 ^ 78 : Nat) : Int) : Int) = (-3146916710984231262025 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS002G034082P06AtanDown ^ 2)) * q11EdgeS002G034082P06AtanH5) = N3.frac (-3146916710984231262025) (((11 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 78 : Nat) : Int) + (-3146916710984231262025 : Int) * 9) * (((99 * 2 ^ 78 : Nat) : Int) : Int) = (3296223753541372149083759 : Int) * 9 * ((11 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS002G034082P06AtanDown ^ 2)) * q11EdgeS002G034082P06AtanH5)) = N3.frac (3296223753541372149083759) (((99 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (3296223753541372149083759 : Int) * ((99 * 2 ^ 78 : Nat) : Int) = (3296223753541372149083759 : Int) * ((99 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS002G034082P06AtanDown ^ 2)) * q11EdgeS002G034082P06AtanH5)) = q11EdgeS002G034082P06AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G034082P06AtanDown ^ 2) 4 1 q11EdgeS002G034082P06AtanH5 q11EdgeS002G034082P06AtanH4 q11EdgeS002G034082P06AtanH5_exact hBridge33
private theorem root158SharedFracBridge_90b2756d5141f3f7 : q11EdgeS002G034082P06AtanH3 = N3.frac (8970430789692824221285284204811610692145075945839) (((693 * 2 ^ 156 : Nat) : Int)) := by simp only [q11EdgeS002G034082P06AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G034082P06AtanH3_exact : hsum (-q11EdgeS002G034082P06AtanDown ^ 2) 3 3 = q11EdgeS002G034082P06AtanH3 := by
  have hBridge1 : q11EdgeS002G034082P06AtanDown = N3.frac (-56097385955) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-56097385955 : Int) * (-56097385955 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (3146916710984231262025 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS002G034082P06AtanDown * q11EdgeS002G034082P06AtanDown) = N3.frac (3146916710984231262025) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G034082P06AtanDown ^ 2) = (q11EdgeS002G034082P06AtanDown * q11EdgeS002G034082P06AtanDown) := pow_two q11EdgeS002G034082P06AtanDown
  have hBridge8 : (q11EdgeS002G034082P06AtanDown ^ 2) = N3.frac (3146916710984231262025) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G034082P06AtanDown ^ 2)) = N3.frac (-3146916710984231262025) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (3146916710984231262025) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G034082P06AtanH3 = N3.frac (8970430789692824221285284204811610692145075945839) (((693 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_90b2756d5141f3f7
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G034082P06AtanH4 = N3.frac (3296223753541372149083759) (((99 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_dc6a5f587175bf7c
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((99 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt23 : (-3146916710984231262025 : Int) * (3296223753541372149083759 : Int) * (((99 * 2 ^ 156 : Nat) : Int) : Int) = (-10372941613162512157145099660055784568000951975 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((99 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS002G034082P06AtanDown ^ 2)) * q11EdgeS002G034082P06AtanH4) = N3.frac (-10372941613162512157145099660055784568000951975) (((99 * 2 ^ 156 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((99 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt27 : (((693 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt28 : ((1 : Int) * ((99 * 2 ^ 156 : Nat) : Int) + (-10372941613162512157145099660055784568000951975 : Int) * 7) * (((693 * 2 ^ 156 : Nat) : Int) : Int) = (8970430789692824221285284204811610692145075945839 : Int) * 7 * ((99 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS002G034082P06AtanDown ^ 2)) * q11EdgeS002G034082P06AtanH4)) = N3.frac (8970430789692824221285284204811610692145075945839) (((693 * 2 ^ 156 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((693 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt31 : (((693 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt32 : (8970430789692824221285284204811610692145075945839 : Int) * ((693 * 2 ^ 156 : Nat) : Int) = (8970430789692824221285284204811610692145075945839 : Int) * ((693 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS002G034082P06AtanDown ^ 2)) * q11EdgeS002G034082P06AtanH4)) = q11EdgeS002G034082P06AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G034082P06AtanDown ^ 2) 3 2 q11EdgeS002G034082P06AtanH4 q11EdgeS002G034082P06AtanH3 q11EdgeS002G034082P06AtanH4_exact hBridge33
private theorem root158SharedFracBridge_1e261578719d5ccd : q11EdgeS002G034082P06AtanH2 = N3.frac (18990494880519383705138629828798800438046531393820897851299254200784328637) (((3465 * 2 ^ 234 : Nat) : Int)) := by simp only [q11EdgeS002G034082P06AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G034082P06AtanH2_exact : hsum (-q11EdgeS002G034082P06AtanDown ^ 2) 2 4 = q11EdgeS002G034082P06AtanH2 := by
  have hBridge1 : q11EdgeS002G034082P06AtanDown = N3.frac (-56097385955) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-56097385955 : Int) * (-56097385955 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (3146916710984231262025 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS002G034082P06AtanDown * q11EdgeS002G034082P06AtanDown) = N3.frac (3146916710984231262025) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G034082P06AtanDown ^ 2) = (q11EdgeS002G034082P06AtanDown * q11EdgeS002G034082P06AtanDown) := pow_two q11EdgeS002G034082P06AtanDown
  have hBridge8 : (q11EdgeS002G034082P06AtanDown ^ 2) = N3.frac (3146916710984231262025) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G034082P06AtanDown ^ 2)) = N3.frac (-3146916710984231262025) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (3146916710984231262025) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G034082P06AtanH2 = N3.frac (18990494880519383705138629828798800438046531393820897851299254200784328637) (((3465 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_1e261578719d5ccd
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G034082P06AtanH3 = N3.frac (8970430789692824221285284204811610692145075945839) (((693 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_90b2756d5141f3f7
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((693 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt22 : (((693 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt23 : (-3146916710984231262025 : Int) * (8970430789692824221285284204811610692145075945839 : Int) * (((693 * 2 ^ 234 : Nat) : Int) : Int) = (-28229198556811822726102684286622823229588535407082735922252589517463975 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((693 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS002G034082P06AtanDown ^ 2)) * q11EdgeS002G034082P06AtanH3) = N3.frac (-28229198556811822726102684286622823229588535407082735922252589517463975) (((693 * 2 ^ 234 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((693 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt27 : (((3465 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((693 * 2 ^ 234 : Nat) : Int) + (-28229198556811822726102684286622823229588535407082735922252589517463975 : Int) * 5) * (((3465 * 2 ^ 234 : Nat) : Int) : Int) = (18990494880519383705138629828798800438046531393820897851299254200784328637 : Int) * 5 * ((693 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS002G034082P06AtanDown ^ 2)) * q11EdgeS002G034082P06AtanH3)) = N3.frac (18990494880519383705138629828798800438046531393820897851299254200784328637) (((3465 * 2 ^ 234 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (18990494880519383705138629828798800438046531393820897851299254200784328637 : Int) * ((3465 * 2 ^ 234 : Nat) : Int) = (18990494880519383705138629828798800438046531393820897851299254200784328637 : Int) * ((3465 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS002G034082P06AtanDown ^ 2)) * q11EdgeS002G034082P06AtanH3)) = q11EdgeS002G034082P06AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G034082P06AtanDown ^ 2) 2 3 q11EdgeS002G034082P06AtanH3 q11EdgeS002G034082P06AtanH2 q11EdgeS002G034082P06AtanH3_exact hBridge33
private theorem root158SharedFracBridge_bcbe3690880dd2c1 : q11EdgeS002G034082P06AtanH1 = N3.frac (1915442250806385319000465795339164751222949778356121050958926657241533325756497657951934824012191) (((693 * 2 ^ 312 : Nat) : Int)) := by simp only [q11EdgeS002G034082P06AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G034082P06AtanH1_exact : hsum (-q11EdgeS002G034082P06AtanDown ^ 2) 1 5 = q11EdgeS002G034082P06AtanH1 := by
  have hBridge1 : q11EdgeS002G034082P06AtanDown = N3.frac (-56097385955) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-56097385955 : Int) * (-56097385955 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (3146916710984231262025 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS002G034082P06AtanDown * q11EdgeS002G034082P06AtanDown) = N3.frac (3146916710984231262025) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G034082P06AtanDown ^ 2) = (q11EdgeS002G034082P06AtanDown * q11EdgeS002G034082P06AtanDown) := pow_two q11EdgeS002G034082P06AtanDown
  have hBridge8 : (q11EdgeS002G034082P06AtanDown ^ 2) = N3.frac (3146916710984231262025) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G034082P06AtanDown ^ 2)) = N3.frac (-3146916710984231262025) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (3146916710984231262025) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G034082P06AtanH1 = N3.frac (1915442250806385319000465795339164751222949778356121050958926657241533325756497657951934824012191) (((693 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_bcbe3690880dd2c1
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G034082P06AtanH2 = N3.frac (18990494880519383705138629828798800438046531393820897851299254200784328637) (((3465 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_1e261578719d5ccd
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((693 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt23 : (-3146916710984231262025 : Int) * (18990494880519383705138629828798800438046531393820897851299254200784328637 : Int) * (((693 * 2 ^ 312 : Nat) : Int) : Int) = (-11952301137873388160667072337267039688084380489139846922974168566797754928377213357847371621985 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((3465 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS002G034082P06AtanDown ^ 2)) * q11EdgeS002G034082P06AtanH2) = N3.frac (-11952301137873388160667072337267039688084380489139846922974168566797754928377213357847371621985) (((693 * 2 ^ 312 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((693 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt27 : (((693 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt28 : ((1 : Int) * ((693 * 2 ^ 312 : Nat) : Int) + (-11952301137873388160667072337267039688084380489139846922974168566797754928377213357847371621985 : Int) * 3) * (((693 * 2 ^ 312 : Nat) : Int) : Int) = (1915442250806385319000465795339164751222949778356121050958926657241533325756497657951934824012191 : Int) * 3 * ((693 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS002G034082P06AtanDown ^ 2)) * q11EdgeS002G034082P06AtanH2)) = N3.frac (1915442250806385319000465795339164751222949778356121050958926657241533325756497657951934824012191) (((693 * 2 ^ 312 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((693 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt31 : (((693 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt32 : (1915442250806385319000465795339164751222949778356121050958926657241533325756497657951934824012191 : Int) * ((693 * 2 ^ 312 : Nat) : Int) = (1915442250806385319000465795339164751222949778356121050958926657241533325756497657951934824012191 : Int) * ((693 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS002G034082P06AtanDown ^ 2)) * q11EdgeS002G034082P06AtanH2)) = q11EdgeS002G034082P06AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G034082P06AtanDown ^ 2) 1 4 q11EdgeS002G034082P06AtanH2 q11EdgeS002G034082P06AtanH1 q11EdgeS002G034082P06AtanH2_exact hBridge33
private theorem root158SharedFracBridge_c8936e086f30237d : q11EdgeS002G034082P06AtanH0 = N3.frac (1741530041594500078944091565015985041148520591044678257928302662191899454560303040216105315734410915810815889604172556457) (((693 * 2 ^ 390 : Nat) : Int)) := by simp only [q11EdgeS002G034082P06AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G034082P06AtanH0_exact : hsum (-q11EdgeS002G034082P06AtanDown ^ 2) 0 6 = q11EdgeS002G034082P06AtanH0 := by
  have hBridge1 : q11EdgeS002G034082P06AtanDown = N3.frac (-56097385955) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-56097385955 : Int) * (-56097385955 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (3146916710984231262025 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS002G034082P06AtanDown * q11EdgeS002G034082P06AtanDown) = N3.frac (3146916710984231262025) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G034082P06AtanDown ^ 2) = (q11EdgeS002G034082P06AtanDown * q11EdgeS002G034082P06AtanDown) := pow_two q11EdgeS002G034082P06AtanDown
  have hBridge8 : (q11EdgeS002G034082P06AtanDown ^ 2) = N3.frac (3146916710984231262025) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G034082P06AtanDown ^ 2)) = N3.frac (-3146916710984231262025) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (3146916710984231262025) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G034082P06AtanH0 = N3.frac (1741530041594500078944091565015985041148520591044678257928302662191899454560303040216105315734410915810815889604172556457) (((693 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_c8936e086f30237d
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G034082P06AtanH1 = N3.frac (1915442250806385319000465795339164751222949778356121050958926657241533325756497657951934824012191) (((693 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_bcbe3690880dd2c1
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((693 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt22 : (((693 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt23 : (-3146916710984231262025 : Int) * (1915442250806385319000465795339164751222949778356121050958926657241533325756497657951934824012191 : Int) * (((693 * 2 ^ 390 : Nat) : Int) : Int) = (-6027737227987863078908421505584518334376005079005232688540046873206797449141244821340221202244862690239675021915346775 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((693 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS002G034082P06AtanDown ^ 2)) * q11EdgeS002G034082P06AtanH1) = N3.frac (-6027737227987863078908421505584518334376005079005232688540046873206797449141244821340221202244862690239675021915346775) (((693 * 2 ^ 390 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((693 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt27 : (((693 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt28 : ((1 : Int) * ((693 * 2 ^ 390 : Nat) : Int) + (-6027737227987863078908421505584518334376005079005232688540046873206797449141244821340221202244862690239675021915346775 : Int) * 1) * (((693 * 2 ^ 390 : Nat) : Int) : Int) = (1741530041594500078944091565015985041148520591044678257928302662191899454560303040216105315734410915810815889604172556457 : Int) * 1 * ((693 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS002G034082P06AtanDown ^ 2)) * q11EdgeS002G034082P06AtanH1)) = N3.frac (1741530041594500078944091565015985041148520591044678257928302662191899454560303040216105315734410915810815889604172556457) (((693 * 2 ^ 390 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((693 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt31 : (((693 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt32 : (1741530041594500078944091565015985041148520591044678257928302662191899454560303040216105315734410915810815889604172556457 : Int) * ((693 * 2 ^ 390 : Nat) : Int) = (1741530041594500078944091565015985041148520591044678257928302662191899454560303040216105315734410915810815889604172556457 : Int) * ((693 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS002G034082P06AtanDown ^ 2)) * q11EdgeS002G034082P06AtanH1)) = q11EdgeS002G034082P06AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G034082P06AtanDown ^ 2) 0 5 q11EdgeS002G034082P06AtanH1 q11EdgeS002G034082P06AtanH0 q11EdgeS002G034082P06AtanH1_exact hBridge33
theorem q11EdgeS002G034082P06AtanP0_exact : (q11EdgeS002G034082P06AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS002G034082P06AtanP0 := by
  have hBridge1 : q11EdgeS002G034082P06AtanP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS002G034082P06AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_dfed78ce94ef8310 : q11EdgeS002G034082P06AtanP1 = N3.frac (3146916710984231262025) (((1 * 2 ^ 78 : Nat) : Int)) := by simp only [q11EdgeS002G034082P06AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G034082P06AtanP1_exact : (q11EdgeS002G034082P06AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS002G034082P06AtanP1 := by
  have hBridge1 : q11EdgeS002G034082P06AtanP1 = N3.frac (3146916710984231262025) (((1 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_dfed78ce94ef8310
  have hBridge2 : q11EdgeS002G034082P06AtanP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS002G034082P06AtanDown = N3.frac (-56097385955) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-56097385955 : Int) * (-56097385955 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (3146916710984231262025 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS002G034082P06AtanDown * q11EdgeS002G034082P06AtanDown) = N3.frac (3146916710984231262025) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G034082P06AtanDown ^ 2) = (q11EdgeS002G034082P06AtanDown * q11EdgeS002G034082P06AtanDown) := pow_two q11EdgeS002G034082P06AtanDown
  have hBridge10 : (q11EdgeS002G034082P06AtanDown ^ 2) = N3.frac (3146916710984231262025) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (3146916710984231262025 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (3146916710984231262025 : Int) * 1 * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G034082P06AtanP0 * (q11EdgeS002G034082P06AtanDown ^ 2)) = N3.frac (3146916710984231262025) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (3146916710984231262025 : Int) * ((1 * 2 ^ 78 : Nat) : Int) = (3146916710984231262025 : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G034082P06AtanP0 * (q11EdgeS002G034082P06AtanDown ^ 2)) = q11EdgeS002G034082P06AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G034082P06AtanDown ^ 2) 0 q11EdgeS002G034082P06AtanP0 q11EdgeS002G034082P06AtanP1 q11EdgeS002G034082P06AtanP0_exact hBridge19
private theorem root158SharedFracBridge_37c96f7f5515a74d : q11EdgeS002G034082P06AtanP2 = N3.frac (9903084785871811710910433052647324207100625) (((1 * 2 ^ 156 : Nat) : Int)) := by simp only [q11EdgeS002G034082P06AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G034082P06AtanP2_exact : (q11EdgeS002G034082P06AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS002G034082P06AtanP2 := by
  have hBridge1 : q11EdgeS002G034082P06AtanP2 = N3.frac (9903084785871811710910433052647324207100625) (((1 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_37c96f7f5515a74d
  have hBridge2 : q11EdgeS002G034082P06AtanP1 = N3.frac (3146916710984231262025) (((1 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_dfed78ce94ef8310
  have hBridge3 : q11EdgeS002G034082P06AtanDown = N3.frac (-56097385955) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-56097385955 : Int) * (-56097385955 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (3146916710984231262025 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS002G034082P06AtanDown * q11EdgeS002G034082P06AtanDown) = N3.frac (3146916710984231262025) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G034082P06AtanDown ^ 2) = (q11EdgeS002G034082P06AtanDown * q11EdgeS002G034082P06AtanDown) := pow_two q11EdgeS002G034082P06AtanDown
  have hBridge10 : (q11EdgeS002G034082P06AtanDown ^ 2) = N3.frac (3146916710984231262025) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (3146916710984231262025 : Int) * (3146916710984231262025 : Int) * (((1 * 2 ^ 156 : Nat) : Int) : Int) = (9903084785871811710910433052647324207100625 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G034082P06AtanP1 * (q11EdgeS002G034082P06AtanDown ^ 2)) = N3.frac (9903084785871811710910433052647324207100625) (((1 * 2 ^ 156 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (9903084785871811710910433052647324207100625 : Int) * ((1 * 2 ^ 156 : Nat) : Int) = (9903084785871811710910433052647324207100625 : Int) * ((1 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G034082P06AtanP1 * (q11EdgeS002G034082P06AtanDown ^ 2)) = q11EdgeS002G034082P06AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G034082P06AtanDown ^ 2) 1 q11EdgeS002G034082P06AtanP1 q11EdgeS002G034082P06AtanP2 q11EdgeS002G034082P06AtanP1_exact hBridge19
private theorem root158SharedFracBridge_715d288c972c8040 : q11EdgeS002G034082P06AtanP3 = N3.frac (31164183002953701827776921216814724269258806635537730609916265625) (((1 * 2 ^ 234 : Nat) : Int)) := by simp only [q11EdgeS002G034082P06AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G034082P06AtanP3_exact : (q11EdgeS002G034082P06AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS002G034082P06AtanP3 := by
  have hBridge1 : q11EdgeS002G034082P06AtanP3 = N3.frac (31164183002953701827776921216814724269258806635537730609916265625) (((1 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_715d288c972c8040
  have hBridge2 : q11EdgeS002G034082P06AtanP2 = N3.frac (9903084785871811710910433052647324207100625) (((1 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_37c96f7f5515a74d
  have hBridge3 : q11EdgeS002G034082P06AtanDown = N3.frac (-56097385955) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-56097385955 : Int) * (-56097385955 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (3146916710984231262025 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS002G034082P06AtanDown * q11EdgeS002G034082P06AtanDown) = N3.frac (3146916710984231262025) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G034082P06AtanDown ^ 2) = (q11EdgeS002G034082P06AtanDown * q11EdgeS002G034082P06AtanDown) := pow_two q11EdgeS002G034082P06AtanDown
  have hBridge10 : (q11EdgeS002G034082P06AtanDown ^ 2) = N3.frac (3146916710984231262025) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (9903084785871811710910433052647324207100625 : Int) * (3146916710984231262025 : Int) * (((1 * 2 ^ 234 : Nat) : Int) : Int) = (31164183002953701827776921216814724269258806635537730609916265625 : Int) * ((1 * 2 ^ 156 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G034082P06AtanP2 * (q11EdgeS002G034082P06AtanDown ^ 2)) = N3.frac (31164183002953701827776921216814724269258806635537730609916265625) (((1 * 2 ^ 234 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (31164183002953701827776921216814724269258806635537730609916265625 : Int) * ((1 * 2 ^ 234 : Nat) : Int) = (31164183002953701827776921216814724269258806635537730609916265625 : Int) * ((1 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G034082P06AtanP2 * (q11EdgeS002G034082P06AtanDown ^ 2)) = q11EdgeS002G034082P06AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G034082P06AtanDown ^ 2) 2 q11EdgeS002G034082P06AtanP2 q11EdgeS002G034082P06AtanP3 q11EdgeS002G034082P06AtanP2_exact hBridge19
private theorem root158SharedFracBridge_e0de05d1dbd10792 : q11EdgeS002G034082P06AtanP4 = N3.frac (98071088276165746805163911782146217146367632634167555458064732808813452845668875390625) (((1 * 2 ^ 312 : Nat) : Int)) := by simp only [q11EdgeS002G034082P06AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G034082P06AtanP4_exact : (q11EdgeS002G034082P06AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS002G034082P06AtanP4 := by
  have hBridge1 : q11EdgeS002G034082P06AtanP4 = N3.frac (98071088276165746805163911782146217146367632634167555458064732808813452845668875390625) (((1 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_e0de05d1dbd10792
  have hBridge2 : q11EdgeS002G034082P06AtanP3 = N3.frac (31164183002953701827776921216814724269258806635537730609916265625) (((1 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_715d288c972c8040
  have hBridge3 : q11EdgeS002G034082P06AtanDown = N3.frac (-56097385955) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-56097385955 : Int) * (-56097385955 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (3146916710984231262025 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS002G034082P06AtanDown * q11EdgeS002G034082P06AtanDown) = N3.frac (3146916710984231262025) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G034082P06AtanDown ^ 2) = (q11EdgeS002G034082P06AtanDown * q11EdgeS002G034082P06AtanDown) := pow_two q11EdgeS002G034082P06AtanDown
  have hBridge10 : (q11EdgeS002G034082P06AtanDown ^ 2) = N3.frac (3146916710984231262025) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (31164183002953701827776921216814724269258806635537730609916265625 : Int) * (3146916710984231262025 : Int) * (((1 * 2 ^ 312 : Nat) : Int) : Int) = (98071088276165746805163911782146217146367632634167555458064732808813452845668875390625 : Int) * ((1 * 2 ^ 234 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G034082P06AtanP3 * (q11EdgeS002G034082P06AtanDown ^ 2)) = N3.frac (98071088276165746805163911782146217146367632634167555458064732808813452845668875390625) (((1 * 2 ^ 312 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (98071088276165746805163911782146217146367632634167555458064732808813452845668875390625 : Int) * ((1 * 2 ^ 312 : Nat) : Int) = (98071088276165746805163911782146217146367632634167555458064732808813452845668875390625 : Int) * ((1 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G034082P06AtanP3 * (q11EdgeS002G034082P06AtanDown ^ 2)) = q11EdgeS002G034082P06AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G034082P06AtanDown ^ 2) 3 q11EdgeS002G034082P06AtanP3 q11EdgeS002G034082P06AtanP4 q11EdgeS002G034082P06AtanP3_exact hBridge19
private theorem root158SharedFracBridge_7342c53dc4420129 : q11EdgeS002G034082P06AtanP5 = N3.frac (308621546560675714333015222982324899081520357104652306422973920181540518969395322830756094624727308603515625) (((1 * 2 ^ 390 : Nat) : Int)) := by simp only [q11EdgeS002G034082P06AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G034082P06AtanP5_exact : (q11EdgeS002G034082P06AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS002G034082P06AtanP5 := by
  have hBridge1 : q11EdgeS002G034082P06AtanP5 = N3.frac (308621546560675714333015222982324899081520357104652306422973920181540518969395322830756094624727308603515625) (((1 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_7342c53dc4420129
  have hBridge2 : q11EdgeS002G034082P06AtanP4 = N3.frac (98071088276165746805163911782146217146367632634167555458064732808813452845668875390625) (((1 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_e0de05d1dbd10792
  have hBridge3 : q11EdgeS002G034082P06AtanDown = N3.frac (-56097385955) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-56097385955 : Int) * (-56097385955 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (3146916710984231262025 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS002G034082P06AtanDown * q11EdgeS002G034082P06AtanDown) = N3.frac (3146916710984231262025) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G034082P06AtanDown ^ 2) = (q11EdgeS002G034082P06AtanDown * q11EdgeS002G034082P06AtanDown) := pow_two q11EdgeS002G034082P06AtanDown
  have hBridge10 : (q11EdgeS002G034082P06AtanDown ^ 2) = N3.frac (3146916710984231262025) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (98071088276165746805163911782146217146367632634167555458064732808813452845668875390625 : Int) * (3146916710984231262025 : Int) * (((1 * 2 ^ 390 : Nat) : Int) : Int) = (308621546560675714333015222982324899081520357104652306422973920181540518969395322830756094624727308603515625 : Int) * ((1 * 2 ^ 312 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G034082P06AtanP4 * (q11EdgeS002G034082P06AtanDown ^ 2)) = N3.frac (308621546560675714333015222982324899081520357104652306422973920181540518969395322830756094624727308603515625) (((1 * 2 ^ 390 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (308621546560675714333015222982324899081520357104652306422973920181540518969395322830756094624727308603515625 : Int) * ((1 * 2 ^ 390 : Nat) : Int) = (308621546560675714333015222982324899081520357104652306422973920181540518969395322830756094624727308603515625 : Int) * ((1 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G034082P06AtanP4 * (q11EdgeS002G034082P06AtanDown ^ 2)) = q11EdgeS002G034082P06AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G034082P06AtanDown ^ 2) 4 q11EdgeS002G034082P06AtanP4 q11EdgeS002G034082P06AtanP5 q11EdgeS002G034082P06AtanP4_exact hBridge19
private theorem root158SharedFracBridge_fdbf0429d4407a98 : q11EdgeS002G034082P06AtanP6 = N3.frac (971206302241588408585273266442206213608130483669383106251337571863006727600801362105872267049742913135185762776913573945556640625) (((1 * 2 ^ 468 : Nat) : Int)) := by simp only [q11EdgeS002G034082P06AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G034082P06AtanP6_exact : (q11EdgeS002G034082P06AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS002G034082P06AtanP6 := by
  have hBridge1 : q11EdgeS002G034082P06AtanP6 = N3.frac (971206302241588408585273266442206213608130483669383106251337571863006727600801362105872267049742913135185762776913573945556640625) (((1 * 2 ^ 468 : Nat) : Int)) := root158SharedFracBridge_fdbf0429d4407a98
  have hBridge2 : q11EdgeS002G034082P06AtanP5 = N3.frac (308621546560675714333015222982324899081520357104652306422973920181540518969395322830756094624727308603515625) (((1 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_7342c53dc4420129
  have hBridge3 : q11EdgeS002G034082P06AtanDown = N3.frac (-56097385955) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-56097385955 : Int) * (-56097385955 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (3146916710984231262025 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS002G034082P06AtanDown * q11EdgeS002G034082P06AtanDown) = N3.frac (3146916710984231262025) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G034082P06AtanDown ^ 2) = (q11EdgeS002G034082P06AtanDown * q11EdgeS002G034082P06AtanDown) := pow_two q11EdgeS002G034082P06AtanDown
  have hBridge10 : (q11EdgeS002G034082P06AtanDown ^ 2) = N3.frac (3146916710984231262025) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (308621546560675714333015222982324899081520357104652306422973920181540518969395322830756094624727308603515625 : Int) * (3146916710984231262025 : Int) * (((1 * 2 ^ 468 : Nat) : Int) : Int) = (971206302241588408585273266442206213608130483669383106251337571863006727600801362105872267049742913135185762776913573945556640625 : Int) * ((1 * 2 ^ 390 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G034082P06AtanP5 * (q11EdgeS002G034082P06AtanDown ^ 2)) = N3.frac (971206302241588408585273266442206213608130483669383106251337571863006727600801362105872267049742913135185762776913573945556640625) (((1 * 2 ^ 468 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (971206302241588408585273266442206213608130483669383106251337571863006727600801362105872267049742913135185762776913573945556640625 : Int) * ((1 * 2 ^ 468 : Nat) : Int) = (971206302241588408585273266442206213608130483669383106251337571863006727600801362105872267049742913135185762776913573945556640625 : Int) * ((1 * 2 ^ 468 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G034082P06AtanP5 * (q11EdgeS002G034082P06AtanDown ^ 2)) = q11EdgeS002G034082P06AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G034082P06AtanDown ^ 2) 5 q11EdgeS002G034082P06AtanP5 q11EdgeS002G034082P06AtanP6 q11EdgeS002G034082P06AtanP5_exact hBridge19
def q11EdgeS002G034082P06AtanSeries : QI := ⟨((-29526587486750536898922985205865337204694761846292836611668234070211454613258406503464045896339701124441358466769441774605578168475982197016969911737477515 : Rat) / (693 * 2 ^ 507)), ((-29526587486480644800158016775733074758399743136500043094240902742865481035847532774274712086821762722852951983221147049460415178003047914279615980863788661 : Rat) / (693 * 2 ^ 507))⟩
def q11EdgeS002G034082P06AtanShifted : QI := ⟨((19839340685105067545065472008585514494219917700421315309772656661809700751824013435311997327592636210463505536123399605542282687367981507579487206211533863341435558757369 : Rat) / (330448150634765625 * 2 ^ 507)), ((19839340685233762126738948280738368070484451061630986438915313636340102752052669004493693606198335227521466839876131276807401999335181052397868108465152718727599702998023 : Rat) / (330448150634765625 * 2 ^ 507))⟩
def q11EdgeS002G034082P06AtanPositive : QI := ⟨((197646508346283824730729582254355893281391983864863215764808603944344778879038655107290842411115811327153608524436641920404035195110921105496360519639329554254342527058937 : Rat) / (330448150634765625 * 2 ^ 507)), ((197646508346412519313095337485026821294887700227751819453914070042992564881681837323839061126522181568129448909604733571193557727323603783008035964979587379790029580729351 : Rat) / (330448150634765625 * 2 ^ 507))⟩
def q11EdgeS002G034082P06AtanValue : QI := ⟨((1569559723303 : Rat) / 1099511627776), ((1569559723305 : Rat) / 1099511627776)⟩
private theorem root158SharedFracBridge_3e7b6b0dcc9bff31 : q11EdgeS002G034082P06AtanSeries.lo = N3.frac (-29526587486750536898922985205865337204694761846292836611668234070211454613258406503464045896339701124441358466769441774605578168475982197016969911737477515) (((693 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS002G034082P06AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_0bda70c09deda853 : q11EdgeS002G034082P06AtanSeries.hi = N3.frac (-29526587486480644800158016775733074758399743136500043094240902742865481035847532774274712086821762722852951983221147049460415178003047914279615980863788661) (((693 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS002G034082P06AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G034082P06AtanSeries_exact : atser q11EdgeS002G034082P06AtanRatio = q11EdgeS002G034082P06AtanSeries := by
  refine q11Atser082_exact q11EdgeS002G034082P06AtanRatio q11EdgeS002G034082P06AtanDown q11EdgeS002G034082P06AtanUp q11EdgeS002G034082P06AtanH0 q11EdgeS002G034082P06AtanP6 q11EdgeS002G034082P06AtanSeries
    q11EdgeS002G034082P06AtanDown_exact q11EdgeS002G034082P06AtanUp_exact q11EdgeS002G034082P06AtanH0_exact q11EdgeS002G034082P06AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G034082P06AtanDown = N3.frac (-56097385955) (549755813888) := rfl
  have hBridge5 : q11EdgeS002G034082P06AtanUp = N3.frac (-112194771909) (1099511627776) := rfl
  have hBridge6 : q11EdgeS002G034082P06AtanH0 = N3.frac (1741530041594500078944091565015985041148520591044678257928302662191899454560303040216105315734410915810815889604172556457) (((693 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_c8936e086f30237d
  have hBridge7 : q11EdgeS002G034082P06AtanP6 = N3.frac (971206302241588408585273266442206213608130483669383106251337571863006727600801362105872267049742913135185762776913573945556640625) (((1 * 2 ^ 468 : Nat) : Int)) := root158SharedFracBridge_fdbf0429d4407a98
  have hInt8 : 0 < (549755813888 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 549755813887 rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : (-56097385955 : Int) * 1 < (0 : Int) * 549755813888 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 56097385954 rfl
  have hBridge11 : q11EdgeS002G034082P06AtanDown < (0 : Rat) := by simpa only [hBridge4, hBridge1] using N3.lt hInt8 hInt9 hInt10
  have hInt12 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((693 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt14 : (((693 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt15 : (-56097385955 : Int) * (1741530041594500078944091565015985041148520591044678257928302662191899454560303040216105315734410915810815889604172556457 : Int) * (((693 * 2 ^ 429 : Nat) : Int) : Int) = (-97695282895553874533804673389561688597815116073098032883801033159032969977023304468762746503680383418804350722571940077987356361435 : Int) * 549755813888 * ((693 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS002G034082P06AtanDown * q11EdgeS002G034082P06AtanH0) = N3.frac (-97695282895553874533804673389561688597815116073098032883801033159032969977023304468762746503680383418804350722571940077987356361435) (((693 * 2 ^ 429 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (-q11EdgeS002G034082P06AtanDown) = N3.frac (56097385955) (549755813888) := (congrArg (fun a : Rat => -a) hBridge4).trans (N3.neg (-56097385955) (549755813888))
  have hInt18 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (((1 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (56097385955 : Int) * (971206302241588408585273266442206213608130483669383106251337571863006727600801362105872267049742913135185762776913573945556640625 : Int) * (((1 * 2 ^ 507 : Nat) : Int) : Int) = (54482134778774766608662309956751991666474468868402208728138057003791636784983705177342828136620257381670554825117593321302323026453857421875 : Int) * 549755813888 * ((1 * 2 ^ 468 : Nat) : Int) := rfl
  have hBridge22 : ((-q11EdgeS002G034082P06AtanDown) * q11EdgeS002G034082P06AtanP6) = N3.frac (54482134778774766608662309956751991666474468868402208728138057003791636784983705177342828136620257381670554825117593321302323026453857421875) (((1 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hBridge23 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt24 : (((1 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((1 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt27 : (13 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (54482134778774766608662309956751991666474468868402208728138057003791636784983705177342828136620257381670554825117593321302323026453857421875 : Int) * 1 * (((1 * 2 ^ 507 : Nat) : Int) : Int) = (4190933444521135892974023842827076282036497605261708363702927461830125906537208090564832933586173644743888832701353332407871002034912109375 : Int) * ((1 * 2 ^ 507 : Nat) : Int) * (13 : Int) := rfl
  have hBridge29 : (((-q11EdgeS002G034082P06AtanDown) * q11EdgeS002G034082P06AtanP6) / (13 : Rat)) = N3.frac (4190933444521135892974023842827076282036497605261708363702927461830125906537208090564832933586173644743888832701353332407871002034912109375) (((1 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge22 hBridge23).trans (N3.div hInt24 hInt27 hInt25 hInt26 hInt28)
  have hInt30 : (((693 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt31 : (((1 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt32 : (((693 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt33 : ((-97695282895553874533804673389561688597815116073098032883801033159032969977023304468762746503680383418804350722571940077987356361435 : Int) * ((1 * 2 ^ 507 : Nat) : Int) - (4190933444521135892974023842827076282036497605261708363702927461830125906537208090564832933586173644743888832701353332407871002034912109375 : Int) * ((693 * 2 ^ 429 : Nat) : Int)) * (((693 * 2 ^ 507 : Nat) : Int) : Int) = (-29526587486750536898922985205865337204694761846292836611668234070211454613258406503464045896339701124441358466769441774605578168475982197016969911737477515 : Int) * ((693 * 2 ^ 429 : Nat) : Int) * ((1 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge34 : ((q11EdgeS002G034082P06AtanDown * q11EdgeS002G034082P06AtanH0) - (((-q11EdgeS002G034082P06AtanDown) * q11EdgeS002G034082P06AtanP6) / (13 : Rat))) = N3.frac (-29526587486750536898922985205865337204694761846292836611668234070211454613258406503464045896339701124441358466769441774605578168475982197016969911737477515) (((693 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge29).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (((693 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt36 : (((1 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt37 : (((693 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt38 : ((-97695282895553874533804673389561688597815116073098032883801033159032969977023304468762746503680383418804350722571940077987356361435 : Int) * ((1 * 2 ^ 507 : Nat) : Int) + (4190933444521135892974023842827076282036497605261708363702927461830125906537208090564832933586173644743888832701353332407871002034912109375 : Int) * ((693 * 2 ^ 429 : Nat) : Int)) * (((693 * 2 ^ 507 : Nat) : Int) : Int) = (-29526587486744728265168878911517675207648603518565934025987341342419362355796309948957585325926178265995408030097826744683454092757264887808149523553883765 : Int) * ((693 * 2 ^ 429 : Nat) : Int) * ((1 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge39 : ((q11EdgeS002G034082P06AtanDown * q11EdgeS002G034082P06AtanH0) + (((-q11EdgeS002G034082P06AtanDown) * q11EdgeS002G034082P06AtanP6) / (13 : Rat))) = N3.frac (-29526587486744728265168878911517675207648603518565934025987341342419362355796309948957585325926178265995408030097826744683454092757264887808149523553883765) (((693 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge29).trans (N3.add hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt43 : ((-112194771909 : Int) * 549755813888 - (-56097385955 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 549755813888 := rfl
  have hBridge44 : (q11EdgeS002G034082P06AtanUp - q11EdgeS002G034082P06AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (((693 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt46 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (((693 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt48 : ((-29526587486744728265168878911517675207648603518565934025987341342419362355796309948957585325926178265995408030097826744683454092757264887808149523553883765 : Int) * 1099511627776 + (1 : Int) * ((693 * 2 ^ 507 : Nat) : Int)) * (((693 * 2 ^ 507 : Nat) : Int) : Int) = (-29526587486480644800158016775733074758399743136500043094240902742865481035847532774274712086821762722852951983221147049460415178003047914279615980863788661 : Int) * ((693 * 2 ^ 507 : Nat) : Int) * 1099511627776 := rfl
  have hBridge49 : (((q11EdgeS002G034082P06AtanDown * q11EdgeS002G034082P06AtanH0) + (((-q11EdgeS002G034082P06AtanDown) * q11EdgeS002G034082P06AtanP6) / (13 : Rat))) + (q11EdgeS002G034082P06AtanUp - q11EdgeS002G034082P06AtanDown)) = N3.frac (-29526587486480644800158016775733074758399743136500043094240902742865481035847532774274712086821762722852951983221147049460415178003047914279615980863788661) (((693 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge39 hBridge44).trans (N3.add hInt45 hInt46 hInt47 hInt48)
  have hInt50 : (2 : Nat) * 6 + 1 = 13 := rfl
  have hBridge51 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt50
  have hBridge52 : q11EdgeS002G034082P06AtanSeries.lo = N3.frac (-29526587486750536898922985205865337204694761846292836611668234070211454613258406503464045896339701124441358466769441774605578168475982197016969911737477515) (((693 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_3e7b6b0dcc9bff31
  have hBridge53 : q11EdgeS002G034082P06AtanSeries.hi = N3.frac (-29526587486480644800158016775733074758399743136500043094240902742865481035847532774274712086821762722852951983221147049460415178003047914279615980863788661) (((693 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_0bda70c09deda853
  have hInt54 : (((693 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt55 : (((693 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt56 : (-29526587486750536898922985205865337204694761846292836611668234070211454613258406503464045896339701124441358466769441774605578168475982197016969911737477515 : Int) * ((693 * 2 ^ 507 : Nat) : Int) = (-29526587486750536898922985205865337204694761846292836611668234070211454613258406503464045896339701124441358466769441774605578168475982197016969911737477515 : Int) * ((693 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge57 : ((q11EdgeS002G034082P06AtanDown * q11EdgeS002G034082P06AtanH0) - (((-q11EdgeS002G034082P06AtanDown) * q11EdgeS002G034082P06AtanP6) / (13 : Rat))) = q11EdgeS002G034082P06AtanSeries.lo := by simpa only [hBridge34, hBridge52] using N3.eq hInt54 hInt55 hInt56
  have hInt58 : (((693 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt59 : (((693 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt60 : (-29526587486480644800158016775733074758399743136500043094240902742865481035847532774274712086821762722852951983221147049460415178003047914279615980863788661 : Int) * ((693 * 2 ^ 507 : Nat) : Int) = (-29526587486480644800158016775733074758399743136500043094240902742865481035847532774274712086821762722852951983221147049460415178003047914279615980863788661 : Int) * ((693 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge61 : (((q11EdgeS002G034082P06AtanDown * q11EdgeS002G034082P06AtanH0) + (((-q11EdgeS002G034082P06AtanDown) * q11EdgeS002G034082P06AtanP6) / (13 : Rat))) + (q11EdgeS002G034082P06AtanUp - q11EdgeS002G034082P06AtanDown)) = q11EdgeS002G034082P06AtanSeries.hi := by simpa only [hBridge49, hBridge53] using N3.eq hInt58 hInt59 hInt60
  simp only [q11QIFields082, q11AtserFinish082, abs_of_neg hBridge11, nAtan, hBridge51]
  exact ⟨hBridge57, hBridge61⟩
private theorem root158SharedFracBridge_36c575a4fe73fd93 : q11EdgeS002G034082P06AtanShifted.lo = N3.frac (19839340685105067545065472008585514494219917700421315309772656661809700751824013435311997327592636210463505536123399605542282687367981507579487206211533863341435558757369) (((330448150634765625 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS002G034082P06AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_adf082c38757296d : q11EdgeS002G034082P06AtanShifted.hi = N3.frac (19839340685233762126738948280738368070484451061630986438915313636340102752052669004493693606198335227521466839876131276807401999335181052397868108465152718727599702998023) (((330448150634765625 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS002G034082P06AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G034082P06AtanShifted_exact : atanS q11EdgeS002G034082P06AtanReduced = q11EdgeS002G034082P06AtanShifted := by
  refine q11AtanS082_exact q11EdgeS002G034082P06AtanReduced q11EdgeS002G034082P06AtanRatio q11EdgeS002G034082P06AtanIndex q11EdgeS002G034082P06AtanSeries q11EdgeS002G034082P06AtanShifted
    q11EdgeS002G034082P06AtanIndex_exact q11EdgeS002G034082P06AtanRatio_exact q11EdgeS002G034082P06AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt4 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge5 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt4
  have hBridge6 : (atTab 1).lo = N3.frac (244978663126864154172) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge7 : (atTab 1).hi = N3.frac (244978663126864154174) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge8 : q11EdgeS002G034082P06AtanSeries.lo = N3.frac (-29526587486750536898922985205865337204694761846292836611668234070211454613258406503464045896339701124441358466769441774605578168475982197016969911737477515) (((693 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_3e7b6b0dcc9bff31
  have hBridge9 : q11EdgeS002G034082P06AtanSeries.hi = N3.frac (-29526587486480644800158016775733074758399743136500043094240902742865481035847532774274712086821762722852951983221147049460415178003047914279615980863788661) (((693 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_0bda70c09deda853
  have hInt10 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (((693 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt12 : (((330448150634765625 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 330448150634765625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 330448150634765624)
  have hInt13 : ((244978663126864154172 : Int) * ((693 * 2 ^ 507 : Nat) : Int) + (-29526587486750536898922985205865337204694761846292836611668234070211454613258406503464045896339701124441358466769441774605578168475982197016969911737477515 : Int) * 1000000000000000000000) * (((330448150634765625 * 2 ^ 507 : Nat) : Int) : Int) = (19839340685105067545065472008585514494219917700421315309772656661809700751824013435311997327592636210463505536123399605542282687367981507579487206211533863341435558757369 : Int) * 1000000000000000000000 * ((693 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge14 : ((atTab 1).lo + q11EdgeS002G034082P06AtanSeries.lo) = N3.frac (19839340685105067545065472008585514494219917700421315309772656661809700751824013435311997327592636210463505536123399605542282687367981507579487206211533863341435558757369) (((330448150634765625 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge6 hBridge8).trans (N3.add hInt10 hInt11 hInt12 hInt13)
  have hInt15 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (((693 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt17 : (((330448150634765625 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 330448150634765625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 330448150634765624)
  have hInt18 : ((244978663126864154174 : Int) * ((693 * 2 ^ 507 : Nat) : Int) + (-29526587486480644800158016775733074758399743136500043094240902742865481035847532774274712086821762722852951983221147049460415178003047914279615980863788661 : Int) * 1000000000000000000000) * (((330448150634765625 * 2 ^ 507 : Nat) : Int) : Int) = (19839340685233762126738948280738368070484451061630986438915313636340102752052669004493693606198335227521466839876131276807401999335181052397868108465152718727599702998023 : Int) * 1000000000000000000000 * ((693 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge19 : ((atTab 1).hi + q11EdgeS002G034082P06AtanSeries.hi) = N3.frac (19839340685233762126738948280738368070484451061630986438915313636340102752052669004493693606198335227521466839876131276807401999335181052397868108465152718727599702998023) (((330448150634765625 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge7 hBridge9).trans (N3.add hInt15 hInt16 hInt17 hInt18)
  have hBridge20 : q11EdgeS002G034082P06AtanShifted.lo = N3.frac (19839340685105067545065472008585514494219917700421315309772656661809700751824013435311997327592636210463505536123399605542282687367981507579487206211533863341435558757369) (((330448150634765625 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_36c575a4fe73fd93
  have hBridge21 : q11EdgeS002G034082P06AtanShifted.hi = N3.frac (19839340685233762126738948280738368070484451061630986438915313636340102752052669004493693606198335227521466839876131276807401999335181052397868108465152718727599702998023) (((330448150634765625 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_adf082c38757296d
  have hInt22 : (((330448150634765625 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 330448150634765625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 330448150634765624)
  have hInt23 : (((330448150634765625 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 330448150634765625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 330448150634765624)
  have hInt24 : (19839340685105067545065472008585514494219917700421315309772656661809700751824013435311997327592636210463505536123399605542282687367981507579487206211533863341435558757369 : Int) * ((330448150634765625 * 2 ^ 507 : Nat) : Int) = (19839340685105067545065472008585514494219917700421315309772656661809700751824013435311997327592636210463505536123399605542282687367981507579487206211533863341435558757369 : Int) * ((330448150634765625 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge25 : ((atTab 1).lo + q11EdgeS002G034082P06AtanSeries.lo) = q11EdgeS002G034082P06AtanShifted.lo := by simpa only [hBridge14, hBridge20] using N3.eq hInt22 hInt23 hInt24
  have hInt26 : (((330448150634765625 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 330448150634765625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 330448150634765624)
  have hInt27 : (((330448150634765625 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 330448150634765625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 330448150634765624)
  have hInt28 : (19839340685233762126738948280738368070484451061630986438915313636340102752052669004493693606198335227521466839876131276807401999335181052397868108465152718727599702998023 : Int) * ((330448150634765625 * 2 ^ 507 : Nat) : Int) = (19839340685233762126738948280738368070484451061630986438915313636340102752052669004493693606198335227521466839876131276807401999335181052397868108465152718727599702998023 : Int) * ((330448150634765625 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge29 : ((atTab 1).hi + q11EdgeS002G034082P06AtanSeries.hi) = q11EdgeS002G034082P06AtanShifted.hi := by simpa only [hBridge19, hBridge21] using N3.eq hInt26 hInt27 hInt28
  simp only [q11QIFields082, q11EdgeS002G034082P06AtanIndex, add]
  exact ⟨hBridge25, hBridge29⟩
private theorem root158SharedFracBridge_89f181063f6c5b25 : q11EdgeS002G034082P06AtanPositive.lo = N3.frac (197646508346283824730729582254355893281391983864863215764808603944344778879038655107290842411115811327153608524436641920404035195110921105496360519639329554254342527058937) (((330448150634765625 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS002G034082P06AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_4260e04fd43be6dc : q11EdgeS002G034082P06AtanPositive.hi = N3.frac (197646508346412519313095337485026821294887700227751819453914070042992564881681837323839061126522181568129448909604733571193557727323603783008035964979587379790029580729351) (((330448150634765625 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS002G034082P06AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G034082P06AtanPositive_exact : atanP q11EdgeS002G034082P06AtanMagnitude = q11EdgeS002G034082P06AtanPositive := by
  refine q11AtanP082_exact q11EdgeS002G034082P06AtanMagnitude q11EdgeS002G034082P06AtanReduced q11EdgeS002G034082P06AtanShifted q11EdgeS002G034082P06AtanPositive
    q11EdgeS002G034082P06AtanReduced_exact q11EdgeS002G034082P06AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G034082P06AtanMagnitude = N3.frac (145571183431302733387) (21002846637500000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (21002846637500000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 21002846637499999999 rfl
  have hInt7 : (1 : Int) * 21002846637500000000 < (145571183431302733387 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 124568336793802733386 rfl
  have hBridge8 : (1 : Rat) < q11EdgeS002G034082P06AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS002G034082P06AtanShifted.lo = N3.frac (19839340685105067545065472008585514494219917700421315309772656661809700751824013435311997327592636210463505536123399605542282687367981507579487206211533863341435558757369) (((330448150634765625 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_36c575a4fe73fd93
  have hBridge24 : q11EdgeS002G034082P06AtanShifted.hi = N3.frac (19839340685233762126738948280738368070484451061630986438915313636340102752052669004493693606198335227521466839876131276807401999335181052397868108465152718727599702998023) (((330448150634765625 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_adf082c38757296d
  have hInt25 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (((330448150634765625 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 330448150634765625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 330448150634765624)
  have hInt32 : (((330448150634765625 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 330448150634765625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 330448150634765624)
  have hInt33 : ((157079632679489661923 : Int) * ((330448150634765625 * 2 ^ 507 : Nat) : Int) - (19839340685233762126738948280738368070484451061630986438915313636340102752052669004493693606198335227521466839876131276807401999335181052397868108465152718727599702998023 : Int) * 100000000000000000000) * (((330448150634765625 * 2 ^ 507 : Nat) : Int) : Int) = (197646508346283824730729582254355893281391983864863215764808603944344778879038655107290842411115811327153608524436641920404035195110921105496360519639329554254342527058937 : Int) * 100000000000000000000 * ((330448150634765625 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS002G034082P06AtanShifted.hi) = N3.frac (197646508346283824730729582254355893281391983864863215764808603944344778879038655107290842411115811327153608524436641920404035195110921105496360519639329554254342527058937) (((330448150634765625 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (((330448150634765625 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 330448150634765625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 330448150634765624)
  have hInt42 : (((330448150634765625 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 330448150634765625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 330448150634765624)
  have hInt43 : ((314159265358979323847 : Int) * ((330448150634765625 * 2 ^ 507 : Nat) : Int) - (19839340685105067545065472008585514494219917700421315309772656661809700751824013435311997327592636210463505536123399605542282687367981507579487206211533863341435558757369 : Int) * 200000000000000000000) * (((330448150634765625 * 2 ^ 507 : Nat) : Int) : Int) = (197646508346412519313095337485026821294887700227751819453914070042992564881681837323839061126522181568129448909604733571193557727323603783008035964979587379790029580729351 : Int) * 200000000000000000000 * ((330448150634765625 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS002G034082P06AtanShifted.lo) = N3.frac (197646508346412519313095337485026821294887700227751819453914070042992564881681837323839061126522181568129448909604733571193557727323603783008035964979587379790029580729351) (((330448150634765625 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS002G034082P06AtanPositive.lo = N3.frac (197646508346283824730729582254355893281391983864863215764808603944344778879038655107290842411115811327153608524436641920404035195110921105496360519639329554254342527058937) (((330448150634765625 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_89f181063f6c5b25
  have hBridge46 : q11EdgeS002G034082P06AtanPositive.hi = N3.frac (197646508346412519313095337485026821294887700227751819453914070042992564881681837323839061126522181568129448909604733571193557727323603783008035964979587379790029580729351) (((330448150634765625 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_4260e04fd43be6dc
  have hInt47 : (((330448150634765625 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 330448150634765625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 330448150634765624)
  have hInt48 : (((330448150634765625 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 330448150634765625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 330448150634765624)
  have hInt49 : (197646508346283824730729582254355893281391983864863215764808603944344778879038655107290842411115811327153608524436641920404035195110921105496360519639329554254342527058937 : Int) * ((330448150634765625 * 2 ^ 507 : Nat) : Int) = (197646508346283824730729582254355893281391983864863215764808603944344778879038655107290842411115811327153608524436641920404035195110921105496360519639329554254342527058937 : Int) * ((330448150634765625 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS002G034082P06AtanShifted.hi) = q11EdgeS002G034082P06AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((330448150634765625 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 330448150634765625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 330448150634765624)
  have hInt52 : (((330448150634765625 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 330448150634765625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 330448150634765624)
  have hInt53 : (197646508346412519313095337485026821294887700227751819453914070042992564881681837323839061126522181568129448909604733571193557727323603783008035964979587379790029580729351 : Int) * ((330448150634765625 * 2 ^ 507 : Nat) : Int) = (197646508346412519313095337485026821294887700227751819453914070042992564881681837323839061126522181568129448909604733571193557727323603783008035964979587379790029580729351 : Int) * ((330448150634765625 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS002G034082P06AtanShifted.lo) = q11EdgeS002G034082P06AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS002G034082P06AtanValue_exact : atanI q11EdgeS002G034082P06AtanArgument = q11EdgeS002G034082P06AtanValue := by
  refine q11AtanI082_exact q11EdgeS002G034082P06AtanArgument q11EdgeS002G034082P06AtanMagnitude q11EdgeS002G034082P06AtanPositive q11EdgeS002G034082P06AtanValue
    q11EdgeS002G034082P06AtanMagnitude_exact q11EdgeS002G034082P06AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G034082P06AtanArgument = N3.frac (145571183431302733387) (21002846637500000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (21002846637500000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 21002846637499999999 rfl
  have hInt7 : (0 : Int) * 21002846637500000000 ≤ (145571183431302733387 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 145571183431302733387 rfl
  have hBridge8 : (0 : Rat) ≤ q11EdgeS002G034082P06AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS002G034082P06AtanPositive.lo = N3.frac (197646508346283824730729582254355893281391983864863215764808603944344778879038655107290842411115811327153608524436641920404035195110921105496360519639329554254342527058937) (((330448150634765625 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_89f181063f6c5b25
  have hBridge10 : q11EdgeS002G034082P06AtanPositive.hi = N3.frac (197646508346412519313095337485026821294887700227751819453914070042992564881681837323839061126522181568129448909604733571193557727323603783008035964979587379790029580729351) (((330448150634765625 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_4260e04fd43be6dc
  have hInt11 : 0 < ((330448150634765625 * 2 ^ 507) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 330448150634765625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 330448150634765624)
  have hInt12 : (1569559723303 : Int) * ((330448150634765625 * 2 ^ 507 : Nat) : Int) ≤ (197646508346283824730729582254355893281391983864863215764808603944344778879038655107290842411115811327153608524436641920404035195110921105496360519639329554254342527058937 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 41712285196961160854857236317013226316678192761987190272780029018010127599080740723398493477150196555066934154476122866227912750605922985653431888040657843233146758234112 rfl
  have hInt13 : (197646508346283824730729582254355893281391983864863215764808603944344778879038655107290842411115811327153608524436641920404035195110921105496360519639329554254342527058937 : Int) * 1099511627776 < ((1569559723303 : Int)+1) * ((330448150634765625 * 2 ^ 507 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 96743506506653726591379364018773285675883632061489610210125300455294359761053504060177322805921799349813709894620503672430995866721871044251149997911342156766853241765887 rfl
  have hBridge14 : (rdn q11EdgeS002G034082P06AtanPositive.lo) = N3.frac (1569559723303) 1099511627776 := root129_rdn_cert (1569559723303 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((330448150634765625 * 2 ^ 507) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 330448150634765625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 330448150634765624)
  have hInt16 : ((1569559723305 : Int)-1) * ((330448150634765625 * 2 ^ 507 : Nat) : Int) < (197646508346412519313095337485026821294887700227751819453914070042992564881681837323839061126522181568129448909604733571193557727323603783008035964979587379790029580729351 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 44757683236270312083199056700419908486963327506620057253286079809419157664454179709548510169149837235913548440522371286565129915898467106825445940354149402919519310053375 rfl
  have hInt17 : (197646508346412519313095337485026821294887700227751819453914070042992564881681837323839061126522181568129448909604733571193557727323603783008035964979587379790029580729351 : Int) * 1099511627776 ≤ (1569559723305 : Int) * ((330448150634765625 * 2 ^ 507 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 93698108467344575363037543635366603505598497316856743229619249663885329695680065074027306113922158668967095608574255252093778701429326923079135945597850597080480689946624 rfl
  have hBridge18 : (rup q11EdgeS002G034082P06AtanPositive.hi) = N3.frac (1569559723305) 1099511627776 := root129_rup_cert (1569559723305 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS002G034082P06AtanValue.lo = N3.frac (1569559723303) (1099511627776) := rfl
  have hBridge20 : q11EdgeS002G034082P06AtanValue.hi = N3.frac (1569559723305) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1569559723303 : Int) * 1099511627776 = (1569559723303 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn q11EdgeS002G034082P06AtanPositive.lo) = q11EdgeS002G034082P06AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1569559723305 : Int) * 1099511627776 = (1569559723305 : Int) * 1099511627776 := rfl
  have hBridge28 : (rup q11EdgeS002G034082P06AtanPositive.hi) = q11EdgeS002G034082P06AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS002G034082P06 : EV := ⟨⟨((-348239740605 : Rat) / 549755813888), ((-696479481207 : Rat) / 1099511627776)⟩, ⟨((46351563265 : Rat) / 137438953472), ((370812506121 : Rat) / 1099511627776)⟩, ⟨((1569559723303 : Rat) / 1099511627776), ((1569559723305 : Rat) / 1099511627776)⟩⟩
theorem q11EdgeS002G034082P06AtU_exact : edge q11EdgeS002G034082P06U q11EdgeS002G034082Y = q11EdgeS002G034082P06 := by
  refine q11Edge082_exact q11EdgeS002G034082P06U q11EdgeS002G034082Y q11EdgeS002G034082P06LogArgument q11EdgeS002G034082P06AtanArgument q11EdgeS002G034082P06LogValue q11EdgeS002G034082P06AtanValue q11EdgeS002G034082P06
    q11EdgeS002G034082P06LogArgument_exact q11EdgeS002G034082P06AtanArgument_exact q11EdgeS002G034082P06LogValue_exact q11EdgeS002G034082P06AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G034082P06U = N3.frac (436713550293908200161) (314922578426440445000) := rfl
  have hBridge5 : q11EdgeS002G034082Y = N3.frac (12601707982500000) (62984515685288089) := rfl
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
  have hInt17 : 0 < (314922578426440445000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 314922578426440444999 rfl
  have hInt18 : (0 : Int) * 314922578426440445000 ≤ (436713550293908200161 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 436713550293908200161 rfl
  have hBridge19 : (0 : Rat) ≤ q11EdgeS002G034082P06U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt21 : 0 < (62984515685288089 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 62984515685288088 rfl
  have hInt22 : (0 : Int) * 62984515685288089 ≤ (12601707982500000 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 12601707982500000 rfl
  have hBridge23 : (0 : Rat) ≤ q11EdgeS002G034082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS002G034082P06LogValue.lo = N3.frac (46351563265) (68719476736) := rfl
  have hBridge25 : q11EdgeS002G034082P06LogValue.hi = N3.frac (370812506121) (549755813888) := rfl
  have hInt26 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) * (46351563265 : Int) * (137438953472 : Int) = (46351563265 : Int) * 2 * 68719476736 := rfl
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS002G034082P06LogValue.lo) = N3.frac (46351563265) (137438953472) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1 : Int) * (370812506121 : Int) * (1099511627776 : Int) = (370812506121 : Int) * 2 * 549755813888 := rfl
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS002G034082P06LogValue.hi) = N3.frac (370812506121) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS002G034082P06AtanValue.lo = N3.frac (1569559723303) (1099511627776) := rfl
  have hBridge37 : q11EdgeS002G034082P06AtanValue.hi = N3.frac (1569559723305) (1099511627776) := rfl
  have hInt38 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : ((46351563265 : Int) * 1 - (1 : Int) * 137438953472) * (137438953472 : Int) = (-91087390207 : Int) * 137438953472 * 1 := rfl
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G034082P06LogValue.lo) - (1 : Rat)) = N3.frac (-91087390207) (137438953472) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (314922578426440445000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt44 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (43282629603633819294933975040000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (436713550293908200161 : Int) * (-91087390207 : Int) * (43282629603633819294933975040000 : Int) = (-39779097564305535763102067223327 : Int) * 314922578426440445000 * 137438953472 := rfl
  have hBridge47 : (q11EdgeS002G034082P06U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G034082P06LogValue.lo) - (1 : Rat))) = N3.frac (-39779097564305535763102067223327) (43282629603633819294933975040000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (62984515685288089 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt50 : (2164131480181690964746698752 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (12601707982500000 : Int) * (1569559723303 : Int) * (2164131480181690964746698752 : Int) = (618097915442434573943671875 : Int) * 62984515685288089 * 1099511627776 := rfl
  have hBridge52 : (q11EdgeS002G034082Y * q11EdgeS002G034082P06AtanValue.lo) = N3.frac (618097915442434573943671875) (2164131480181690964746698752) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (43282629603633819294933975040000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (2164131480181690964746698752 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt55 : (43282629603633819294933975040000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt56 : ((-39779097564305535763102067223327 : Int) * 2164131480181690964746698752 + (618097915442434573943671875 : Int) * 43282629603633819294933975040000) * (43282629603633819294933975040000 : Int) = (-27417139255456844284228629723327 : Int) * 43282629603633819294933975040000 * 2164131480181690964746698752 := rfl
  have hBridge57 : ((q11EdgeS002G034082P06U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G034082P06LogValue.lo) - (1 : Rat))) + (q11EdgeS002G034082Y * q11EdgeS002G034082P06AtanValue.lo)) = N3.frac (-27417139255456844284228629723327) (43282629603633819294933975040000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt59 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt60 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt61 : ((370812506121 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (-728699121655 : Int) * 1099511627776 * 1 := rfl
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G034082P06LogValue.hi) - (1 : Rat)) = N3.frac (-728699121655) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (314922578426440445000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt64 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt65 : (69252207365814110871894360064000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt66 : (436713550293908200161 : Int) * (-728699121655 : Int) * (69252207365814110871894360064000 : Int) = (-63646556102801514510904525917291 : Int) * 314922578426440445000 * 1099511627776 := rfl
  have hBridge67 : (q11EdgeS002G034082P06U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G034082P06LogValue.hi) - (1 : Rat))) = N3.frac (-63646556102801514510904525917291) (69252207365814110871894360064000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (62984515685288089 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : (2164131480181690964746698752 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt71 : (12601707982500000 : Int) * (1569559723305 : Int) * (2164131480181690964746698752 : Int) = (618097915443222180692578125 : Int) * 62984515685288089 * 1099511627776 := rfl
  have hBridge72 : (q11EdgeS002G034082Y * q11EdgeS002G034082P06AtanValue.hi) = N3.frac (618097915443222180692578125) (2164131480181690964746698752) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (69252207365814110871894360064000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (2164131480181690964746698752 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (69252207365814110871894360064000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : ((-63646556102801514510904525917291 : Int) * 2164131480181690964746698752 + (618097915443222180692578125 : Int) * 69252207365814110871894360064000) * (69252207365814110871894360064000 : Int) = (-43867422808618404728742025917291 : Int) * 69252207365814110871894360064000 * 2164131480181690964746698752 := rfl
  have hBridge77 : ((q11EdgeS002G034082P06U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G034082P06LogValue.hi) - (1 : Rat))) + (q11EdgeS002G034082Y * q11EdgeS002G034082P06AtanValue.hi)) = N3.frac (-43867422808618404728742025917291) (69252207365814110871894360064000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (43282629603633819294933975040000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt79 : (-696479481210 : Int) * 43282629603633819294933975040000 ≤ (-27417139255456844284228629723327 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 14846843874120645425042710069248 rfl
  have hInt80 : (-27417139255456844284228629723327 : Int) * 1099511627776 < ((-696479481210 : Int)+1) * 43282629603633819294933975040000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 28435785729513173869891264970751 rfl
  have hBridge81 : (rdn ((q11EdgeS002G034082P06U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G034082P06LogValue.lo) - (1 : Rat))) + (q11EdgeS002G034082Y * q11EdgeS002G034082P06AtanValue.lo))) = N3.frac (-696479481210) 1099511627776 := root129_rdn_cert (-696479481210 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (69252207365814110871894360064000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt83 : ((-696479481207 : Int)-1) * 69252207365814110871894360064000 < (-43867422808618404728742025917291 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 8996309691255796455266723037183 rfl
  have hInt84 : (-43867422808618404728742025917291 : Int) * 1099511627776 ≤ (-696479481207 : Int) * 69252207365814110871894360064000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 60255897674558314416627637026816 rfl
  have hBridge85 : (rup ((q11EdgeS002G034082P06U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G034082P06LogValue.hi) - (1 : Rat))) + (q11EdgeS002G034082Y * q11EdgeS002G034082P06AtanValue.hi))) = N3.frac (-696479481207) 1099511627776 := root129_rup_cert (-696479481207 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS002G034082P06.g.lo = N3.frac (-348239740605) (549755813888) := rfl
  have hInt87 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (-696479481210 : Int) * 549755813888 = (-348239740605 : Int) * 1099511627776 := rfl
  have hBridge90 : (rdn ((q11EdgeS002G034082P06U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G034082P06LogValue.lo) - (1 : Rat))) + (q11EdgeS002G034082Y * q11EdgeS002G034082P06AtanValue.lo))) = q11EdgeS002G034082P06.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS002G034082P06.g.hi = N3.frac (-696479481207) (1099511627776) := rfl
  have hInt92 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (-696479481207 : Int) * 1099511627776 = (-696479481207 : Int) * 1099511627776 := rfl
  have hBridge95 : (rup ((q11EdgeS002G034082P06U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G034082P06LogValue.hi) - (1 : Rat))) + (q11EdgeS002G034082Y * q11EdgeS002G034082P06AtanValue.hi))) = q11EdgeS002G034082P06.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS002G034082P06.l.lo = N3.frac (46351563265) (137438953472) := rfl
  have hInt97 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (46351563265 : Int) * 137438953472 = (46351563265 : Int) * 137438953472 := rfl
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS002G034082P06LogValue.lo) = q11EdgeS002G034082P06.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS002G034082P06.l.hi = N3.frac (370812506121) (1099511627776) := rfl
  have hInt102 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (370812506121 : Int) * 1099511627776 = (370812506121 : Int) * 1099511627776 := rfl
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS002G034082P06LogValue.hi) = q11EdgeS002G034082P06.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS002G034082P06.a.lo = N3.frac (1569559723303) (1099511627776) := rfl
  have hInt107 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (1569559723303 : Int) * 1099511627776 = (1569559723303 : Int) * 1099511627776 := rfl
  have hBridge110 : q11EdgeS002G034082P06AtanValue.lo = q11EdgeS002G034082P06.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS002G034082P06.a.hi = N3.frac (1569559723305) (1099511627776) := rfl
  have hInt112 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt113 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt114 : (1569559723305 : Int) * 1099511627776 = (1569559723305 : Int) * 1099511627776 := rfl
  have hBridge115 : q11EdgeS002G034082P06AtanValue.hi = q11EdgeS002G034082P06.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS002G034082P06_exact : edge (q11EdgeS002G034082X - pinnedEdge 6) q11EdgeS002G034082Y = q11EdgeS002G034082P06 := by
  rw [q11EdgeS002G034082P06U_exact]
  exact q11EdgeS002G034082P06AtU_exact

end Li2Lean.P0.Q11Data
end
