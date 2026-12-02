/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
import N3IntBridge
public import Li2Lean.P0.Q11CA.Contour.LiteralState082.S000G037.Coordinates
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
def q11EdgeS000G037082F01U : Rat := ((4884396565774777249381 : Rat) / 1251034646447456845000)
def q11EdgeS000G037082F01LogArgument : Rat := ((23864112048546323447714314338688388264883161 : Rat) / 1565087686611913347569921368137354025000000)
def q11EdgeS000G037082F01AtanArgument : Rat := ((4884396565774777249381 : Rat) / 82354336825000000000)
theorem q11EdgeS000G037082F01U_exact : q11EdgeS000G037082X + frequencyEdge 1 = q11EdgeS000G037082F01U := by
  have hBridge1 : q11EdgeS000G037082X = N3.frac (3007844596103591981881) (1251034646447456845000) := rfl
  have hBridge2 : frequencyEdge 1 = N3.frac (3) (2) := by simp only [frequencyEdge, frequencyEdge2Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (1251034646447456845000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1251034646447456845000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((3007844596103591981881 : Int) * 2 + (3 : Int) * 1251034646447456845000) * (1251034646447456845000 : Int) = (4884396565774777249381 : Int) * 1251034646447456845000 * 2 := rfl
  have hBridge7 : (q11EdgeS000G037082X + frequencyEdge 1) = N3.frac (4884396565774777249381) (1251034646447456845000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge2).trans (N3.add hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS000G037082F01U = N3.frac (4884396565774777249381) (1251034646447456845000) := rfl
  have hInt9 : (1251034646447456845000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1251034646447456845000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (4884396565774777249381 : Int) * 1251034646447456845000 = (4884396565774777249381 : Int) * 1251034646447456845000 := rfl
  have hBridge12 : (q11EdgeS000G037082X + frequencyEdge 1) = q11EdgeS000G037082F01U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS000G037082F01LogArgument_exact : q11EdgeS000G037082F01U ^ 2 + q11EdgeS000G037082Y ^ 2 = q11EdgeS000G037082F01LogArgument := by
  have hBridge1 : q11EdgeS000G037082F01U = N3.frac (4884396565774777249381) (1251034646447456845000) := rfl
  have hInt2 : (1251034646447456845000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1251034646447456845000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1565087686611913347569921368137354025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (4884396565774777249381 : Int) * (4884396565774777249381 : Int) * (1565087686611913347569921368137354025000000 : Int) = (23857329811752437896633689338688388264883161 : Int) * 1251034646447456845000 * 1251034646447456845000 := rfl
  have hBridge6 : (q11EdgeS000G037082F01U * q11EdgeS000G037082F01U) = N3.frac (23857329811752437896633689338688388264883161) (1565087686611913347569921368137354025000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G037082F01U ^ 2) = (q11EdgeS000G037082F01U * q11EdgeS000G037082F01U) := pow_two q11EdgeS000G037082F01U
  have hBridge8 : (q11EdgeS000G037082F01U ^ 2) = N3.frac (23857329811752437896633689338688388264883161) (1565087686611913347569921368137354025000000) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G037082Y = N3.frac (16470867365000000) (250206929289491369) := rfl
  have hInt10 : (250206929289491369 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (250206929289491369 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (62603507464476533902796854725494161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (16470867365000000 : Int) * (16470867365000000 : Int) * (62603507464476533902796854725494161 : Int) = (271289471755422043225000000000000 : Int) * 250206929289491369 * 250206929289491369 := rfl
  have hBridge14 : (q11EdgeS000G037082Y * q11EdgeS000G037082Y) = N3.frac (271289471755422043225000000000000) (62603507464476533902796854725494161) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge9).trans (N3.mul hInt10 hInt11 hInt12 hInt13)
  have hBridge15 : (q11EdgeS000G037082Y ^ 2) = (q11EdgeS000G037082Y * q11EdgeS000G037082Y) := pow_two q11EdgeS000G037082Y
  have hBridge16 : (q11EdgeS000G037082Y ^ 2) = N3.frac (271289471755422043225000000000000) (62603507464476533902796854725494161) := hBridge15.trans hBridge14
  have hInt17 : (1565087686611913347569921368137354025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (62603507464476533902796854725494161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1565087686611913347569921368137354025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : ((23857329811752437896633689338688388264883161 : Int) * 62603507464476533902796854725494161 + (271289471755422043225000000000000 : Int) * 1565087686611913347569921368137354025000000) * (1565087686611913347569921368137354025000000 : Int) = (23864112048546323447714314338688388264883161 : Int) * 1565087686611913347569921368137354025000000 * 62603507464476533902796854725494161 := rfl
  have hBridge21 : ((q11EdgeS000G037082F01U ^ 2) + (q11EdgeS000G037082Y ^ 2)) = N3.frac (23864112048546323447714314338688388264883161) (1565087686611913347569921368137354025000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS000G037082F01LogArgument = N3.frac (23864112048546323447714314338688388264883161) (1565087686611913347569921368137354025000000) := rfl
  have hInt23 : (1565087686611913347569921368137354025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1565087686611913347569921368137354025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (23864112048546323447714314338688388264883161 : Int) * 1565087686611913347569921368137354025000000 = (23864112048546323447714314338688388264883161 : Int) * 1565087686611913347569921368137354025000000 := rfl
  have hBridge26 : ((q11EdgeS000G037082F01U ^ 2) + (q11EdgeS000G037082Y ^ 2)) = q11EdgeS000G037082F01LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS000G037082F01AtanArgument_exact : q11EdgeS000G037082F01U / q11EdgeS000G037082Y = q11EdgeS000G037082F01AtanArgument := by
  have hBridge1 : q11EdgeS000G037082F01U = N3.frac (4884396565774777249381) (1251034646447456845000) := rfl
  have hBridge2 : q11EdgeS000G037082Y = N3.frac (16470867365000000) (250206929289491369) := rfl
  have hInt3 : (1251034646447456845000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (250206929289491369 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (82354336825000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (16470867365000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (4884396565774777249381 : Int) * 250206929289491369 * (82354336825000000000 : Int) = (4884396565774777249381 : Int) * 1251034646447456845000 * (16470867365000000 : Int) := rfl
  have hBridge8 : (q11EdgeS000G037082F01U / q11EdgeS000G037082Y) = N3.frac (4884396565774777249381) (82354336825000000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS000G037082F01AtanArgument = N3.frac (4884396565774777249381) (82354336825000000000) := rfl
  have hInt10 : (82354336825000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (82354336825000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4884396565774777249381 : Int) * 82354336825000000000 = (4884396565774777249381 : Int) * 82354336825000000000 := rfl
  have hBridge13 : (q11EdgeS000G037082F01U / q11EdgeS000G037082Y) = q11EdgeS000G037082F01AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS000G037082F01LogK : Int := 4
def q11EdgeS000G037082F01LogDown : Rat := ((65488714577 : Rat) / 68719476736)
def q11EdgeS000G037082F01LogUp : Rat := ((1047819433233 : Rat) / 1099511627776)
def q11EdgeS000G037082F01LogY : Rat := ((-3230762159 : Rat) / 134208191313)
theorem q11EdgeS000G037082F01LogK_exact : logRed q11EdgeS000G037082F01LogArgument = q11EdgeS000G037082F01LogK := by
  have hBridge1 : q11EdgeS000G037082F01LogArgument = N3.frac (23864112048546323447714314338688388264883161) (1565087686611913347569921368137354025000000) := rfl
  have hInt2 : (1565087686611913347569921368137354025000000 : Nat) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.natNe0 _ rfl
  have hInt3 : (-148191558442827916630398251508499251033559 : Int) * 23864112048546323447714314338688388264883161 + (2259592216832298104245692962056460952754545 : Int) * 1565087686611913347569921368137354025000000 = 1 := rfl
  have hBridge4 : q11EdgeS000G037082F01LogArgument.num = (23864112048546323447714314338688388264883161 : Int) ∧ q11EdgeS000G037082F01LogArgument.den = (1565087686611913347569921368137354025000000 : Nat) := N3.canonical hInt2 (-148191558442827916630398251508499251033559) (2259592216832298104245692962056460952754545) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 144 ≤ 23864112048546323447714314338688388264883161 := Nat.le_of_ble_eq_true rfl
  have hInt6 : (23864112048546323447714314338688388264883161 : Nat) < 2 ^ (144 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge7 : Nat.log2 23864112048546323447714314338688388264883161 = 144 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 140 ≤ 1565087686611913347569921368137354025000000 := Nat.le_of_ble_eq_true rfl
  have hInt9 : (1565087686611913347569921368137354025000000 : Nat) < 2 ^ (140 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge10 : Nat.log2 1565087686611913347569921368137354025000000 = 140 := N3.log2 hInt8 hInt9
  have hBridge11 : (16 : Rat) = N3.frac (16) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (16 : Int)
  have hInt12 : 0 ≤ (4 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 4 rfl
  have hInt13 : ((2 : Int) ^ 4) = 16 := rfl
  have hBridge14 : pow2z (4 : Int) = (16 : Rat) := by rw [root129_pow2z_nonneg _ hInt12]; exact_mod_cast hInt13
  have hBridge15 : pow2z (4 : Int) = (16 : Rat) := hBridge14
  have hBridge16 : pow2z (4 : Int) = N3.frac (16) (1) := hBridge15.trans hBridge11
  have hInt17 : (1565087686611913347569921368137354025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (25041402985790613561118741890197664400000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (16 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (23864112048546323447714314338688388264883161 : Int) * 1 * (25041402985790613561118741890197664400000000 : Int) = (23864112048546323447714314338688388264883161 : Int) * 1565087686611913347569921368137354025000000 * (16 : Int) := rfl
  have hBridge22 : (q11EdgeS000G037082F01LogArgument / pow2z (4 : Int)) = N3.frac (23864112048546323447714314338688388264883161) (25041402985790613561118741890197664400000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt39 : 0 < (25041402985790613561118741890197664400000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 25041402985790613561118741890197664399999999 rfl
  have hInt40 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt41 : (23864112048546323447714314338688388264883161 : Int) * 3 ≤ (4 : Int) * 25041402985790613561118741890197664400000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 28573275797523483901332024544725492805350517 rfl
  have hBridge42 : (q11EdgeS000G037082F01LogArgument / pow2z (4 : Int)) ≤ ((4 : Rat) / (3 : Rat)) := by simpa only [hBridge22, hBridge30] using N3.le hInt39 hInt40 hInt41
  have hInt43 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt44 : 0 < (25041402985790613561118741890197664400000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 25041402985790613561118741890197664399999999 rfl
  have hInt45 : (2 : Int) * 25041402985790613561118741890197664400000000 ≤ (23864112048546323447714314338688388264883161 : Int) * 3 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 21509530174057743220905459235669835994649483 rfl
  have hBridge46 : ((2 : Rat) / (3 : Rat)) ≤ (q11EdgeS000G037082F01LogArgument / pow2z (4 : Int)) := by simpa only [hBridge38, hBridge22] using N3.le hInt43 hInt44 hInt45
  have hInt47 : (144 : Int) - 140 = 4 := rfl
  have he : (Nat.log2 q11EdgeS000G037082F01LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS000G037082F01LogArgument.den : Int) = 4 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 23864112048546323447714314338688388264883161 : Int) - (Nat.log2 1565087686611913347569921368137354025000000 : Int)) = 4
    rw [hBridge7, hBridge10]
    exact hInt47
  exact root129_logRed_middle q11EdgeS000G037082F01LogArgument (4) he hBridge42 hBridge46
theorem q11EdgeS000G037082F01LogDown_exact : rdn (q11EdgeS000G037082F01LogArgument / pow2z q11EdgeS000G037082F01LogK) = q11EdgeS000G037082F01LogDown := by
  have hBridge1 : (16 : Rat) = N3.frac (16) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (16 : Int)
  have hInt2 : 0 ≤ (4 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 4 rfl
  have hInt3 : ((2 : Int) ^ 4) = 16 := rfl
  have hBridge4 : pow2z (4 : Int) = (16 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (4 : Int) = (16 : Rat) := hBridge4
  have hBridge6 : pow2z (4 : Int) = N3.frac (16) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS000G037082F01LogK = pow2z (4 : Int) := by simp only [q11EdgeS000G037082F01LogK]
  have hBridge8 : pow2z q11EdgeS000G037082F01LogK = N3.frac (16) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G037082F01LogArgument = N3.frac (23864112048546323447714314338688388264883161) (1565087686611913347569921368137354025000000) := rfl
  have hInt10 : (1565087686611913347569921368137354025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (25041402985790613561118741890197664400000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (16 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (23864112048546323447714314338688388264883161 : Int) * 1 * (25041402985790613561118741890197664400000000 : Int) = (23864112048546323447714314338688388264883161 : Int) * 1565087686611913347569921368137354025000000 * (16 : Int) := rfl
  have hBridge15 : (q11EdgeS000G037082F01LogArgument / pow2z q11EdgeS000G037082F01LogK) = N3.frac (23864112048546323447714314338688388264883161) (25041402985790613561118741890197664400000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (25041402985790613561118741890197664400000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : (1047819433232 : Int) * 25041402985790613561118741890197664400000000 ≤ (23864112048546323447714314338688388264883161 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 20788777499588865907193665893437268762279936 rfl
  have hInt18 : (23864112048546323447714314338688388264883161 : Int) * 1099511627776 < ((1047819433232 : Int)+1) * 25041402985790613561118741890197664400000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 4252625486201747653925075996760395637720063 rfl
  have hBridge19 : (rdn (q11EdgeS000G037082F01LogArgument / pow2z q11EdgeS000G037082F01LogK)) = N3.frac (1047819433232) 1099511627776 := root129_rdn_cert (1047819433232 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS000G037082F01LogDown = N3.frac (65488714577) (68719476736) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1047819433232 : Int) * 68719476736 = (65488714577 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn (q11EdgeS000G037082F01LogArgument / pow2z q11EdgeS000G037082F01LogK)) = q11EdgeS000G037082F01LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS000G037082F01LogUp_exact : rup (q11EdgeS000G037082F01LogArgument / pow2z q11EdgeS000G037082F01LogK) = q11EdgeS000G037082F01LogUp := by
  have hBridge1 : (16 : Rat) = N3.frac (16) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (16 : Int)
  have hInt2 : 0 ≤ (4 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 4 rfl
  have hInt3 : ((2 : Int) ^ 4) = 16 := rfl
  have hBridge4 : pow2z (4 : Int) = (16 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (4 : Int) = (16 : Rat) := hBridge4
  have hBridge6 : pow2z (4 : Int) = N3.frac (16) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS000G037082F01LogK = pow2z (4 : Int) := by simp only [q11EdgeS000G037082F01LogK]
  have hBridge8 : pow2z q11EdgeS000G037082F01LogK = N3.frac (16) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G037082F01LogArgument = N3.frac (23864112048546323447714314338688388264883161) (1565087686611913347569921368137354025000000) := rfl
  have hInt10 : (1565087686611913347569921368137354025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (25041402985790613561118741890197664400000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (16 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (23864112048546323447714314338688388264883161 : Int) * 1 * (25041402985790613561118741890197664400000000 : Int) = (23864112048546323447714314338688388264883161 : Int) * 1565087686611913347569921368137354025000000 * (16 : Int) := rfl
  have hBridge15 : (q11EdgeS000G037082F01LogArgument / pow2z q11EdgeS000G037082F01LogK) = N3.frac (23864112048546323447714314338688388264883161) (25041402985790613561118741890197664400000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (25041402985790613561118741890197664400000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : ((1047819433233 : Int)-1) * 25041402985790613561118741890197664400000000 < (23864112048546323447714314338688388264883161 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 20788777499588865907193665893437268762279935 rfl
  have hInt18 : (23864112048546323447714314338688388264883161 : Int) * 1099511627776 ≤ (1047819433233 : Int) * 25041402985790613561118741890197664400000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 4252625486201747653925075996760395637720064 rfl
  have hBridge19 : (rup (q11EdgeS000G037082F01LogArgument / pow2z q11EdgeS000G037082F01LogK)) = N3.frac (1047819433233) 1099511627776 := root129_rup_cert (1047819433233 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS000G037082F01LogUp = N3.frac (1047819433233) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1047819433233 : Int) * 1099511627776 = (1047819433233 : Int) * 1099511627776 := rfl
  have hBridge24 : (rup (q11EdgeS000G037082F01LogArgument / pow2z q11EdgeS000G037082F01LogK)) = q11EdgeS000G037082F01LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS000G037082F01LogY_exact : logCoordinate q11EdgeS000G037082F01LogDown = q11EdgeS000G037082F01LogY := by
  have hBridge1 : q11EdgeS000G037082F01LogDown = N3.frac (65488714577) (68719476736) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((65488714577 : Int) * 1 - (1 : Int) * 68719476736) * (68719476736 : Int) = (-3230762159 : Int) * 68719476736 * 1 := rfl
  have hBridge7 : (q11EdgeS000G037082F01LogDown - (1 : Rat)) = N3.frac (-3230762159) (68719476736) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : ((65488714577 : Int) * 1 + (1 : Int) * 68719476736) * (68719476736 : Int) = (134208191313 : Int) * 68719476736 * 1 := rfl
  have hBridge13 : (q11EdgeS000G037082F01LogDown + (1 : Rat)) = N3.frac (134208191313) (68719476736) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (134208191313 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (134208191313 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (-3230762159 : Int) * 68719476736 * (134208191313 : Int) = (-3230762159 : Int) * 68719476736 * (134208191313 : Int) := rfl
  have hBridge19 : ((q11EdgeS000G037082F01LogDown - (1 : Rat)) / (q11EdgeS000G037082F01LogDown + (1 : Rat))) = N3.frac (-3230762159) (134208191313) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS000G037082F01LogDown = ((q11EdgeS000G037082F01LogDown - (1 : Rat)) / (q11EdgeS000G037082F01LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS000G037082F01LogDown = N3.frac (-3230762159) (134208191313) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS000G037082F01LogY = N3.frac (-3230762159) (134208191313) := rfl
  have hInt23 : (134208191313 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (134208191313 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (-3230762159 : Int) * 134208191313 = (-3230762159 : Int) * 134208191313 := rfl
  have hBridge26 : logCoordinate q11EdgeS000G037082F01LogDown = q11EdgeS000G037082F01LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS000G037082F01LogH0 : Rat := ((104288599862904509856755898980445404010966505479368536417923752292883898321566716121061794224330249156678668711444 : Rat) / 104268451737842356768823606690718681697096388713618939359107711259443628387693047716209270474911913304144759996695)
def q11EdgeS000G037082F01LogH1 : Rat := ((1930299343524466919900031890363924575812102476161091571662442014075104547635222099090929629 : Rat) / 5788884408950635048517081170644590204947629520458699010402523188604397962377030268501513655)
def q11EdgeS000G037082F01LogH2 : Rat := ((64305280425862767600435791218865041089562724840553231922795418021024 : Rat) / 321393308730117674059061842658119067500456887933773457626092765521495)
def q11EdgeS000G037082F01LogH3 : Rat := ((510042696882765732176547235653622685941209745 : Rat) / 3568689633421684529487880059225184470347162571)
def q11EdgeS000G037082F01LogH4 : Rat := ((22024907243080792486132 : Rat) / 198130224770574895303659)
def q11EdgeS000G037082F01LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS000G037082F01LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS000G037082F01LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS000G037082F01LogP1 : Rat := ((10437824128026341281 : Rat) / 18011838615506808663969)
def q11EdgeS000G037082F01LogP2 : Rat := ((108948172527608851700769149799084720961 : Rat) / 324426330311062229953443641747744042758832961)
def q11EdgeS000G037082F01LogP3 : Rat := ((1137181863913052252855648292951670140853861931185640291041 : Rat) / 5843514704183957710164760775602164863644670689704971956838050282209)
def q11EdgeS000G037082F01LogP4 : Rat := ((11869704297105624126006880122213108618223408849909693034021255651319232763521 : Rat) / 105252443799102455427583294011719821908138718553794527461864057974625417497764186700027521)
def q11EdgeS000G037082F01LogP5 : Rat := ((123893885904867027283210492365423100530409567223992269104873945151029139224611849965616313210401 : Rat) / 1895790031597133759433156485285794212674479794793071624711049295626247788867146322112895826816580241893541090849)
def q11EdgeS000G037082F01LogP6 : Rat := ((1293182591612763693671130808147874745806424543067587254403657797398279656488526625001329547273802837999787184863681 : Rat) / 34146664098014126784557740148876451799861918764951748775532427833066931590264070386532584262474901378358710774054789737118584541919681)
theorem q11EdgeS000G037082F01LogH6_exact : hsum (q11EdgeS000G037082F01LogY ^ 2) 6 0 = q11EdgeS000G037082F01LogH6 := by
  have hBridge1 : q11EdgeS000G037082F01LogY = N3.frac (-3230762159) (134208191313) := rfl
  have hInt2 : (134208191313 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (134208191313 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (18011838615506808663969 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-3230762159 : Int) * (-3230762159 : Int) * (18011838615506808663969 : Int) = (10437824128026341281 : Int) * 134208191313 * 134208191313 := rfl
  have hBridge6 : (q11EdgeS000G037082F01LogY * q11EdgeS000G037082F01LogY) = N3.frac (10437824128026341281) (18011838615506808663969) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G037082F01LogY ^ 2) = (q11EdgeS000G037082F01LogY * q11EdgeS000G037082F01LogY) := pow_two q11EdgeS000G037082F01LogY
  have hBridge8 : (q11EdgeS000G037082F01LogY ^ 2) = N3.frac (10437824128026341281) (18011838615506808663969) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G037082F01LogH6 = N3.frac (0) (1) := rfl
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge14 : (0 : Rat) = q11EdgeS000G037082F01LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS000G037082F01LogH5_exact : hsum (q11EdgeS000G037082F01LogY ^ 2) 5 1 = q11EdgeS000G037082F01LogH5 := by
  have hBridge1 : q11EdgeS000G037082F01LogY = N3.frac (-3230762159) (134208191313) := rfl
  have hInt2 : (134208191313 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (134208191313 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (18011838615506808663969 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-3230762159 : Int) * (-3230762159 : Int) * (18011838615506808663969 : Int) = (10437824128026341281 : Int) * 134208191313 * 134208191313 := rfl
  have hBridge6 : (q11EdgeS000G037082F01LogY * q11EdgeS000G037082F01LogY) = N3.frac (10437824128026341281) (18011838615506808663969) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G037082F01LogY ^ 2) = (q11EdgeS000G037082F01LogY * q11EdgeS000G037082F01LogY) := pow_two q11EdgeS000G037082F01LogY
  have hBridge8 : (q11EdgeS000G037082F01LogY ^ 2) = N3.frac (10437824128026341281) (18011838615506808663969) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G037082F01LogH5 = N3.frac (1) (11) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G037082F01LogH6 = N3.frac (0) (1) := rfl
  have hInt19 : (18011838615506808663969 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (10437824128026341281 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 18011838615506808663969 * 1 := rfl
  have hBridge23 : ((q11EdgeS000G037082F01LogY ^ 2) * q11EdgeS000G037082F01LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS000G037082F01LogY ^ 2) * q11EdgeS000G037082F01LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS000G037082F01LogY ^ 2) * q11EdgeS000G037082F01LogH6)) = q11EdgeS000G037082F01LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G037082F01LogY ^ 2) 5 0 q11EdgeS000G037082F01LogH6 q11EdgeS000G037082F01LogH5 q11EdgeS000G037082F01LogH6_exact hBridge32
theorem q11EdgeS000G037082F01LogH4_exact : hsum (q11EdgeS000G037082F01LogY ^ 2) 4 2 = q11EdgeS000G037082F01LogH4 := by
  have hBridge1 : q11EdgeS000G037082F01LogY = N3.frac (-3230762159) (134208191313) := rfl
  have hInt2 : (134208191313 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (134208191313 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (18011838615506808663969 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-3230762159 : Int) * (-3230762159 : Int) * (18011838615506808663969 : Int) = (10437824128026341281 : Int) * 134208191313 * 134208191313 := rfl
  have hBridge6 : (q11EdgeS000G037082F01LogY * q11EdgeS000G037082F01LogY) = N3.frac (10437824128026341281) (18011838615506808663969) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G037082F01LogY ^ 2) = (q11EdgeS000G037082F01LogY * q11EdgeS000G037082F01LogY) := pow_two q11EdgeS000G037082F01LogY
  have hBridge8 : (q11EdgeS000G037082F01LogY ^ 2) = N3.frac (10437824128026341281) (18011838615506808663969) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G037082F01LogH4 = N3.frac (22024907243080792486132) (198130224770574895303659) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G037082F01LogH5 = N3.frac (1) (11) := rfl
  have hInt19 : (18011838615506808663969 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (198130224770574895303659 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (10437824128026341281 : Int) * (1 : Int) * (198130224770574895303659 : Int) = (10437824128026341281 : Int) * 18011838615506808663969 * 11 := rfl
  have hBridge23 : ((q11EdgeS000G037082F01LogY ^ 2) * q11EdgeS000G037082F01LogH5) = N3.frac (10437824128026341281) (198130224770574895303659) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (198130224770574895303659 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (198130224770574895303659 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 198130224770574895303659 + (10437824128026341281 : Int) * 9) * (198130224770574895303659 : Int) = (22024907243080792486132 : Int) * 9 * 198130224770574895303659 := rfl
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS000G037082F01LogY ^ 2) * q11EdgeS000G037082F01LogH5)) = N3.frac (22024907243080792486132) (198130224770574895303659) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (198130224770574895303659 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (198130224770574895303659 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (22024907243080792486132 : Int) * 198130224770574895303659 = (22024907243080792486132 : Int) * 198130224770574895303659 := rfl
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS000G037082F01LogY ^ 2) * q11EdgeS000G037082F01LogH5)) = q11EdgeS000G037082F01LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G037082F01LogY ^ 2) 4 1 q11EdgeS000G037082F01LogH5 q11EdgeS000G037082F01LogH4 q11EdgeS000G037082F01LogH5_exact hBridge32
theorem q11EdgeS000G037082F01LogH3_exact : hsum (q11EdgeS000G037082F01LogY ^ 2) 3 3 = q11EdgeS000G037082F01LogH3 := by
  have hBridge1 : q11EdgeS000G037082F01LogY = N3.frac (-3230762159) (134208191313) := rfl
  have hInt2 : (134208191313 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (134208191313 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (18011838615506808663969 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-3230762159 : Int) * (-3230762159 : Int) * (18011838615506808663969 : Int) = (10437824128026341281 : Int) * 134208191313 * 134208191313 := rfl
  have hBridge6 : (q11EdgeS000G037082F01LogY * q11EdgeS000G037082F01LogY) = N3.frac (10437824128026341281) (18011838615506808663969) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G037082F01LogY ^ 2) = (q11EdgeS000G037082F01LogY * q11EdgeS000G037082F01LogY) := pow_two q11EdgeS000G037082F01LogY
  have hBridge8 : (q11EdgeS000G037082F01LogY ^ 2) = N3.frac (10437824128026341281) (18011838615506808663969) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G037082F01LogH3 = N3.frac (510042696882765732176547235653622685941209745) (3568689633421684529487880059225184470347162571) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G037082F01LogH4 = N3.frac (22024907243080792486132) (198130224770574895303659) := rfl
  have hInt19 : (18011838615506808663969 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (198130224770574895303659 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (3568689633421684529487880059225184470347162571 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (10437824128026341281 : Int) * (22024907243080792486132 : Int) * (3568689633421684529487880059225184470347162571 : Int) = (229892108239370821135798621453475891615092 : Int) * 18011838615506808663969 * 198130224770574895303659 := rfl
  have hBridge23 : ((q11EdgeS000G037082F01LogY ^ 2) * q11EdgeS000G037082F01LogH4) = N3.frac (229892108239370821135798621453475891615092) (3568689633421684529487880059225184470347162571) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (3568689633421684529487880059225184470347162571 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (3568689633421684529487880059225184470347162571 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 3568689633421684529487880059225184470347162571 + (229892108239370821135798621453475891615092 : Int) * 7) * (3568689633421684529487880059225184470347162571 : Int) = (510042696882765732176547235653622685941209745 : Int) * 7 * 3568689633421684529487880059225184470347162571 := rfl
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS000G037082F01LogY ^ 2) * q11EdgeS000G037082F01LogH4)) = N3.frac (510042696882765732176547235653622685941209745) (3568689633421684529487880059225184470347162571) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (3568689633421684529487880059225184470347162571 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (3568689633421684529487880059225184470347162571 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (510042696882765732176547235653622685941209745 : Int) * 3568689633421684529487880059225184470347162571 = (510042696882765732176547235653622685941209745 : Int) * 3568689633421684529487880059225184470347162571 := rfl
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS000G037082F01LogY ^ 2) * q11EdgeS000G037082F01LogH4)) = q11EdgeS000G037082F01LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G037082F01LogY ^ 2) 3 2 q11EdgeS000G037082F01LogH4 q11EdgeS000G037082F01LogH3 q11EdgeS000G037082F01LogH4_exact hBridge32
theorem q11EdgeS000G037082F01LogH2_exact : hsum (q11EdgeS000G037082F01LogY ^ 2) 2 4 = q11EdgeS000G037082F01LogH2 := by
  have hBridge1 : q11EdgeS000G037082F01LogY = N3.frac (-3230762159) (134208191313) := rfl
  have hInt2 : (134208191313 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (134208191313 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (18011838615506808663969 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-3230762159 : Int) * (-3230762159 : Int) * (18011838615506808663969 : Int) = (10437824128026341281 : Int) * 134208191313 * 134208191313 := rfl
  have hBridge6 : (q11EdgeS000G037082F01LogY * q11EdgeS000G037082F01LogY) = N3.frac (10437824128026341281) (18011838615506808663969) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G037082F01LogY ^ 2) = (q11EdgeS000G037082F01LogY * q11EdgeS000G037082F01LogY) := pow_two q11EdgeS000G037082F01LogY
  have hBridge8 : (q11EdgeS000G037082F01LogY ^ 2) = N3.frac (10437824128026341281) (18011838615506808663969) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G037082F01LogH2 = N3.frac (64305280425862767600435791218865041089562724840553231922795418021024) (321393308730117674059061842658119067500456887933773457626092765521495) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G037082F01LogH3 = N3.frac (510042696882765732176547235653622685941209745) (3568689633421684529487880059225184470347162571) := rfl
  have hInt19 : (18011838615506808663969 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (3568689633421684529487880059225184470347162571 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (64278661746023534811812368531623813500091377586754691525218553104299 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (10437824128026341281 : Int) * (510042696882765732176547235653622685941209745 : Int) * (64278661746023534811812368531623813500091377586754691525218553104299 : Int) = (5323735967846557724684537448245517894269450759708079515372983345 : Int) * 18011838615506808663969 * 3568689633421684529487880059225184470347162571 := rfl
  have hBridge23 : ((q11EdgeS000G037082F01LogY ^ 2) * q11EdgeS000G037082F01LogH3) = N3.frac (5323735967846557724684537448245517894269450759708079515372983345) (64278661746023534811812368531623813500091377586754691525218553104299) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (64278661746023534811812368531623813500091377586754691525218553104299 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (321393308730117674059061842658119067500456887933773457626092765521495 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 64278661746023534811812368531623813500091377586754691525218553104299 + (5323735967846557724684537448245517894269450759708079515372983345 : Int) * 5) * (321393308730117674059061842658119067500456887933773457626092765521495 : Int) = (64305280425862767600435791218865041089562724840553231922795418021024 : Int) * 5 * 64278661746023534811812368531623813500091377586754691525218553104299 := rfl
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS000G037082F01LogY ^ 2) * q11EdgeS000G037082F01LogH3)) = N3.frac (64305280425862767600435791218865041089562724840553231922795418021024) (321393308730117674059061842658119067500456887933773457626092765521495) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (321393308730117674059061842658119067500456887933773457626092765521495 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (321393308730117674059061842658119067500456887933773457626092765521495 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (64305280425862767600435791218865041089562724840553231922795418021024 : Int) * 321393308730117674059061842658119067500456887933773457626092765521495 = (64305280425862767600435791218865041089562724840553231922795418021024 : Int) * 321393308730117674059061842658119067500456887933773457626092765521495 := rfl
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS000G037082F01LogY ^ 2) * q11EdgeS000G037082F01LogH3)) = q11EdgeS000G037082F01LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G037082F01LogY ^ 2) 2 3 q11EdgeS000G037082F01LogH3 q11EdgeS000G037082F01LogH2 q11EdgeS000G037082F01LogH3_exact hBridge32
theorem q11EdgeS000G037082F01LogH1_exact : hsum (q11EdgeS000G037082F01LogY ^ 2) 1 5 = q11EdgeS000G037082F01LogH1 := by
  have hBridge1 : q11EdgeS000G037082F01LogY = N3.frac (-3230762159) (134208191313) := rfl
  have hInt2 : (134208191313 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (134208191313 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (18011838615506808663969 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-3230762159 : Int) * (-3230762159 : Int) * (18011838615506808663969 : Int) = (10437824128026341281 : Int) * 134208191313 * 134208191313 := rfl
  have hBridge6 : (q11EdgeS000G037082F01LogY * q11EdgeS000G037082F01LogY) = N3.frac (10437824128026341281) (18011838615506808663969) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G037082F01LogY ^ 2) = (q11EdgeS000G037082F01LogY * q11EdgeS000G037082F01LogY) := pow_two q11EdgeS000G037082F01LogY
  have hBridge8 : (q11EdgeS000G037082F01LogY ^ 2) = N3.frac (10437824128026341281) (18011838615506808663969) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G037082F01LogH1 = N3.frac (1930299343524466919900031890363924575812102476161091571662442014075104547635222099090929629) (5788884408950635048517081170644590204947629520458699010402523188604397962377030268501513655) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G037082F01LogH2 = N3.frac (64305280425862767600435791218865041089562724840553231922795418021024) (321393308730117674059061842658119067500456887933773457626092765521495) := rfl
  have hInt19 : (18011838615506808663969 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (321393308730117674059061842658119067500456887933773457626092765521495 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (5788884408950635048517081170644590204947629520458699010402523188604397962377030268501513655 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (10437824128026341281 : Int) * (64305280425862767600435791218865041089562724840553231922795418021024 : Int) * (5788884408950635048517081170644590204947629520458699010402523188604397962377030268501513655 : Int) = (671207207588570394338166815727840829559302674858568194934284540305226842878676257091744 : Int) * 18011838615506808663969 * 321393308730117674059061842658119067500456887933773457626092765521495 := rfl
  have hBridge23 : ((q11EdgeS000G037082F01LogY ^ 2) * q11EdgeS000G037082F01LogH2) = N3.frac (671207207588570394338166815727840829559302674858568194934284540305226842878676257091744) (5788884408950635048517081170644590204947629520458699010402523188604397962377030268501513655) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (5788884408950635048517081170644590204947629520458699010402523188604397962377030268501513655 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (5788884408950635048517081170644590204947629520458699010402523188604397962377030268501513655 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 5788884408950635048517081170644590204947629520458699010402523188604397962377030268501513655 + (671207207588570394338166815727840829559302674858568194934284540305226842878676257091744 : Int) * 3) * (5788884408950635048517081170644590204947629520458699010402523188604397962377030268501513655 : Int) = (1930299343524466919900031890363924575812102476161091571662442014075104547635222099090929629 : Int) * 3 * 5788884408950635048517081170644590204947629520458699010402523188604397962377030268501513655 := rfl
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS000G037082F01LogY ^ 2) * q11EdgeS000G037082F01LogH2)) = N3.frac (1930299343524466919900031890363924575812102476161091571662442014075104547635222099090929629) (5788884408950635048517081170644590204947629520458699010402523188604397962377030268501513655) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (5788884408950635048517081170644590204947629520458699010402523188604397962377030268501513655 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (5788884408950635048517081170644590204947629520458699010402523188604397962377030268501513655 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1930299343524466919900031890363924575812102476161091571662442014075104547635222099090929629 : Int) * 5788884408950635048517081170644590204947629520458699010402523188604397962377030268501513655 = (1930299343524466919900031890363924575812102476161091571662442014075104547635222099090929629 : Int) * 5788884408950635048517081170644590204947629520458699010402523188604397962377030268501513655 := rfl
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS000G037082F01LogY ^ 2) * q11EdgeS000G037082F01LogH2)) = q11EdgeS000G037082F01LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G037082F01LogY ^ 2) 1 4 q11EdgeS000G037082F01LogH2 q11EdgeS000G037082F01LogH1 q11EdgeS000G037082F01LogH2_exact hBridge32
theorem q11EdgeS000G037082F01LogH0_exact : hsum (q11EdgeS000G037082F01LogY ^ 2) 0 6 = q11EdgeS000G037082F01LogH0 := by
  have hBridge1 : q11EdgeS000G037082F01LogY = N3.frac (-3230762159) (134208191313) := rfl
  have hInt2 : (134208191313 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (134208191313 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (18011838615506808663969 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-3230762159 : Int) * (-3230762159 : Int) * (18011838615506808663969 : Int) = (10437824128026341281 : Int) * 134208191313 * 134208191313 := rfl
  have hBridge6 : (q11EdgeS000G037082F01LogY * q11EdgeS000G037082F01LogY) = N3.frac (10437824128026341281) (18011838615506808663969) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G037082F01LogY ^ 2) = (q11EdgeS000G037082F01LogY * q11EdgeS000G037082F01LogY) := pow_two q11EdgeS000G037082F01LogY
  have hBridge8 : (q11EdgeS000G037082F01LogY ^ 2) = N3.frac (10437824128026341281) (18011838615506808663969) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G037082F01LogH0 = N3.frac (104288599862904509856755898980445404010966505479368536417923752292883898321566716121061794224330249156678668711444) (104268451737842356768823606690718681697096388713618939359107711259443628387693047716209270474911913304144759996695) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G037082F01LogH1 = N3.frac (1930299343524466919900031890363924575812102476161091571662442014075104547635222099090929629) (5788884408950635048517081170644590204947629520458699010402523188604397962377030268501513655) := rfl
  have hInt19 : (18011838615506808663969 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (5788884408950635048517081170644590204947629520458699010402523188604397962377030268501513655 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (104268451737842356768823606690718681697096388713618939359107711259443628387693047716209270474911913304144759996695 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (10437824128026341281 : Int) * (1930299343524466919900031890363924575812102476161091571662442014075104547635222099090929629 : Int) * (104268451737842356768823606690718681697096388713618939359107711259443628387693047716209270474911913304144759996695 : Int) = (20148125062153087932292289726722313870116765749597058816041033440269933873668404852523749418335852533908714749 : Int) * 18011838615506808663969 * 5788884408950635048517081170644590204947629520458699010402523188604397962377030268501513655 := rfl
  have hBridge23 : ((q11EdgeS000G037082F01LogY ^ 2) * q11EdgeS000G037082F01LogH1) = N3.frac (20148125062153087932292289726722313870116765749597058816041033440269933873668404852523749418335852533908714749) (104268451737842356768823606690718681697096388713618939359107711259443628387693047716209270474911913304144759996695) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (104268451737842356768823606690718681697096388713618939359107711259443628387693047716209270474911913304144759996695 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (104268451737842356768823606690718681697096388713618939359107711259443628387693047716209270474911913304144759996695 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 104268451737842356768823606690718681697096388713618939359107711259443628387693047716209270474911913304144759996695 + (20148125062153087932292289726722313870116765749597058816041033440269933873668404852523749418335852533908714749 : Int) * 1) * (104268451737842356768823606690718681697096388713618939359107711259443628387693047716209270474911913304144759996695 : Int) = (104288599862904509856755898980445404010966505479368536417923752292883898321566716121061794224330249156678668711444 : Int) * 1 * 104268451737842356768823606690718681697096388713618939359107711259443628387693047716209270474911913304144759996695 := rfl
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS000G037082F01LogY ^ 2) * q11EdgeS000G037082F01LogH1)) = N3.frac (104288599862904509856755898980445404010966505479368536417923752292883898321566716121061794224330249156678668711444) (104268451737842356768823606690718681697096388713618939359107711259443628387693047716209270474911913304144759996695) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (104268451737842356768823606690718681697096388713618939359107711259443628387693047716209270474911913304144759996695 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (104268451737842356768823606690718681697096388713618939359107711259443628387693047716209270474911913304144759996695 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (104288599862904509856755898980445404010966505479368536417923752292883898321566716121061794224330249156678668711444 : Int) * 104268451737842356768823606690718681697096388713618939359107711259443628387693047716209270474911913304144759996695 = (104288599862904509856755898980445404010966505479368536417923752292883898321566716121061794224330249156678668711444 : Int) * 104268451737842356768823606690718681697096388713618939359107711259443628387693047716209270474911913304144759996695 := rfl
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS000G037082F01LogY ^ 2) * q11EdgeS000G037082F01LogH1)) = q11EdgeS000G037082F01LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G037082F01LogY ^ 2) 0 5 q11EdgeS000G037082F01LogH1 q11EdgeS000G037082F01LogH0 q11EdgeS000G037082F01LogH1_exact hBridge32
theorem q11EdgeS000G037082F01LogP0_exact : (q11EdgeS000G037082F01LogY ^ 2) ^ (0 : Nat) = q11EdgeS000G037082F01LogP0 := by
  have hBridge1 : q11EdgeS000G037082F01LogP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS000G037082F01LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS000G037082F01LogP1_exact : (q11EdgeS000G037082F01LogY ^ 2) ^ (1 : Nat) = q11EdgeS000G037082F01LogP1 := by
  have hBridge1 : q11EdgeS000G037082F01LogP1 = N3.frac (10437824128026341281) (18011838615506808663969) := rfl
  have hBridge2 : q11EdgeS000G037082F01LogP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS000G037082F01LogY = N3.frac (-3230762159) (134208191313) := rfl
  have hInt4 : (134208191313 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (134208191313 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (18011838615506808663969 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-3230762159 : Int) * (-3230762159 : Int) * (18011838615506808663969 : Int) = (10437824128026341281 : Int) * 134208191313 * 134208191313 := rfl
  have hBridge8 : (q11EdgeS000G037082F01LogY * q11EdgeS000G037082F01LogY) = N3.frac (10437824128026341281) (18011838615506808663969) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G037082F01LogY ^ 2) = (q11EdgeS000G037082F01LogY * q11EdgeS000G037082F01LogY) := pow_two q11EdgeS000G037082F01LogY
  have hBridge10 : (q11EdgeS000G037082F01LogY ^ 2) = N3.frac (10437824128026341281) (18011838615506808663969) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (18011838615506808663969 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (18011838615506808663969 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) * (10437824128026341281 : Int) * (18011838615506808663969 : Int) = (10437824128026341281 : Int) * 1 * 18011838615506808663969 := rfl
  have hBridge15 : (q11EdgeS000G037082F01LogP0 * (q11EdgeS000G037082F01LogY ^ 2)) = N3.frac (10437824128026341281) (18011838615506808663969) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (18011838615506808663969 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (18011838615506808663969 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (10437824128026341281 : Int) * 18011838615506808663969 = (10437824128026341281 : Int) * 18011838615506808663969 := rfl
  have hBridge19 : (q11EdgeS000G037082F01LogP0 * (q11EdgeS000G037082F01LogY ^ 2)) = q11EdgeS000G037082F01LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G037082F01LogY ^ 2) 0 q11EdgeS000G037082F01LogP0 q11EdgeS000G037082F01LogP1 q11EdgeS000G037082F01LogP0_exact hBridge19
theorem q11EdgeS000G037082F01LogP2_exact : (q11EdgeS000G037082F01LogY ^ 2) ^ (2 : Nat) = q11EdgeS000G037082F01LogP2 := by
  have hBridge1 : q11EdgeS000G037082F01LogP2 = N3.frac (108948172527608851700769149799084720961) (324426330311062229953443641747744042758832961) := rfl
  have hBridge2 : q11EdgeS000G037082F01LogP1 = N3.frac (10437824128026341281) (18011838615506808663969) := rfl
  have hBridge3 : q11EdgeS000G037082F01LogY = N3.frac (-3230762159) (134208191313) := rfl
  have hInt4 : (134208191313 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (134208191313 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (18011838615506808663969 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-3230762159 : Int) * (-3230762159 : Int) * (18011838615506808663969 : Int) = (10437824128026341281 : Int) * 134208191313 * 134208191313 := rfl
  have hBridge8 : (q11EdgeS000G037082F01LogY * q11EdgeS000G037082F01LogY) = N3.frac (10437824128026341281) (18011838615506808663969) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G037082F01LogY ^ 2) = (q11EdgeS000G037082F01LogY * q11EdgeS000G037082F01LogY) := pow_two q11EdgeS000G037082F01LogY
  have hBridge10 : (q11EdgeS000G037082F01LogY ^ 2) = N3.frac (10437824128026341281) (18011838615506808663969) := hBridge9.trans hBridge8
  have hInt11 : (18011838615506808663969 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (18011838615506808663969 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (324426330311062229953443641747744042758832961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (10437824128026341281 : Int) * (10437824128026341281 : Int) * (324426330311062229953443641747744042758832961 : Int) = (108948172527608851700769149799084720961 : Int) * 18011838615506808663969 * 18011838615506808663969 := rfl
  have hBridge15 : (q11EdgeS000G037082F01LogP1 * (q11EdgeS000G037082F01LogY ^ 2)) = N3.frac (108948172527608851700769149799084720961) (324426330311062229953443641747744042758832961) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (324426330311062229953443641747744042758832961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (324426330311062229953443641747744042758832961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (108948172527608851700769149799084720961 : Int) * 324426330311062229953443641747744042758832961 = (108948172527608851700769149799084720961 : Int) * 324426330311062229953443641747744042758832961 := rfl
  have hBridge19 : (q11EdgeS000G037082F01LogP1 * (q11EdgeS000G037082F01LogY ^ 2)) = q11EdgeS000G037082F01LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G037082F01LogY ^ 2) 1 q11EdgeS000G037082F01LogP1 q11EdgeS000G037082F01LogP2 q11EdgeS000G037082F01LogP1_exact hBridge19
theorem q11EdgeS000G037082F01LogP3_exact : (q11EdgeS000G037082F01LogY ^ 2) ^ (3 : Nat) = q11EdgeS000G037082F01LogP3 := by
  have hBridge1 : q11EdgeS000G037082F01LogP3 = N3.frac (1137181863913052252855648292951670140853861931185640291041) (5843514704183957710164760775602164863644670689704971956838050282209) := rfl
  have hBridge2 : q11EdgeS000G037082F01LogP2 = N3.frac (108948172527608851700769149799084720961) (324426330311062229953443641747744042758832961) := rfl
  have hBridge3 : q11EdgeS000G037082F01LogY = N3.frac (-3230762159) (134208191313) := rfl
  have hInt4 : (134208191313 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (134208191313 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (18011838615506808663969 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-3230762159 : Int) * (-3230762159 : Int) * (18011838615506808663969 : Int) = (10437824128026341281 : Int) * 134208191313 * 134208191313 := rfl
  have hBridge8 : (q11EdgeS000G037082F01LogY * q11EdgeS000G037082F01LogY) = N3.frac (10437824128026341281) (18011838615506808663969) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G037082F01LogY ^ 2) = (q11EdgeS000G037082F01LogY * q11EdgeS000G037082F01LogY) := pow_two q11EdgeS000G037082F01LogY
  have hBridge10 : (q11EdgeS000G037082F01LogY ^ 2) = N3.frac (10437824128026341281) (18011838615506808663969) := hBridge9.trans hBridge8
  have hInt11 : (324426330311062229953443641747744042758832961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (18011838615506808663969 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (5843514704183957710164760775602164863644670689704971956838050282209 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (108948172527608851700769149799084720961 : Int) * (10437824128026341281 : Int) * (5843514704183957710164760775602164863644670689704971956838050282209 : Int) = (1137181863913052252855648292951670140853861931185640291041 : Int) * 324426330311062229953443641747744042758832961 * 18011838615506808663969 := rfl
  have hBridge15 : (q11EdgeS000G037082F01LogP2 * (q11EdgeS000G037082F01LogY ^ 2)) = N3.frac (1137181863913052252855648292951670140853861931185640291041) (5843514704183957710164760775602164863644670689704971956838050282209) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (5843514704183957710164760775602164863644670689704971956838050282209 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (5843514704183957710164760775602164863644670689704971956838050282209 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1137181863913052252855648292951670140853861931185640291041 : Int) * 5843514704183957710164760775602164863644670689704971956838050282209 = (1137181863913052252855648292951670140853861931185640291041 : Int) * 5843514704183957710164760775602164863644670689704971956838050282209 := rfl
  have hBridge19 : (q11EdgeS000G037082F01LogP2 * (q11EdgeS000G037082F01LogY ^ 2)) = q11EdgeS000G037082F01LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G037082F01LogY ^ 2) 2 q11EdgeS000G037082F01LogP2 q11EdgeS000G037082F01LogP3 q11EdgeS000G037082F01LogP2_exact hBridge19
theorem q11EdgeS000G037082F01LogP4_exact : (q11EdgeS000G037082F01LogY ^ 2) ^ (4 : Nat) = q11EdgeS000G037082F01LogP4 := by
  have hBridge1 : q11EdgeS000G037082F01LogP4 = N3.frac (11869704297105624126006880122213108618223408849909693034021255651319232763521) (105252443799102455427583294011719821908138718553794527461864057974625417497764186700027521) := rfl
  have hBridge2 : q11EdgeS000G037082F01LogP3 = N3.frac (1137181863913052252855648292951670140853861931185640291041) (5843514704183957710164760775602164863644670689704971956838050282209) := rfl
  have hBridge3 : q11EdgeS000G037082F01LogY = N3.frac (-3230762159) (134208191313) := rfl
  have hInt4 : (134208191313 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (134208191313 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (18011838615506808663969 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-3230762159 : Int) * (-3230762159 : Int) * (18011838615506808663969 : Int) = (10437824128026341281 : Int) * 134208191313 * 134208191313 := rfl
  have hBridge8 : (q11EdgeS000G037082F01LogY * q11EdgeS000G037082F01LogY) = N3.frac (10437824128026341281) (18011838615506808663969) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G037082F01LogY ^ 2) = (q11EdgeS000G037082F01LogY * q11EdgeS000G037082F01LogY) := pow_two q11EdgeS000G037082F01LogY
  have hBridge10 : (q11EdgeS000G037082F01LogY ^ 2) = N3.frac (10437824128026341281) (18011838615506808663969) := hBridge9.trans hBridge8
  have hInt11 : (5843514704183957710164760775602164863644670689704971956838050282209 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (18011838615506808663969 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (105252443799102455427583294011719821908138718553794527461864057974625417497764186700027521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1137181863913052252855648292951670140853861931185640291041 : Int) * (10437824128026341281 : Int) * (105252443799102455427583294011719821908138718553794527461864057974625417497764186700027521 : Int) = (11869704297105624126006880122213108618223408849909693034021255651319232763521 : Int) * 5843514704183957710164760775602164863644670689704971956838050282209 * 18011838615506808663969 := rfl
  have hBridge15 : (q11EdgeS000G037082F01LogP3 * (q11EdgeS000G037082F01LogY ^ 2)) = N3.frac (11869704297105624126006880122213108618223408849909693034021255651319232763521) (105252443799102455427583294011719821908138718553794527461864057974625417497764186700027521) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (105252443799102455427583294011719821908138718553794527461864057974625417497764186700027521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (105252443799102455427583294011719821908138718553794527461864057974625417497764186700027521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (11869704297105624126006880122213108618223408849909693034021255651319232763521 : Int) * 105252443799102455427583294011719821908138718553794527461864057974625417497764186700027521 = (11869704297105624126006880122213108618223408849909693034021255651319232763521 : Int) * 105252443799102455427583294011719821908138718553794527461864057974625417497764186700027521 := rfl
  have hBridge19 : (q11EdgeS000G037082F01LogP3 * (q11EdgeS000G037082F01LogY ^ 2)) = q11EdgeS000G037082F01LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G037082F01LogY ^ 2) 3 q11EdgeS000G037082F01LogP3 q11EdgeS000G037082F01LogP4 q11EdgeS000G037082F01LogP3_exact hBridge19
theorem q11EdgeS000G037082F01LogP5_exact : (q11EdgeS000G037082F01LogY ^ 2) ^ (5 : Nat) = q11EdgeS000G037082F01LogP5 := by
  have hBridge1 : q11EdgeS000G037082F01LogP5 = N3.frac (123893885904867027283210492365423100530409567223992269104873945151029139224611849965616313210401) (1895790031597133759433156485285794212674479794793071624711049295626247788867146322112895826816580241893541090849) := rfl
  have hBridge2 : q11EdgeS000G037082F01LogP4 = N3.frac (11869704297105624126006880122213108618223408849909693034021255651319232763521) (105252443799102455427583294011719821908138718553794527461864057974625417497764186700027521) := rfl
  have hBridge3 : q11EdgeS000G037082F01LogY = N3.frac (-3230762159) (134208191313) := rfl
  have hInt4 : (134208191313 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (134208191313 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (18011838615506808663969 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-3230762159 : Int) * (-3230762159 : Int) * (18011838615506808663969 : Int) = (10437824128026341281 : Int) * 134208191313 * 134208191313 := rfl
  have hBridge8 : (q11EdgeS000G037082F01LogY * q11EdgeS000G037082F01LogY) = N3.frac (10437824128026341281) (18011838615506808663969) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G037082F01LogY ^ 2) = (q11EdgeS000G037082F01LogY * q11EdgeS000G037082F01LogY) := pow_two q11EdgeS000G037082F01LogY
  have hBridge10 : (q11EdgeS000G037082F01LogY ^ 2) = N3.frac (10437824128026341281) (18011838615506808663969) := hBridge9.trans hBridge8
  have hInt11 : (105252443799102455427583294011719821908138718553794527461864057974625417497764186700027521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (18011838615506808663969 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1895790031597133759433156485285794212674479794793071624711049295626247788867146322112895826816580241893541090849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11869704297105624126006880122213108618223408849909693034021255651319232763521 : Int) * (10437824128026341281 : Int) * (1895790031597133759433156485285794212674479794793071624711049295626247788867146322112895826816580241893541090849 : Int) = (123893885904867027283210492365423100530409567223992269104873945151029139224611849965616313210401 : Int) * 105252443799102455427583294011719821908138718553794527461864057974625417497764186700027521 * 18011838615506808663969 := rfl
  have hBridge15 : (q11EdgeS000G037082F01LogP4 * (q11EdgeS000G037082F01LogY ^ 2)) = N3.frac (123893885904867027283210492365423100530409567223992269104873945151029139224611849965616313210401) (1895790031597133759433156485285794212674479794793071624711049295626247788867146322112895826816580241893541090849) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1895790031597133759433156485285794212674479794793071624711049295626247788867146322112895826816580241893541090849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1895790031597133759433156485285794212674479794793071624711049295626247788867146322112895826816580241893541090849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (123893885904867027283210492365423100530409567223992269104873945151029139224611849965616313210401 : Int) * 1895790031597133759433156485285794212674479794793071624711049295626247788867146322112895826816580241893541090849 = (123893885904867027283210492365423100530409567223992269104873945151029139224611849965616313210401 : Int) * 1895790031597133759433156485285794212674479794793071624711049295626247788867146322112895826816580241893541090849 := rfl
  have hBridge19 : (q11EdgeS000G037082F01LogP4 * (q11EdgeS000G037082F01LogY ^ 2)) = q11EdgeS000G037082F01LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G037082F01LogY ^ 2) 4 q11EdgeS000G037082F01LogP4 q11EdgeS000G037082F01LogP5 q11EdgeS000G037082F01LogP4_exact hBridge19
theorem q11EdgeS000G037082F01LogP6_exact : (q11EdgeS000G037082F01LogY ^ 2) ^ (6 : Nat) = q11EdgeS000G037082F01LogP6 := by
  have hBridge1 : q11EdgeS000G037082F01LogP6 = N3.frac (1293182591612763693671130808147874745806424543067587254403657797398279656488526625001329547273802837999787184863681) (34146664098014126784557740148876451799861918764951748775532427833066931590264070386532584262474901378358710774054789737118584541919681) := rfl
  have hBridge2 : q11EdgeS000G037082F01LogP5 = N3.frac (123893885904867027283210492365423100530409567223992269104873945151029139224611849965616313210401) (1895790031597133759433156485285794212674479794793071624711049295626247788867146322112895826816580241893541090849) := rfl
  have hBridge3 : q11EdgeS000G037082F01LogY = N3.frac (-3230762159) (134208191313) := rfl
  have hInt4 : (134208191313 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (134208191313 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (18011838615506808663969 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-3230762159 : Int) * (-3230762159 : Int) * (18011838615506808663969 : Int) = (10437824128026341281 : Int) * 134208191313 * 134208191313 := rfl
  have hBridge8 : (q11EdgeS000G037082F01LogY * q11EdgeS000G037082F01LogY) = N3.frac (10437824128026341281) (18011838615506808663969) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G037082F01LogY ^ 2) = (q11EdgeS000G037082F01LogY * q11EdgeS000G037082F01LogY) := pow_two q11EdgeS000G037082F01LogY
  have hBridge10 : (q11EdgeS000G037082F01LogY ^ 2) = N3.frac (10437824128026341281) (18011838615506808663969) := hBridge9.trans hBridge8
  have hInt11 : (1895790031597133759433156485285794212674479794793071624711049295626247788867146322112895826816580241893541090849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (18011838615506808663969 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (34146664098014126784557740148876451799861918764951748775532427833066931590264070386532584262474901378358710774054789737118584541919681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (123893885904867027283210492365423100530409567223992269104873945151029139224611849965616313210401 : Int) * (10437824128026341281 : Int) * (34146664098014126784557740148876451799861918764951748775532427833066931590264070386532584262474901378358710774054789737118584541919681 : Int) = (1293182591612763693671130808147874745806424543067587254403657797398279656488526625001329547273802837999787184863681 : Int) * 1895790031597133759433156485285794212674479794793071624711049295626247788867146322112895826816580241893541090849 * 18011838615506808663969 := rfl
  have hBridge15 : (q11EdgeS000G037082F01LogP5 * (q11EdgeS000G037082F01LogY ^ 2)) = N3.frac (1293182591612763693671130808147874745806424543067587254403657797398279656488526625001329547273802837999787184863681) (34146664098014126784557740148876451799861918764951748775532427833066931590264070386532584262474901378358710774054789737118584541919681) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (34146664098014126784557740148876451799861918764951748775532427833066931590264070386532584262474901378358710774054789737118584541919681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (34146664098014126784557740148876451799861918764951748775532427833066931590264070386532584262474901378358710774054789737118584541919681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1293182591612763693671130808147874745806424543067587254403657797398279656488526625001329547273802837999787184863681 : Int) * 34146664098014126784557740148876451799861918764951748775532427833066931590264070386532584262474901378358710774054789737118584541919681 = (1293182591612763693671130808147874745806424543067587254403657797398279656488526625001329547273802837999787184863681 : Int) * 34146664098014126784557740148876451799861918764951748775532427833066931590264070386532584262474901378358710774054789737118584541919681 := rfl
  have hBridge19 : (q11EdgeS000G037082F01LogP5 * (q11EdgeS000G037082F01LogY ^ 2)) = q11EdgeS000G037082F01LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G037082F01LogY ^ 2) 5 q11EdgeS000G037082F01LogP5 q11EdgeS000G037082F01LogP6 q11EdgeS000G037082F01LogP5_exact hBridge19
def q11EdgeS000G037082F01LogPositive : QI := ⟨((2995546741481 : Rat) / 1099511627776), ((2995546741483 : Rat) / 1099511627776)⟩
theorem q11EdgeS000G037082F01LogPositive_exact : logPos q11EdgeS000G037082F01LogArgument q11EdgeS000G037082F01LogK = q11EdgeS000G037082F01LogPositive := by
  refine q11LogPos082_exact q11EdgeS000G037082F01LogArgument q11EdgeS000G037082F01LogK q11EdgeS000G037082F01LogDown q11EdgeS000G037082F01LogUp q11EdgeS000G037082F01LogY q11EdgeS000G037082F01LogH0 q11EdgeS000G037082F01LogP6 q11EdgeS000G037082F01LogPositive
    q11EdgeS000G037082F01LogDown_exact q11EdgeS000G037082F01LogUp_exact q11EdgeS000G037082F01LogY_exact q11EdgeS000G037082F01LogH0_exact q11EdgeS000G037082F01LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G037082F01LogDown = N3.frac (65488714577) (68719476736) := rfl
  have hBridge5 : q11EdgeS000G037082F01LogUp = N3.frac (1047819433233) (1099511627776) := rfl
  have hBridge6 : q11EdgeS000G037082F01LogY = N3.frac (-3230762159) (134208191313) := rfl
  have hBridge7 : q11EdgeS000G037082F01LogH0 = N3.frac (104288599862904509856755898980445404010966505479368536417923752292883898321566716121061794224330249156678668711444) (104268451737842356768823606690718681697096388713618939359107711259443628387693047716209270474911913304144759996695) := rfl
  have hBridge8 : q11EdgeS000G037082F01LogP6 = N3.frac (1293182591612763693671130808147874745806424543067587254403657797398279656488526625001329547273802837999787184863681) (34146664098014126784557740148876451799861918764951748775532427833066931590264070386532584262474901378358710774054789737118584541919681) := rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : 0 < (68719476736 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 68719476735 rfl
  have hInt11 : (0 : Int) * 68719476736 < (65488714577 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 65488714576 rfl
  have hBridge12 : (0 : Rat) < q11EdgeS000G037082F01LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (134208191313 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 134208191312 rfl
  have hInt14 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt15 : (-3230762159 : Int) * 1 < (0 : Int) * 134208191313 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 3230762158 rfl
  have hBridge16 : q11EdgeS000G037082F01LogY < (0 : Rat) := by simpa only [hBridge6, hBridge1] using N3.lt hInt13 hInt14 hInt15
  have hBridge17 : (-q11EdgeS000G037082F01LogY) = N3.frac (3230762159) (134208191313) := (congrArg (fun a : Rat => -a) hBridge6).trans (N3.neg (-3230762159) (134208191313))
  have hInt18 : (134208191313 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (104268451737842356768823606690718681697096388713618939359107711259443628387693047716209270474911913304144759996695 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (13993680318742654339065079120698639654667063653078784582087273321680974656594386282617051503041140427545529905482911807710535 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (-3230762159 : Int) * (104288599862904509856755898980445404010966505479368536417923752292883898321566716121061794224330249156678668711444 : Int) * (13993680318742654339065079120698639654667063653078784582087273321680974656594386282617051503041140427545529905482911807710535 : Int) = (-336931662052164478275649468926049692244097406919210022674241468255138783677721360037821707680610926094439104995430565447596 : Int) * 134208191313 * 104268451737842356768823606690718681697096388713618939359107711259443628387693047716209270474911913304144759996695 := rfl
  have hBridge22 : (q11EdgeS000G037082F01LogY * q11EdgeS000G037082F01LogH0) = N3.frac (-336931662052164478275649468926049692244097406919210022674241468255138783677721360037821707680610926094439104995430565447596) (13993680318742654339065079120698639654667063653078784582087273321680974656594386282617051503041140427545529905482911807710535) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (13993680318742654339065079120698639654667063653078784582087273321680974656594386282617051503041140427545529905482911807710535 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (13993680318742654339065079120698639654667063653078784582087273321680974656594386282617051503041140427545529905482911807710535 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (2 : Int) * (-336931662052164478275649468926049692244097406919210022674241468255138783677721360037821707680610926094439104995430565447596 : Int) * (13993680318742654339065079120698639654667063653078784582087273321680974656594386282617051503041140427545529905482911807710535 : Int) = (-673863324104328956551298937852099384488194813838420045348482936510277567355442720075643415361221852188878209990861130895192 : Int) * 1 * 13993680318742654339065079120698639654667063653078784582087273321680974656594386282617051503041140427545529905482911807710535 := rfl
  have hBridge27 : ((2 : Rat) * (q11EdgeS000G037082F01LogY * q11EdgeS000G037082F01LogH0)) = N3.frac (-673863324104328956551298937852099384488194813838420045348482936510277567355442720075643415361221852188878209990861130895192) (13993680318742654339065079120698639654667063653078784582087273321680974656594386282617051503041140427545529905482911807710535) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge22).trans (N3.mul hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (134208191313 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (34146664098014126784557740148876451799861918764951748775532427833066931590264070386532584262474901378358710774054789737118584541919681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (4582762027967028510878562723995351945156491580589908978880569568055612782400043686625862927406524571047573253504379537783199971569721015927931153 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (3230762159 : Int) * (1293182591612763693671130808147874745806424543067587254403657797398279656488526625001329547273802837999787184863681 : Int) * (4582762027967028510878562723995351945156491580589908978880569568055612782400043686625862927406524571047573253504379537783199971569721015927931153 : Int) = (4177965381660067722921757205703242605023140352831626680958043723019650565882650637718278826020803821036519686910718148247279 : Int) * 134208191313 * 34146664098014126784557740148876451799861918764951748775532427833066931590264070386532584262474901378358710774054789737118584541919681 := rfl
  have hBridge32 : ((-q11EdgeS000G037082F01LogY) * q11EdgeS000G037082F01LogP6) = N3.frac (4177965381660067722921757205703242605023140352831626680958043723019650565882650637718278826020803821036519686910718148247279) (4582762027967028510878562723995351945156491580589908978880569568055612782400043686625862927406524571047573253504379537783199971569721015927931153) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge8).trans (N3.mul hInt28 hInt29 hInt30 hInt31)
  have hInt33 : (134208191313 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (134208191313 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (18011838615506808663969 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (-3230762159 : Int) * (-3230762159 : Int) * (18011838615506808663969 : Int) = (10437824128026341281 : Int) * 134208191313 * 134208191313 := rfl
  have hBridge37 : (q11EdgeS000G037082F01LogY * q11EdgeS000G037082F01LogY) = N3.frac (10437824128026341281) (18011838615506808663969) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt33 hInt34 hInt35 hInt36)
  have hBridge38 : (q11EdgeS000G037082F01LogY ^ 2) = (q11EdgeS000G037082F01LogY * q11EdgeS000G037082F01LogY) := pow_two q11EdgeS000G037082F01LogY
  have hBridge39 : (q11EdgeS000G037082F01LogY ^ 2) = N3.frac (10437824128026341281) (18011838615506808663969) := hBridge38.trans hBridge37
  have hInt40 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (18011838615506808663969 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : (18011838615506808663969 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt43 : ((1 : Int) * 18011838615506808663969 - (10437824128026341281 : Int) * 1) * (18011838615506808663969 : Int) = (18001400791378782322688 : Int) * 1 * 18011838615506808663969 := rfl
  have hBridge44 : ((1 : Rat) - (q11EdgeS000G037082F01LogY ^ 2)) = N3.frac (18001400791378782322688) (18011838615506808663969) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge39).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (4582762027967028510878562723995351945156491580589908978880569568055612782400043686625862927406524571047573253504379537783199971569721015927931153 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (18011838615506808663969 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (4580106326620285612341316223165663063925024907488300271839097648549093007650548275691393187072074490282113179924369400814077219797295314088493056 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt48 : (18001400791378782322688 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (4177965381660067722921757205703242605023140352831626680958043723019650565882650637718278826020803821036519686910718148247279 : Int) * 18011838615506808663969 * (4580106326620285612341316223165663063925024907488300271839097648549093007650548275691393187072074490282113179924369400814077219797295314088493056 : Int) = (4177965381660067722921757205703242605023140352831626680958043723019650565882650637718278826020803821036519686910718148247279 : Int) * 4582762027967028510878562723995351945156491580589908978880569568055612782400043686625862927406524571047573253504379537783199971569721015927931153 * (18001400791378782322688 : Int) := rfl
  have hBridge50 : (((-q11EdgeS000G037082F01LogY) * q11EdgeS000G037082F01LogP6) / ((1 : Rat) - (q11EdgeS000G037082F01LogY ^ 2))) = N3.frac (4177965381660067722921757205703242605023140352831626680958043723019650565882650637718278826020803821036519686910718148247279) (4580106326620285612341316223165663063925024907488300271839097648549093007650548275691393187072074490282113179924369400814077219797295314088493056) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge32 hBridge44).trans (N3.div hInt45 hInt48 hInt46 hInt47 hInt49)
  have hInt51 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt52 : (4580106326620285612341316223165663063925024907488300271839097648549093007650548275691393187072074490282113179924369400814077219797295314088493056 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt53 : (2290053163310142806170658111582831531962512453744150135919548824274546503825274137845696593536037245141056589962184700407038609898647657044246528 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (2 : Int) * (4177965381660067722921757205703242605023140352831626680958043723019650565882650637718278826020803821036519686910718148247279 : Int) * (2290053163310142806170658111582831531962512453744150135919548824274546503825274137845696593536037245141056589962184700407038609898647657044246528 : Int) = (4177965381660067722921757205703242605023140352831626680958043723019650565882650637718278826020803821036519686910718148247279 : Int) * 1 * 4580106326620285612341316223165663063925024907488300271839097648549093007650548275691393187072074490282113179924369400814077219797295314088493056 := rfl
  have hBridge55 : ((2 : Rat) * (((-q11EdgeS000G037082F01LogY) * q11EdgeS000G037082F01LogP6) / ((1 : Rat) - (q11EdgeS000G037082F01LogY ^ 2)))) = N3.frac (4177965381660067722921757205703242605023140352831626680958043723019650565882650637718278826020803821036519686910718148247279) (2290053163310142806170658111582831531962512453744150135919548824274546503825274137845696593536037245141056589962184700407038609898647657044246528) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge50).trans (N3.mul hInt51 hInt52 hInt53 hInt54)
  have hInt56 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge57 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt56
  have hBridge58 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge60 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hBridge61 : (q11EdgeS000G037082F01LogK : Rat) = (4 : Rat) := by simp only [q11EdgeS000G037082F01LogK, Int.cast_ofNat]
  have hBridge62 : (q11EdgeS000G037082F01LogK : Rat) = N3.frac (4) (1) := hBridge61.trans hBridge60
  have hInt63 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt64 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt65 : (0 : Int) * 1 ≤ (4 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 4 rfl
  have hBridge66 : (0 : Rat) ≤ (q11EdgeS000G037082F01LogK : Rat) := by simpa only [hBridge1, hBridge62] using N3.le hInt63 hInt64 hInt65
  have hInt67 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt68 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : ((1047819433233 : Int) * 68719476736 - (65488714577 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 68719476736 := rfl
  have hBridge71 : (q11EdgeS000G037082F01LogUp - q11EdgeS000G037082F01LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt67 hInt68 hInt69 hInt70)
  have hInt72 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt73 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (1047819433232 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (65488714577 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : (1 : Int) * 68719476736 * (1047819433232 : Int) = (1 : Int) * 1099511627776 * (65488714577 : Int) := rfl
  have hBridge77 : ((q11EdgeS000G037082F01LogUp - q11EdgeS000G037082F01LogDown) / q11EdgeS000G037082F01LogDown) = N3.frac (1) (1047819433232) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge71 hBridge4).trans (N3.div hInt72 hInt75 hInt73 hInt74 hInt76)
  have hInt78 : (13993680318742654339065079120698639654667063653078784582087273321680974656594386282617051503041140427545529905482911807710535 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt79 : (2290053163310142806170658111582831531962512453744150135919548824274546503825274137845696593536037245141056589962184700407038609898647657044246528 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt80 : (11450265816550714030853290557914157659812562268720750679597744121372732519126370689228482967680186225705282949810923502035193049493238285221232640 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt81 : ((-673863324104328956551298937852099384488194813838420045348482936510277567355442720075643415361221852188878209990861130895192 : Int) * 2290053163310142806170658111582831531962512453744150135919548824274546503825274137845696593536037245141056589962184700407038609898647657044246528 - (4177965381660067722921757205703242605023140352831626680958043723019650565882650637718278826020803821036519686910718148247279 : Int) * 13993680318742654339065079120698639654667063653078784582087273321680974656594386282617051503041140427545529905482911807710535) * (11450265816550714030853290557914157659812562268720750679597744121372732519126370689228482967680186225705282949810923502035193049493238285221232640 : Int) = (-551385626173309280023855808332225708925492823240629210308224297830312226027077497409250794479696590490679305149645672274698689039581373579950763 : Int) * 13993680318742654339065079120698639654667063653078784582087273321680974656594386282617051503041140427545529905482911807710535 * 2290053163310142806170658111582831531962512453744150135919548824274546503825274137845696593536037245141056589962184700407038609898647657044246528 := rfl
  have hBridge82 : (((2 : Rat) * (q11EdgeS000G037082F01LogY * q11EdgeS000G037082F01LogH0)) - ((2 : Rat) * (((-q11EdgeS000G037082F01LogY) * q11EdgeS000G037082F01LogP6) / ((1 : Rat) - (q11EdgeS000G037082F01LogY ^ 2))))) = N3.frac (-551385626173309280023855808332225708925492823240629210308224297830312226027077497409250794479696590490679305149645672274698689039581373579950763) (11450265816550714030853290557914157659812562268720750679597744121372732519126370689228482967680186225705282949810923502035193049493238285221232640) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge27 hBridge55).trans (N3.sub hInt78 hInt79 hInt80 hInt81)
  have hInt83 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt84 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt85 : (250000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt86 : (4 : Int) * (693147180559945309417 : Int) * (250000000000000000000 : Int) = (693147180559945309417 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge87 : ((q11EdgeS000G037082F01LogK : Rat) * L2.lo) = N3.frac (693147180559945309417) (250000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge58).trans (N3.mul hInt83 hInt84 hInt85 hInt86)
  have hInt88 : (11450265816550714030853290557914157659812562268720750679597744121372732519126370689228482967680186225705282949810923502035193049493238285221232640 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (250000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt90 : (1091982442526885417065934234420219198209053255912852352103971874367974521553647107050751015441912291117218298894016599849242501210521534464000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt91 : ((-551385626173309280023855808332225708925492823240629210308224297830312226027077497409250794479696590490679305149645672274698689039581373579950763 : Int) * 250000000000000000000 + (693147180559945309417 : Int) * 11450265816550714030853290557914157659812562268720750679597744121372732519126370689228482967680186225705282949810923502035193049493238285221232640) * (1091982442526885417065934234420219198209053255912852352103971874367974521553647107050751015441912291117218298894016599849242501210521534464000000000000000000000 : Int) = (2975033974022186307152486846746138650027065745649985902500772109103920394575965135852836666950191696528239001590285416010343815897200242765794561942088626443077 : Int) * 11450265816550714030853290557914157659812562268720750679597744121372732519126370689228482967680186225705282949810923502035193049493238285221232640 * 250000000000000000000 := rfl
  have hBridge92 : ((((2 : Rat) * (q11EdgeS000G037082F01LogY * q11EdgeS000G037082F01LogH0)) - ((2 : Rat) * (((-q11EdgeS000G037082F01LogY) * q11EdgeS000G037082F01LogP6) / ((1 : Rat) - (q11EdgeS000G037082F01LogY ^ 2))))) + ((q11EdgeS000G037082F01LogK : Rat) * L2.lo)) = N3.frac (2975033974022186307152486846746138650027065745649985902500772109103920394575965135852836666950191696528239001590285416010343815897200242765794561942088626443077) (1091982442526885417065934234420219198209053255912852352103971874367974521553647107050751015441912291117218298894016599849242501210521534464000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge82 hBridge87).trans (N3.add hInt88 hInt89 hInt90 hInt91)
  have hInt93 : (13993680318742654339065079120698639654667063653078784582087273321680974656594386282617051503041140427545529905482911807710535 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (2290053163310142806170658111582831531962512453744150135919548824274546503825274137845696593536037245141056589962184700407038609898647657044246528 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt95 : (3816755272183571343617763519304719219937520756240250226532581373790910839708790229742827655893395408568427649936974500678397683164412761740410880 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt96 : ((-673863324104328956551298937852099384488194813838420045348482936510277567355442720075643415361221852188878209990861130895192 : Int) * 2290053163310142806170658111582831531962512453744150135919548824274546503825274137845696593536037245141056589962184700407038609898647657044246528 + (4177965381660067722921757205703242605023140352831626680958043723019650565882650637718278826020803821036519686910718148247279 : Int) * 13993680318742654339065079120698639654667063653078784582087273321680974656594386282617051503041140427545529905482911807710535) * (3816755272183571343617763519304719219937520756240250226532581373790910839708790229742827655893395408568427649936974500678397683164412761740410880 : Int) = (-183795208724436426660692051505208343898758417061198928085997631433998653072499020059684762940290028037832172296479211354777830723491397365825991 : Int) * 13993680318742654339065079120698639654667063653078784582087273321680974656594386282617051503041140427545529905482911807710535 * 2290053163310142806170658111582831531962512453744150135919548824274546503825274137845696593536037245141056589962184700407038609898647657044246528 := rfl
  have hBridge97 : (((2 : Rat) * (q11EdgeS000G037082F01LogY * q11EdgeS000G037082F01LogH0)) + ((2 : Rat) * (((-q11EdgeS000G037082F01LogY) * q11EdgeS000G037082F01LogP6) / ((1 : Rat) - (q11EdgeS000G037082F01LogY ^ 2))))) = N3.frac (-183795208724436426660692051505208343898758417061198928085997631433998653072499020059684762940290028037832172296479211354777830723491397365825991) (3816755272183571343617763519304719219937520756240250226532581373790910839708790229742827655893395408568427649936974500678397683164412761740410880) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge27 hBridge55).trans (N3.add hInt93 hInt94 hInt95 hInt96)
  have hInt98 : (3816755272183571343617763519304719219937520756240250226532581373790910839708790229742827655893395408568427649936974500678397683164412761740410880 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (1047819433232 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt100 : (3816755272183571343617763519304719219937520756240250226532581373790910839708790229742827655893395408568427649936974500678397683164412761740410880 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt101 : ((-183795208724436426660692051505208343898758417061198928085997631433998653072499020059684762940290028037832172296479211354777830723491397365825991 : Int) * 1047819433232 + (1 : Int) * 3816755272183571343617763519304719219937520756240250226532581373790910839708790229742827655893395408568427649936974500678397683164412761740410880) * (3816755272183571343617763519304719219937520756240250226532581373790910839708790229742827655893395408568427649936974500678397683164412761740410880 : Int) = (-183795208720793857004953957188449737229724896213412032803674984798150539961321258005413385981439649280407363649276089627805765432523579883422151 : Int) * 3816755272183571343617763519304719219937520756240250226532581373790910839708790229742827655893395408568427649936974500678397683164412761740410880 * 1047819433232 := rfl
  have hBridge102 : ((((2 : Rat) * (q11EdgeS000G037082F01LogY * q11EdgeS000G037082F01LogH0)) + ((2 : Rat) * (((-q11EdgeS000G037082F01LogY) * q11EdgeS000G037082F01LogP6) / ((1 : Rat) - (q11EdgeS000G037082F01LogY ^ 2))))) + ((q11EdgeS000G037082F01LogUp - q11EdgeS000G037082F01LogDown) / q11EdgeS000G037082F01LogDown)) = N3.frac (-183795208720793857004953957188449737229724896213412032803674984798150539961321258005413385981439649280407363649276089627805765432523579883422151) (3816755272183571343617763519304719219937520756240250226532581373790910839708790229742827655893395408568427649936974500678397683164412761740410880) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge97 hBridge77).trans (N3.add hInt98 hInt99 hInt100 hInt101)
  have hInt103 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt105 : (125000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt106 : (4 : Int) * (693147180559945309418 : Int) * (125000000000000000000 : Int) = (346573590279972654709 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge107 : ((q11EdgeS000G037082F01LogK : Rat) * L2.hi) = N3.frac (346573590279972654709) (125000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge59).trans (N3.mul hInt103 hInt104 hInt105 hInt106)
  have hInt108 : (3816755272183571343617763519304719219937520756240250226532581373790910839708790229742827655893395408568427649936974500678397683164412761740410880 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (125000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt110 : (363994147508961805688644744806739732736351085304284117367990624789324840517882369016917005147304097039072766298005533283080833736840511488000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt111 : ((-183795208720793857004953957188449737229724896213412032803674984798150539961321258005413385981439649280407363649276089627805765432523579883422151 : Int) * 125000000000000000000 + (346573590279972654709 : Int) * 3816755272183571343617763519304719219937520756240250226532581373790910839708790229742827655893395408568427649936974500678397683164412761740410880) * (363994147508961805688644744806739732736351085304284117367990624789324840517882369016917005147304097039072766298005533283080833736840511488000000000000000000000 : Int) = (991677991341076151566252882581388796624105333008411595647905532305026624218316932767192273949035810127077692012401878105123052454741183774365840531280777891561 : Int) * 3816755272183571343617763519304719219937520756240250226532581373790910839708790229742827655893395408568427649936974500678397683164412761740410880 * 125000000000000000000 := rfl
  have hBridge112 : (((((2 : Rat) * (q11EdgeS000G037082F01LogY * q11EdgeS000G037082F01LogH0)) + ((2 : Rat) * (((-q11EdgeS000G037082F01LogY) * q11EdgeS000G037082F01LogP6) / ((1 : Rat) - (q11EdgeS000G037082F01LogY ^ 2))))) + ((q11EdgeS000G037082F01LogUp - q11EdgeS000G037082F01LogDown) / q11EdgeS000G037082F01LogDown)) + ((q11EdgeS000G037082F01LogK : Rat) * L2.hi)) = N3.frac (991677991341076151566252882581388796624105333008411595647905532305026624218316932767192273949035810127077692012401878105123052454741183774365840531280777891561) (363994147508961805688644744806739732736351085304284117367990624789324840517882369016917005147304097039072766298005533283080833736840511488000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge102 hBridge107).trans (N3.add hInt108 hInt109 hInt110 hInt111)
  have hInt113 : 0 < (1091982442526885417065934234420219198209053255912852352103971874367974521553647107050751015441912291117218298894016599849242501210521534464000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt114 : (2995546741481 : Int) * 1091982442526885417065934234420219198209053255912852352103971874367974521553647107050751015441912291117218298894016599849242501210521534464000000000000000000000 ≤ (2975033974022186307152486846746138650027065745649985902500772109103920394575965135852836666950191696528239001590285416010343815897200242765794561942088626443077 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 161193687852160665744345676958292672848731356756947997014197401286034750517837264591376873416736324386438539645010323193924248225907233770725505683589276106752 rfl
  have hInt115 : (2975033974022186307152486846746138650027065745649985902500772109103920394575965135852836666950191696528239001590285416010343815897200242765794561942088626443077 : Int) * 1099511627776 < ((2995546741481 : Int)+1) * 1091982442526885417065934234420219198209053255912852352103971874367974521553647107050751015441912291117218298894016599849242501210521534464000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 930788754674724751321588557461926525360321899155904355089774473081939771035809842459374142025175966730779759249006276655318252984614300693274494316410723893247 rfl
  have hBridge116 : (rdn ((((2 : Rat) * (q11EdgeS000G037082F01LogY * q11EdgeS000G037082F01LogH0)) - ((2 : Rat) * (((-q11EdgeS000G037082F01LogY) * q11EdgeS000G037082F01LogP6) / ((1 : Rat) - (q11EdgeS000G037082F01LogY ^ 2))))) + ((q11EdgeS000G037082F01LogK : Rat) * L2.lo))) = N3.frac (2995546741481) 1099511627776 := root129_rdn_cert (2995546741481 : Int) hInt113 hBridge92 hInt114 hInt115
  have hInt117 : 0 < (363994147508961805688644744806739732736351085304284117367990624789324840517882369016917005147304097039072766298005533283080833736840511488000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt118 : ((2995546741483 : Int)-1) * 363994147508961805688644744806739732736351085304284117367990624789324840517882369016917005147304097039072766298005533283080833736840511488000000000000000000000 < (991677991341076151566252882581388796624105333008411595647905532305026624218316932767192273949035810127077692012401878105123052454741183774365840531280777891561 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 71688196769782481382344348463811301778672394611370812188258189158058482314718676234273956195309039894998793104892866893903854729557679462964745649748323598335 rfl
  have hInt119 : (991677991341076151566252882581388796624105333008411595647905532305026624218316932767192273949035810127077692012401878105123052454741183774365840531280777891561 : Int) * 1099511627776 ≤ (2995546741483 : Int) * 363994147508961805688644744806739732736351085304284117367990624789324840517882369016917005147304097039072766298005533283080833736840511488000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 292305950739179324306300396342928430957678690692913305179732435631266358203163692782643048951995057144073973193112666389176979007282832025035254350251676401664 rfl
  have hBridge120 : (rup (((((2 : Rat) * (q11EdgeS000G037082F01LogY * q11EdgeS000G037082F01LogH0)) + ((2 : Rat) * (((-q11EdgeS000G037082F01LogY) * q11EdgeS000G037082F01LogP6) / ((1 : Rat) - (q11EdgeS000G037082F01LogY ^ 2))))) + ((q11EdgeS000G037082F01LogUp - q11EdgeS000G037082F01LogDown) / q11EdgeS000G037082F01LogDown)) + ((q11EdgeS000G037082F01LogK : Rat) * L2.hi))) = N3.frac (2995546741483) 1099511627776 := root129_rup_cert (2995546741483 : Int) hInt117 hBridge112 hInt118 hInt119
  have hBridge121 : q11EdgeS000G037082F01LogPositive.lo = N3.frac (2995546741481) (1099511627776) := rfl
  have hBridge122 : q11EdgeS000G037082F01LogPositive.hi = N3.frac (2995546741483) (1099511627776) := rfl
  have hInt123 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt124 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt125 : (2995546741481 : Int) * 1099511627776 = (2995546741481 : Int) * 1099511627776 := rfl
  have hBridge126 : (rdn ((((2 : Rat) * (q11EdgeS000G037082F01LogY * q11EdgeS000G037082F01LogH0)) - ((2 : Rat) * (((-q11EdgeS000G037082F01LogY) * q11EdgeS000G037082F01LogP6) / ((1 : Rat) - (q11EdgeS000G037082F01LogY ^ 2))))) + ((q11EdgeS000G037082F01LogK : Rat) * L2.lo))) = q11EdgeS000G037082F01LogPositive.lo := by simpa only [hBridge116, hBridge121] using N3.eq hInt123 hInt124 hInt125
  have hInt127 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt128 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt129 : (2995546741483 : Int) * 1099511627776 = (2995546741483 : Int) * 1099511627776 := rfl
  have hBridge130 : (rup (((((2 : Rat) * (q11EdgeS000G037082F01LogY * q11EdgeS000G037082F01LogH0)) + ((2 : Rat) * (((-q11EdgeS000G037082F01LogY) * q11EdgeS000G037082F01LogP6) / ((1 : Rat) - (q11EdgeS000G037082F01LogY ^ 2))))) + ((q11EdgeS000G037082F01LogUp - q11EdgeS000G037082F01LogDown) / q11EdgeS000G037082F01LogDown)) + ((q11EdgeS000G037082F01LogK : Rat) * L2.hi))) = q11EdgeS000G037082F01LogPositive.hi := by simpa only [hBridge120, hBridge122] using N3.eq hInt127 hInt128 hInt129
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge66, abs_of_neg hBridge16]
  exact ⟨hBridge126, hBridge130⟩
def q11EdgeS000G037082F01LogValue : QI := ⟨((2995546741481 : Rat) / 1099511627776), ((2995546741483 : Rat) / 1099511627776)⟩
theorem q11EdgeS000G037082F01LogValue_exact : logI q11EdgeS000G037082F01LogArgument = q11EdgeS000G037082F01LogValue := by
  refine q11LogI082_exact q11EdgeS000G037082F01LogArgument q11EdgeS000G037082F01LogK q11EdgeS000G037082F01LogPositive q11EdgeS000G037082F01LogValue q11EdgeS000G037082F01LogK_exact q11EdgeS000G037082F01LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G037082F01LogArgument = N3.frac (23864112048546323447714314338688388264883161) (1565087686611913347569921368137354025000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (1565087686611913347569921368137354025000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1565087686611913347569921368137354024999999 rfl
  have hInt7 : (0 : Int) * 1565087686611913347569921368137354025000000 < (23864112048546323447714314338688388264883161 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 23864112048546323447714314338688388264883160 rfl
  have hBridge8 : (0 : Rat) < q11EdgeS000G037082F01LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS000G037082F01LogPositive.lo = N3.frac (2995546741481) (1099511627776) := rfl
  have hBridge10 : q11EdgeS000G037082F01LogPositive.hi = N3.frac (2995546741483) (1099511627776) := rfl
  have hBridge11 : q11EdgeS000G037082F01LogValue.lo = N3.frac (2995546741481) (1099511627776) := rfl
  have hBridge12 : q11EdgeS000G037082F01LogValue.hi = N3.frac (2995546741483) (1099511627776) := rfl
  have hInt13 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (2995546741481 : Int) * 1099511627776 = (2995546741481 : Int) * 1099511627776 := rfl
  have hBridge16 : q11EdgeS000G037082F01LogPositive.lo = q11EdgeS000G037082F01LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (2995546741483 : Int) * 1099511627776 = (2995546741483 : Int) * 1099511627776 := rfl
  have hBridge20 : q11EdgeS000G037082F01LogPositive.hi = q11EdgeS000G037082F01LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS000G037082F01AtanMagnitude : Rat := ((4884396565774777249381 : Rat) / 82354336825000000000)
def q11EdgeS000G037082F01AtanReduced : Rat := ((82354336825000000000 : Rat) / 4884396565774777249381)
def q11EdgeS000G037082F01AtanRatio : Rat := ((82354336825000000000 : Rat) / 4884396565774777249381)
def q11EdgeS000G037082F01AtanDown : Rat := ((9269266911 : Rat) / 549755813888)
def q11EdgeS000G037082F01AtanUp : Rat := ((18538533823 : Rat) / 1099511627776)
def q11EdgeS000G037082F01AtanIndex : Nat := 0
theorem q11EdgeS000G037082F01AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS000G037082F01AtanArgument = q11EdgeS000G037082F01AtanMagnitude := by
  have hBridge1 : q11EdgeS000G037082F01AtanArgument = N3.frac (4884396565774777249381) (82354336825000000000) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (82354336825000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 82354336824999999999 rfl
  have hInt5 : (0 : Int) * 82354336825000000000 ≤ (4884396565774777249381 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 4884396565774777249381 rfl
  have hBridge6 : (0 : Rat) ≤ q11EdgeS000G037082F01AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS000G037082F01AtanMagnitude = N3.frac (4884396565774777249381) (82354336825000000000) := rfl
  have hInt8 : (82354336825000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (82354336825000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (4884396565774777249381 : Int) * 82354336825000000000 = (4884396565774777249381 : Int) * 82354336825000000000 := rfl
  have hBridge11 : q11EdgeS000G037082F01AtanArgument = q11EdgeS000G037082F01AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS000G037082F01AtanReduced_exact : q11AtanPArg082 q11EdgeS000G037082F01AtanMagnitude = q11EdgeS000G037082F01AtanReduced := by
  have hBridge1 : q11EdgeS000G037082F01AtanMagnitude = N3.frac (4884396565774777249381) (82354336825000000000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (82354336825000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 82354336824999999999 rfl
  have hInt5 : (1 : Int) * 82354336825000000000 < (4884396565774777249381 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 4802042228949777249380 rfl
  have hBridge6 : (1 : Rat) < q11EdgeS000G037082F01AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (82354336825000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4884396565774777249381 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (4884396565774777249381 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) * 82354336825000000000 * (4884396565774777249381 : Int) = (82354336825000000000 : Int) * 1 * (4884396565774777249381 : Int) := rfl
  have hBridge12 : ((1 : Rat) / q11EdgeS000G037082F01AtanMagnitude) = N3.frac (82354336825000000000) (4884396565774777249381) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS000G037082F01AtanReduced = N3.frac (82354336825000000000) (4884396565774777249381) := rfl
  have hInt14 : (4884396565774777249381 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (4884396565774777249381 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (82354336825000000000 : Int) * 4884396565774777249381 = (82354336825000000000 : Int) * 4884396565774777249381 := rfl
  have hBridge17 : ((1 : Rat) / q11EdgeS000G037082F01AtanMagnitude) = q11EdgeS000G037082F01AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS000G037082F01AtanIndex_exact : atIdx q11EdgeS000G037082F01AtanReduced = q11EdgeS000G037082F01AtanIndex := by
  have hBridge1 : q11EdgeS000G037082F01AtanReduced = N3.frac (82354336825000000000) (4884396565774777249381) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (4884396565774777249381 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 4884396565774777249380 rfl
  have hInt11 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt12 : (82354336825000000000 : Int) * 8 < (1 : Int) * 4884396565774777249381 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 4225561871174777249380 rfl
  have hBridge13 : q11EdgeS000G037082F01AtanReduced < ((1 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge9] using N3.lt hInt10 hInt11 hInt12
  simp only [atIdx, if_pos hBridge13, q11EdgeS000G037082F01AtanIndex]
theorem q11EdgeS000G037082F01AtanRatio_exact : (q11EdgeS000G037082F01AtanReduced - (q11EdgeS000G037082F01AtanIndex : Rat) / 4) / (1 + q11EdgeS000G037082F01AtanReduced * ((q11EdgeS000G037082F01AtanIndex : Rat) / 4)) = q11EdgeS000G037082F01AtanRatio := by
  have hBridge1 : q11EdgeS000G037082F01AtanReduced = N3.frac (82354336825000000000) (4884396565774777249381) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge3 : (q11EdgeS000G037082F01AtanIndex : Rat) = (0 : Rat) := by simp only [q11EdgeS000G037082F01AtanIndex, Nat.cast_zero]
  have hBridge4 : (q11EdgeS000G037082F01AtanIndex : Rat) = N3.frac (0) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (0 : Int) * 1 * (1 : Int) = (0 : Int) * 1 * (4 : Int) := rfl
  have hBridge11 : ((q11EdgeS000G037082F01AtanIndex : Rat) / (4 : Rat)) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (4884396565774777249381 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (4884396565774777249381 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : ((82354336825000000000 : Int) * 1 - (0 : Int) * 4884396565774777249381) * (4884396565774777249381 : Int) = (82354336825000000000 : Int) * 4884396565774777249381 * 1 := rfl
  have hBridge16 : (q11EdgeS000G037082F01AtanReduced - ((q11EdgeS000G037082F01AtanIndex : Rat) / (4 : Rat))) = N3.frac (82354336825000000000) (4884396565774777249381) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (4884396565774777249381 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (82354336825000000000 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 4884396565774777249381 * 1 := rfl
  have hBridge22 : (q11EdgeS000G037082F01AtanReduced * ((q11EdgeS000G037082F01AtanIndex : Rat) / (4 : Rat))) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : ((1 : Int) * 1 + (0 : Int) * 1) * (1 : Int) = (1 : Int) * 1 * 1 := rfl
  have hBridge27 : ((1 : Rat) + (q11EdgeS000G037082F01AtanReduced * ((q11EdgeS000G037082F01AtanIndex : Rat) / (4 : Rat)))) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (4884396565774777249381 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (4884396565774777249381 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (82354336825000000000 : Int) * 1 * (4884396565774777249381 : Int) = (82354336825000000000 : Int) * 4884396565774777249381 * (1 : Int) := rfl
  have hBridge33 : ((q11EdgeS000G037082F01AtanReduced - ((q11EdgeS000G037082F01AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS000G037082F01AtanReduced * ((q11EdgeS000G037082F01AtanIndex : Rat) / (4 : Rat))))) = N3.frac (82354336825000000000) (4884396565774777249381) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS000G037082F01AtanRatio = N3.frac (82354336825000000000) (4884396565774777249381) := rfl
  have hInt35 : (4884396565774777249381 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (4884396565774777249381 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (82354336825000000000 : Int) * 4884396565774777249381 = (82354336825000000000 : Int) * 4884396565774777249381 := rfl
  have hBridge38 : ((q11EdgeS000G037082F01AtanReduced - ((q11EdgeS000G037082F01AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS000G037082F01AtanReduced * ((q11EdgeS000G037082F01AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS000G037082F01AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS000G037082F01AtanDown_exact : rdn q11EdgeS000G037082F01AtanRatio = q11EdgeS000G037082F01AtanDown := by
  have hBridge1 : q11EdgeS000G037082F01AtanRatio = N3.frac (82354336825000000000) (4884396565774777249381) := rfl
  have hInt2 : 0 < (4884396565774777249381 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : (18538533822 : Int) * 4884396565774777249381 ≤ (82354336825000000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2192373979034202935818 rfl
  have hInt4 : (82354336825000000000 : Int) * 1099511627776 < ((18538533822 : Int)+1) * 4884396565774777249381 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2692022586740574313562 rfl
  have hBridge5 : (rdn q11EdgeS000G037082F01AtanRatio) = N3.frac (18538533822) 1099511627776 := root129_rdn_cert (18538533822 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS000G037082F01AtanDown = N3.frac (9269266911) (549755813888) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (18538533822 : Int) * 549755813888 = (9269266911 : Int) * 1099511627776 := rfl
  have hBridge10 : (rdn q11EdgeS000G037082F01AtanRatio) = q11EdgeS000G037082F01AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS000G037082F01AtanUp_exact : rup q11EdgeS000G037082F01AtanRatio = q11EdgeS000G037082F01AtanUp := by
  have hBridge1 : q11EdgeS000G037082F01AtanRatio = N3.frac (82354336825000000000) (4884396565774777249381) := rfl
  have hInt2 : 0 < (4884396565774777249381 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : ((18538533823 : Int)-1) * 4884396565774777249381 < (82354336825000000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2192373979034202935817 rfl
  have hInt4 : (82354336825000000000 : Int) * 1099511627776 ≤ (18538533823 : Int) * 4884396565774777249381 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2692022586740574313563 rfl
  have hBridge5 : (rup q11EdgeS000G037082F01AtanRatio) = N3.frac (18538533823) 1099511627776 := root129_rup_cert (18538533823 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS000G037082F01AtanUp = N3.frac (18538533823) (1099511627776) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (18538533823 : Int) * 1099511627776 = (18538533823 : Int) * 1099511627776 := rfl
  have hBridge10 : (rup q11EdgeS000G037082F01AtanRatio) = q11EdgeS000G037082F01AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS000G037082F01AtanH0 : Rat := ((970773448141662975454051512095933807306593380174725494216962910463741269774778130391738782651089763441023247539119514653 : Rat) / (385 * 2 ^ 390))
def q11EdgeS000G037082F01AtanH1 : Rat := ((3211776438688926287290641730170978423700383429052112003590640212751399202288437309152611935816041 : Rat) / (1155 * 2 ^ 312))
def q11EdgeS000G037082F01AtanH2 : Rat := ((2125306319193871828017155914644761423803322815095078669912095195426842013 : Rat) / (385 * 2 ^ 234))
def q11EdgeS000G037082F01AtanH3 : Rat := ((1004560260798850742898117996720154162072622175111 : Rat) / (77 * 2 ^ 156))
def q11EdgeS000G037082F01AtanH4 : Rat := ((3323772730158623995104695 : Rat) / (99 * 2 ^ 78))
def q11EdgeS000G037082F01AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS000G037082F01AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS000G037082F01AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS000G037082F01AtanP1 : Rat := ((85919309067359481921 : Rat) / (1 * 2 ^ 78))
def q11EdgeS000G037082F01AtanP2 : Rat := ((7382127670612441287037924982665525850241 : Rat) / (1 * 2 ^ 156))
def q11EdgeS000G037082F01AtanP3 : Rat := ((634267308906056857552501753176364038685556930368266792992961 : Rat) / (1 * 2 ^ 234))
def q11EdgeS000G037082F01AtanP4 : Rat := ((54495808945221868442961241037907567487716417525756915036558773898663005959758081 : Rat) / (1 * 2 ^ 312))
def q11EdgeS000G037082F01AtanP5 : Rat := ((4682242251640291245724078270476949139812118649626445257813950061506175280406213562703868710653153601 : Rat) / (1 * 2 ^ 390))
def q11EdgeS000G037082F01AtanP6 : Rat := ((402295019146931352690468540422820189335382627832328192193920912592333032475005160444324019259056140360780389088195547521 : Rat) / (1 * 2 ^ 468))
theorem q11EdgeS000G037082F01AtanH6_exact : hsum (-q11EdgeS000G037082F01AtanDown ^ 2) 6 0 = q11EdgeS000G037082F01AtanH6 := by
  have hBridge1 : q11EdgeS000G037082F01AtanDown = N3.frac (9269266911) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (9269266911 : Int) * (9269266911 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (85919309067359481921 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS000G037082F01AtanDown * q11EdgeS000G037082F01AtanDown) = N3.frac (85919309067359481921) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G037082F01AtanDown ^ 2) = (q11EdgeS000G037082F01AtanDown * q11EdgeS000G037082F01AtanDown) := pow_two q11EdgeS000G037082F01AtanDown
  have hBridge8 : (q11EdgeS000G037082F01AtanDown ^ 2) = N3.frac (85919309067359481921) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G037082F01AtanDown ^ 2)) = N3.frac (-85919309067359481921) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (85919309067359481921) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G037082F01AtanH6 = N3.frac (0) (1) := rfl
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge15 : (0 : Rat) = q11EdgeS000G037082F01AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS000G037082F01AtanH5_exact : hsum (-q11EdgeS000G037082F01AtanDown ^ 2) 5 1 = q11EdgeS000G037082F01AtanH5 := by
  have hBridge1 : q11EdgeS000G037082F01AtanDown = N3.frac (9269266911) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (9269266911 : Int) * (9269266911 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (85919309067359481921 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS000G037082F01AtanDown * q11EdgeS000G037082F01AtanDown) = N3.frac (85919309067359481921) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G037082F01AtanDown ^ 2) = (q11EdgeS000G037082F01AtanDown * q11EdgeS000G037082F01AtanDown) := pow_two q11EdgeS000G037082F01AtanDown
  have hBridge8 : (q11EdgeS000G037082F01AtanDown ^ 2) = N3.frac (85919309067359481921) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G037082F01AtanDown ^ 2)) = N3.frac (-85919309067359481921) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (85919309067359481921) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G037082F01AtanH5 = N3.frac (1) (11) := rfl
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G037082F01AtanH6 = N3.frac (0) (1) := rfl
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (-85919309067359481921 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS000G037082F01AtanDown ^ 2)) * q11EdgeS000G037082F01AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS000G037082F01AtanDown ^ 2)) * q11EdgeS000G037082F01AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS000G037082F01AtanDown ^ 2)) * q11EdgeS000G037082F01AtanH6)) = q11EdgeS000G037082F01AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G037082F01AtanDown ^ 2) 5 0 q11EdgeS000G037082F01AtanH6 q11EdgeS000G037082F01AtanH5 q11EdgeS000G037082F01AtanH6_exact hBridge33
private theorem root158SharedFracBridge_4f75faebfbce1648 : q11EdgeS000G037082F01AtanH4 = N3.frac (3323772730158623995104695) (((99 * 2 ^ 78 : Nat) : Int)) := by simp only [q11EdgeS000G037082F01AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G037082F01AtanH4_exact : hsum (-q11EdgeS000G037082F01AtanDown ^ 2) 4 2 = q11EdgeS000G037082F01AtanH4 := by
  have hBridge1 : q11EdgeS000G037082F01AtanDown = N3.frac (9269266911) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (9269266911 : Int) * (9269266911 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (85919309067359481921 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS000G037082F01AtanDown * q11EdgeS000G037082F01AtanDown) = N3.frac (85919309067359481921) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G037082F01AtanDown ^ 2) = (q11EdgeS000G037082F01AtanDown * q11EdgeS000G037082F01AtanDown) := pow_two q11EdgeS000G037082F01AtanDown
  have hBridge8 : (q11EdgeS000G037082F01AtanDown ^ 2) = N3.frac (85919309067359481921) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G037082F01AtanDown ^ 2)) = N3.frac (-85919309067359481921) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (85919309067359481921) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G037082F01AtanH4 = N3.frac (3323772730158623995104695) (((99 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_4f75faebfbce1648
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G037082F01AtanH5 = N3.frac (1) (11) := rfl
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (((11 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-85919309067359481921 : Int) * (1 : Int) * (((11 * 2 ^ 78 : Nat) : Int) : Int) = (-85919309067359481921 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS000G037082F01AtanDown ^ 2)) * q11EdgeS000G037082F01AtanH5) = N3.frac (-85919309067359481921) (((11 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 78 : Nat) : Int) + (-85919309067359481921 : Int) * 9) * (((99 * 2 ^ 78 : Nat) : Int) : Int) = (3323772730158623995104695 : Int) * 9 * ((11 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS000G037082F01AtanDown ^ 2)) * q11EdgeS000G037082F01AtanH5)) = N3.frac (3323772730158623995104695) (((99 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (3323772730158623995104695 : Int) * ((99 * 2 ^ 78 : Nat) : Int) = (3323772730158623995104695 : Int) * ((99 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS000G037082F01AtanDown ^ 2)) * q11EdgeS000G037082F01AtanH5)) = q11EdgeS000G037082F01AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G037082F01AtanDown ^ 2) 4 1 q11EdgeS000G037082F01AtanH5 q11EdgeS000G037082F01AtanH4 q11EdgeS000G037082F01AtanH5_exact hBridge33
private theorem root158SharedFracBridge_d7fc0e67863d8d97 : q11EdgeS000G037082F01AtanH3 = N3.frac (1004560260798850742898117996720154162072622175111) (((77 * 2 ^ 156 : Nat) : Int)) := by simp only [q11EdgeS000G037082F01AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G037082F01AtanH3_exact : hsum (-q11EdgeS000G037082F01AtanDown ^ 2) 3 3 = q11EdgeS000G037082F01AtanH3 := by
  have hBridge1 : q11EdgeS000G037082F01AtanDown = N3.frac (9269266911) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (9269266911 : Int) * (9269266911 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (85919309067359481921 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS000G037082F01AtanDown * q11EdgeS000G037082F01AtanDown) = N3.frac (85919309067359481921) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G037082F01AtanDown ^ 2) = (q11EdgeS000G037082F01AtanDown * q11EdgeS000G037082F01AtanDown) := pow_two q11EdgeS000G037082F01AtanDown
  have hBridge8 : (q11EdgeS000G037082F01AtanDown ^ 2) = N3.frac (85919309067359481921) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G037082F01AtanDown ^ 2)) = N3.frac (-85919309067359481921) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (85919309067359481921) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G037082F01AtanH3 = N3.frac (1004560260798850742898117996720154162072622175111) (((77 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_d7fc0e67863d8d97
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G037082F01AtanH4 = N3.frac (3323772730158623995104695) (((99 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_4f75faebfbce1648
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((11 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-85919309067359481921 : Int) * (3323772730158623995104695 : Int) * (((11 * 2 ^ 156 : Nat) : Int) : Int) = (-31730695163573338130760824612916277261635455 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((99 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS000G037082F01AtanDown ^ 2)) * q11EdgeS000G037082F01AtanH4) = N3.frac (-31730695163573338130760824612916277261635455) (((11 * 2 ^ 156 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((77 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 156 : Nat) : Int) + (-31730695163573338130760824612916277261635455 : Int) * 7) * (((77 * 2 ^ 156 : Nat) : Int) : Int) = (1004560260798850742898117996720154162072622175111 : Int) * 7 * ((11 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS000G037082F01AtanDown ^ 2)) * q11EdgeS000G037082F01AtanH4)) = N3.frac (1004560260798850742898117996720154162072622175111) (((77 * 2 ^ 156 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((77 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt31 : (((77 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt32 : (1004560260798850742898117996720154162072622175111 : Int) * ((77 * 2 ^ 156 : Nat) : Int) = (1004560260798850742898117996720154162072622175111 : Int) * ((77 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS000G037082F01AtanDown ^ 2)) * q11EdgeS000G037082F01AtanH4)) = q11EdgeS000G037082F01AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G037082F01AtanDown ^ 2) 3 2 q11EdgeS000G037082F01AtanH4 q11EdgeS000G037082F01AtanH3 q11EdgeS000G037082F01AtanH4_exact hBridge33
private theorem root158SharedFracBridge_4becfa6db7a416e9 : q11EdgeS000G037082F01AtanH2 = N3.frac (2125306319193871828017155914644761423803322815095078669912095195426842013) (((385 * 2 ^ 234 : Nat) : Int)) := by simp only [q11EdgeS000G037082F01AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G037082F01AtanH2_exact : hsum (-q11EdgeS000G037082F01AtanDown ^ 2) 2 4 = q11EdgeS000G037082F01AtanH2 := by
  have hBridge1 : q11EdgeS000G037082F01AtanDown = N3.frac (9269266911) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (9269266911 : Int) * (9269266911 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (85919309067359481921 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS000G037082F01AtanDown * q11EdgeS000G037082F01AtanDown) = N3.frac (85919309067359481921) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G037082F01AtanDown ^ 2) = (q11EdgeS000G037082F01AtanDown * q11EdgeS000G037082F01AtanDown) := pow_two q11EdgeS000G037082F01AtanDown
  have hBridge8 : (q11EdgeS000G037082F01AtanDown ^ 2) = N3.frac (85919309067359481921) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G037082F01AtanDown ^ 2)) = N3.frac (-85919309067359481921) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (85919309067359481921) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G037082F01AtanH2 = N3.frac (2125306319193871828017155914644761423803322815095078669912095195426842013) (((385 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_4becfa6db7a416e9
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G037082F01AtanH3 = N3.frac (1004560260798850742898117996720154162072622175111) (((77 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_d7fc0e67863d8d97
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((77 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt22 : (((77 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt23 : (-85919309067359481921 : Int) * (1004560260798850742898117996720154162072622175111 : Int) * (((77 * 2 ^ 234 : Nat) : Int) : Int) = (-86311123524363702549778187312483110323749666680077815592453100668231 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((77 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS000G037082F01AtanDown ^ 2)) * q11EdgeS000G037082F01AtanH3) = N3.frac (-86311123524363702549778187312483110323749666680077815592453100668231) (((77 * 2 ^ 234 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((77 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt27 : (((385 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt28 : ((1 : Int) * ((77 * 2 ^ 234 : Nat) : Int) + (-86311123524363702549778187312483110323749666680077815592453100668231 : Int) * 5) * (((385 * 2 ^ 234 : Nat) : Int) : Int) = (2125306319193871828017155914644761423803322815095078669912095195426842013 : Int) * 5 * ((77 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS000G037082F01AtanDown ^ 2)) * q11EdgeS000G037082F01AtanH3)) = N3.frac (2125306319193871828017155914644761423803322815095078669912095195426842013) (((385 * 2 ^ 234 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((385 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt31 : (((385 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt32 : (2125306319193871828017155914644761423803322815095078669912095195426842013 : Int) * ((385 * 2 ^ 234 : Nat) : Int) = (2125306319193871828017155914644761423803322815095078669912095195426842013 : Int) * ((385 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS000G037082F01AtanDown ^ 2)) * q11EdgeS000G037082F01AtanH3)) = q11EdgeS000G037082F01AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G037082F01AtanDown ^ 2) 2 3 q11EdgeS000G037082F01AtanH3 q11EdgeS000G037082F01AtanH2 q11EdgeS000G037082F01AtanH3_exact hBridge33
private theorem root158SharedFracBridge_e99c7fb87c091abf : q11EdgeS000G037082F01AtanH1 = N3.frac (3211776438688926287290641730170978423700383429052112003590640212751399202288437309152611935816041) (((1155 * 2 ^ 312 : Nat) : Int)) := by simp only [q11EdgeS000G037082F01AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G037082F01AtanH1_exact : hsum (-q11EdgeS000G037082F01AtanDown ^ 2) 1 5 = q11EdgeS000G037082F01AtanH1 := by
  have hBridge1 : q11EdgeS000G037082F01AtanDown = N3.frac (9269266911) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (9269266911 : Int) * (9269266911 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (85919309067359481921 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS000G037082F01AtanDown * q11EdgeS000G037082F01AtanDown) = N3.frac (85919309067359481921) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G037082F01AtanDown ^ 2) = (q11EdgeS000G037082F01AtanDown * q11EdgeS000G037082F01AtanDown) := pow_two q11EdgeS000G037082F01AtanDown
  have hBridge8 : (q11EdgeS000G037082F01AtanDown ^ 2) = N3.frac (85919309067359481921) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G037082F01AtanDown ^ 2)) = N3.frac (-85919309067359481921) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (85919309067359481921) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G037082F01AtanH1 = N3.frac (3211776438688926287290641730170978423700383429052112003590640212751399202288437309152611935816041) (((1155 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_e99c7fb87c091abf
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G037082F01AtanH2 = N3.frac (2125306319193871828017155914644761423803322815095078669912095195426842013) (((385 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_4becfa6db7a416e9
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((385 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt22 : (((385 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt23 : (-85919309067359481921 : Int) * (2125306319193871828017155914644761423803322815095078669912095195426842013 : Int) * (((385 * 2 ^ 312 : Nat) : Int) : Int) = (-182604850501630437082127541024853717113389674440942070842610087495310728784714343452796746973 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((385 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS000G037082F01AtanDown ^ 2)) * q11EdgeS000G037082F01AtanH2) = N3.frac (-182604850501630437082127541024853717113389674440942070842610087495310728784714343452796746973) (((385 * 2 ^ 312 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((385 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt27 : (((1155 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt28 : ((1 : Int) * ((385 * 2 ^ 312 : Nat) : Int) + (-182604850501630437082127541024853717113389674440942070842610087495310728784714343452796746973 : Int) * 3) * (((1155 * 2 ^ 312 : Nat) : Int) : Int) = (3211776438688926287290641730170978423700383429052112003590640212751399202288437309152611935816041 : Int) * 3 * ((385 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS000G037082F01AtanDown ^ 2)) * q11EdgeS000G037082F01AtanH2)) = N3.frac (3211776438688926287290641730170978423700383429052112003590640212751399202288437309152611935816041) (((1155 * 2 ^ 312 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((1155 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt31 : (((1155 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt32 : (3211776438688926287290641730170978423700383429052112003590640212751399202288437309152611935816041 : Int) * ((1155 * 2 ^ 312 : Nat) : Int) = (3211776438688926287290641730170978423700383429052112003590640212751399202288437309152611935816041 : Int) * ((1155 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS000G037082F01AtanDown ^ 2)) * q11EdgeS000G037082F01AtanH2)) = q11EdgeS000G037082F01AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G037082F01AtanDown ^ 2) 1 4 q11EdgeS000G037082F01AtanH2 q11EdgeS000G037082F01AtanH1 q11EdgeS000G037082F01AtanH2_exact hBridge33
private theorem root158SharedFracBridge_792ce60bbfa16f50 : q11EdgeS000G037082F01AtanH0 = N3.frac (970773448141662975454051512095933807306593380174725494216962910463741269774778130391738782651089763441023247539119514653) (((385 * 2 ^ 390 : Nat) : Int)) := by simp only [q11EdgeS000G037082F01AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G037082F01AtanH0_exact : hsum (-q11EdgeS000G037082F01AtanDown ^ 2) 0 6 = q11EdgeS000G037082F01AtanH0 := by
  have hBridge1 : q11EdgeS000G037082F01AtanDown = N3.frac (9269266911) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (9269266911 : Int) * (9269266911 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (85919309067359481921 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS000G037082F01AtanDown * q11EdgeS000G037082F01AtanDown) = N3.frac (85919309067359481921) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G037082F01AtanDown ^ 2) = (q11EdgeS000G037082F01AtanDown * q11EdgeS000G037082F01AtanDown) := pow_two q11EdgeS000G037082F01AtanDown
  have hBridge8 : (q11EdgeS000G037082F01AtanDown ^ 2) = N3.frac (85919309067359481921) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G037082F01AtanDown ^ 2)) = N3.frac (-85919309067359481921) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (85919309067359481921) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G037082F01AtanH0 = N3.frac (970773448141662975454051512095933807306593380174725494216962910463741269774778130391738782651089763441023247539119514653) (((385 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_792ce60bbfa16f50
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G037082F01AtanH1 = N3.frac (3211776438688926287290641730170978423700383429052112003590640212751399202288437309152611935816041) (((1155 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_e99c7fb87c091abf
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((1155 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt22 : (((385 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt23 : (-85919309067359481921 : Int) * (3211776438688926287290641730170978423700383429052112003590640212751399202288437309152611935816041 : Int) * (((385 * 2 ^ 390 : Nat) : Int) : Int) = (-91984537496992336504035971604836850571395449543111681283039016873314674913139073508737869274557948452066142040431587 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((1155 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS000G037082F01AtanDown ^ 2)) * q11EdgeS000G037082F01AtanH1) = N3.frac (-91984537496992336504035971604836850571395449543111681283039016873314674913139073508737869274557948452066142040431587) (((385 * 2 ^ 390 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((385 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt27 : (((385 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt28 : ((1 : Int) * ((385 * 2 ^ 390 : Nat) : Int) + (-91984537496992336504035971604836850571395449543111681283039016873314674913139073508737869274557948452066142040431587 : Int) * 1) * (((385 * 2 ^ 390 : Nat) : Int) : Int) = (970773448141662975454051512095933807306593380174725494216962910463741269774778130391738782651089763441023247539119514653 : Int) * 1 * ((385 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS000G037082F01AtanDown ^ 2)) * q11EdgeS000G037082F01AtanH1)) = N3.frac (970773448141662975454051512095933807306593380174725494216962910463741269774778130391738782651089763441023247539119514653) (((385 * 2 ^ 390 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((385 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt31 : (((385 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt32 : (970773448141662975454051512095933807306593380174725494216962910463741269774778130391738782651089763441023247539119514653 : Int) * ((385 * 2 ^ 390 : Nat) : Int) = (970773448141662975454051512095933807306593380174725494216962910463741269774778130391738782651089763441023247539119514653 : Int) * ((385 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS000G037082F01AtanDown ^ 2)) * q11EdgeS000G037082F01AtanH1)) = q11EdgeS000G037082F01AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G037082F01AtanDown ^ 2) 0 5 q11EdgeS000G037082F01AtanH1 q11EdgeS000G037082F01AtanH0 q11EdgeS000G037082F01AtanH1_exact hBridge33
theorem q11EdgeS000G037082F01AtanP0_exact : (q11EdgeS000G037082F01AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS000G037082F01AtanP0 := by
  have hBridge1 : q11EdgeS000G037082F01AtanP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS000G037082F01AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_09738736180e6b56 : q11EdgeS000G037082F01AtanP1 = N3.frac (85919309067359481921) (((1 * 2 ^ 78 : Nat) : Int)) := by simp only [q11EdgeS000G037082F01AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G037082F01AtanP1_exact : (q11EdgeS000G037082F01AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS000G037082F01AtanP1 := by
  have hBridge1 : q11EdgeS000G037082F01AtanP1 = N3.frac (85919309067359481921) (((1 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_09738736180e6b56
  have hBridge2 : q11EdgeS000G037082F01AtanP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS000G037082F01AtanDown = N3.frac (9269266911) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (9269266911 : Int) * (9269266911 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (85919309067359481921 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS000G037082F01AtanDown * q11EdgeS000G037082F01AtanDown) = N3.frac (85919309067359481921) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G037082F01AtanDown ^ 2) = (q11EdgeS000G037082F01AtanDown * q11EdgeS000G037082F01AtanDown) := pow_two q11EdgeS000G037082F01AtanDown
  have hBridge10 : (q11EdgeS000G037082F01AtanDown ^ 2) = N3.frac (85919309067359481921) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (85919309067359481921 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (85919309067359481921 : Int) * 1 * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G037082F01AtanP0 * (q11EdgeS000G037082F01AtanDown ^ 2)) = N3.frac (85919309067359481921) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (85919309067359481921 : Int) * ((1 * 2 ^ 78 : Nat) : Int) = (85919309067359481921 : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G037082F01AtanP0 * (q11EdgeS000G037082F01AtanDown ^ 2)) = q11EdgeS000G037082F01AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G037082F01AtanDown ^ 2) 0 q11EdgeS000G037082F01AtanP0 q11EdgeS000G037082F01AtanP1 q11EdgeS000G037082F01AtanP0_exact hBridge19
private theorem root158SharedFracBridge_4a96699a6eac4f4b : q11EdgeS000G037082F01AtanP2 = N3.frac (7382127670612441287037924982665525850241) (((1 * 2 ^ 156 : Nat) : Int)) := by simp only [q11EdgeS000G037082F01AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G037082F01AtanP2_exact : (q11EdgeS000G037082F01AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS000G037082F01AtanP2 := by
  have hBridge1 : q11EdgeS000G037082F01AtanP2 = N3.frac (7382127670612441287037924982665525850241) (((1 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_4a96699a6eac4f4b
  have hBridge2 : q11EdgeS000G037082F01AtanP1 = N3.frac (85919309067359481921) (((1 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_09738736180e6b56
  have hBridge3 : q11EdgeS000G037082F01AtanDown = N3.frac (9269266911) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (9269266911 : Int) * (9269266911 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (85919309067359481921 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS000G037082F01AtanDown * q11EdgeS000G037082F01AtanDown) = N3.frac (85919309067359481921) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G037082F01AtanDown ^ 2) = (q11EdgeS000G037082F01AtanDown * q11EdgeS000G037082F01AtanDown) := pow_two q11EdgeS000G037082F01AtanDown
  have hBridge10 : (q11EdgeS000G037082F01AtanDown ^ 2) = N3.frac (85919309067359481921) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (85919309067359481921 : Int) * (85919309067359481921 : Int) * (((1 * 2 ^ 156 : Nat) : Int) : Int) = (7382127670612441287037924982665525850241 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G037082F01AtanP1 * (q11EdgeS000G037082F01AtanDown ^ 2)) = N3.frac (7382127670612441287037924982665525850241) (((1 * 2 ^ 156 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (7382127670612441287037924982665525850241 : Int) * ((1 * 2 ^ 156 : Nat) : Int) = (7382127670612441287037924982665525850241 : Int) * ((1 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G037082F01AtanP1 * (q11EdgeS000G037082F01AtanDown ^ 2)) = q11EdgeS000G037082F01AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G037082F01AtanDown ^ 2) 1 q11EdgeS000G037082F01AtanP1 q11EdgeS000G037082F01AtanP2 q11EdgeS000G037082F01AtanP1_exact hBridge19
private theorem root158SharedFracBridge_98bd979c5c469801 : q11EdgeS000G037082F01AtanP3 = N3.frac (634267308906056857552501753176364038685556930368266792992961) (((1 * 2 ^ 234 : Nat) : Int)) := by simp only [q11EdgeS000G037082F01AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G037082F01AtanP3_exact : (q11EdgeS000G037082F01AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS000G037082F01AtanP3 := by
  have hBridge1 : q11EdgeS000G037082F01AtanP3 = N3.frac (634267308906056857552501753176364038685556930368266792992961) (((1 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_98bd979c5c469801
  have hBridge2 : q11EdgeS000G037082F01AtanP2 = N3.frac (7382127670612441287037924982665525850241) (((1 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_4a96699a6eac4f4b
  have hBridge3 : q11EdgeS000G037082F01AtanDown = N3.frac (9269266911) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (9269266911 : Int) * (9269266911 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (85919309067359481921 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS000G037082F01AtanDown * q11EdgeS000G037082F01AtanDown) = N3.frac (85919309067359481921) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G037082F01AtanDown ^ 2) = (q11EdgeS000G037082F01AtanDown * q11EdgeS000G037082F01AtanDown) := pow_two q11EdgeS000G037082F01AtanDown
  have hBridge10 : (q11EdgeS000G037082F01AtanDown ^ 2) = N3.frac (85919309067359481921) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (7382127670612441287037924982665525850241 : Int) * (85919309067359481921 : Int) * (((1 * 2 ^ 234 : Nat) : Int) : Int) = (634267308906056857552501753176364038685556930368266792992961 : Int) * ((1 * 2 ^ 156 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G037082F01AtanP2 * (q11EdgeS000G037082F01AtanDown ^ 2)) = N3.frac (634267308906056857552501753176364038685556930368266792992961) (((1 * 2 ^ 234 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (634267308906056857552501753176364038685556930368266792992961 : Int) * ((1 * 2 ^ 234 : Nat) : Int) = (634267308906056857552501753176364038685556930368266792992961 : Int) * ((1 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G037082F01AtanP2 * (q11EdgeS000G037082F01AtanDown ^ 2)) = q11EdgeS000G037082F01AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G037082F01AtanDown ^ 2) 2 q11EdgeS000G037082F01AtanP2 q11EdgeS000G037082F01AtanP3 q11EdgeS000G037082F01AtanP2_exact hBridge19
private theorem root158SharedFracBridge_ed71dc2ec7e544e7 : q11EdgeS000G037082F01AtanP4 = N3.frac (54495808945221868442961241037907567487716417525756915036558773898663005959758081) (((1 * 2 ^ 312 : Nat) : Int)) := by simp only [q11EdgeS000G037082F01AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G037082F01AtanP4_exact : (q11EdgeS000G037082F01AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS000G037082F01AtanP4 := by
  have hBridge1 : q11EdgeS000G037082F01AtanP4 = N3.frac (54495808945221868442961241037907567487716417525756915036558773898663005959758081) (((1 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_ed71dc2ec7e544e7
  have hBridge2 : q11EdgeS000G037082F01AtanP3 = N3.frac (634267308906056857552501753176364038685556930368266792992961) (((1 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_98bd979c5c469801
  have hBridge3 : q11EdgeS000G037082F01AtanDown = N3.frac (9269266911) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (9269266911 : Int) * (9269266911 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (85919309067359481921 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS000G037082F01AtanDown * q11EdgeS000G037082F01AtanDown) = N3.frac (85919309067359481921) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G037082F01AtanDown ^ 2) = (q11EdgeS000G037082F01AtanDown * q11EdgeS000G037082F01AtanDown) := pow_two q11EdgeS000G037082F01AtanDown
  have hBridge10 : (q11EdgeS000G037082F01AtanDown ^ 2) = N3.frac (85919309067359481921) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (634267308906056857552501753176364038685556930368266792992961 : Int) * (85919309067359481921 : Int) * (((1 * 2 ^ 312 : Nat) : Int) : Int) = (54495808945221868442961241037907567487716417525756915036558773898663005959758081 : Int) * ((1 * 2 ^ 234 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G037082F01AtanP3 * (q11EdgeS000G037082F01AtanDown ^ 2)) = N3.frac (54495808945221868442961241037907567487716417525756915036558773898663005959758081) (((1 * 2 ^ 312 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (54495808945221868442961241037907567487716417525756915036558773898663005959758081 : Int) * ((1 * 2 ^ 312 : Nat) : Int) = (54495808945221868442961241037907567487716417525756915036558773898663005959758081 : Int) * ((1 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G037082F01AtanP3 * (q11EdgeS000G037082F01AtanDown ^ 2)) = q11EdgeS000G037082F01AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G037082F01AtanDown ^ 2) 3 q11EdgeS000G037082F01AtanP3 q11EdgeS000G037082F01AtanP4 q11EdgeS000G037082F01AtanP3_exact hBridge19
private theorem root158SharedFracBridge_173ecdc79db47c05 : q11EdgeS000G037082F01AtanP5 = N3.frac (4682242251640291245724078270476949139812118649626445257813950061506175280406213562703868710653153601) (((1 * 2 ^ 390 : Nat) : Int)) := by simp only [q11EdgeS000G037082F01AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G037082F01AtanP5_exact : (q11EdgeS000G037082F01AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS000G037082F01AtanP5 := by
  have hBridge1 : q11EdgeS000G037082F01AtanP5 = N3.frac (4682242251640291245724078270476949139812118649626445257813950061506175280406213562703868710653153601) (((1 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_173ecdc79db47c05
  have hBridge2 : q11EdgeS000G037082F01AtanP4 = N3.frac (54495808945221868442961241037907567487716417525756915036558773898663005959758081) (((1 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_ed71dc2ec7e544e7
  have hBridge3 : q11EdgeS000G037082F01AtanDown = N3.frac (9269266911) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (9269266911 : Int) * (9269266911 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (85919309067359481921 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS000G037082F01AtanDown * q11EdgeS000G037082F01AtanDown) = N3.frac (85919309067359481921) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G037082F01AtanDown ^ 2) = (q11EdgeS000G037082F01AtanDown * q11EdgeS000G037082F01AtanDown) := pow_two q11EdgeS000G037082F01AtanDown
  have hBridge10 : (q11EdgeS000G037082F01AtanDown ^ 2) = N3.frac (85919309067359481921) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (54495808945221868442961241037907567487716417525756915036558773898663005959758081 : Int) * (85919309067359481921 : Int) * (((1 * 2 ^ 390 : Nat) : Int) : Int) = (4682242251640291245724078270476949139812118649626445257813950061506175280406213562703868710653153601 : Int) * ((1 * 2 ^ 312 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G037082F01AtanP4 * (q11EdgeS000G037082F01AtanDown ^ 2)) = N3.frac (4682242251640291245724078270476949139812118649626445257813950061506175280406213562703868710653153601) (((1 * 2 ^ 390 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (4682242251640291245724078270476949139812118649626445257813950061506175280406213562703868710653153601 : Int) * ((1 * 2 ^ 390 : Nat) : Int) = (4682242251640291245724078270476949139812118649626445257813950061506175280406213562703868710653153601 : Int) * ((1 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G037082F01AtanP4 * (q11EdgeS000G037082F01AtanDown ^ 2)) = q11EdgeS000G037082F01AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G037082F01AtanDown ^ 2) 4 q11EdgeS000G037082F01AtanP4 q11EdgeS000G037082F01AtanP5 q11EdgeS000G037082F01AtanP4_exact hBridge19
private theorem root158SharedFracBridge_e7cf89c3f9e0baa4 : q11EdgeS000G037082F01AtanP6 = N3.frac (402295019146931352690468540422820189335382627832328192193920912592333032475005160444324019259056140360780389088195547521) (((1 * 2 ^ 468 : Nat) : Int)) := by simp only [q11EdgeS000G037082F01AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G037082F01AtanP6_exact : (q11EdgeS000G037082F01AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS000G037082F01AtanP6 := by
  have hBridge1 : q11EdgeS000G037082F01AtanP6 = N3.frac (402295019146931352690468540422820189335382627832328192193920912592333032475005160444324019259056140360780389088195547521) (((1 * 2 ^ 468 : Nat) : Int)) := root158SharedFracBridge_e7cf89c3f9e0baa4
  have hBridge2 : q11EdgeS000G037082F01AtanP5 = N3.frac (4682242251640291245724078270476949139812118649626445257813950061506175280406213562703868710653153601) (((1 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_173ecdc79db47c05
  have hBridge3 : q11EdgeS000G037082F01AtanDown = N3.frac (9269266911) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (9269266911 : Int) * (9269266911 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (85919309067359481921 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS000G037082F01AtanDown * q11EdgeS000G037082F01AtanDown) = N3.frac (85919309067359481921) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G037082F01AtanDown ^ 2) = (q11EdgeS000G037082F01AtanDown * q11EdgeS000G037082F01AtanDown) := pow_two q11EdgeS000G037082F01AtanDown
  have hBridge10 : (q11EdgeS000G037082F01AtanDown ^ 2) = N3.frac (85919309067359481921) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (4682242251640291245724078270476949139812118649626445257813950061506175280406213562703868710653153601 : Int) * (85919309067359481921 : Int) * (((1 * 2 ^ 468 : Nat) : Int) : Int) = (402295019146931352690468540422820189335382627832328192193920912592333032475005160444324019259056140360780389088195547521 : Int) * ((1 * 2 ^ 390 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G037082F01AtanP5 * (q11EdgeS000G037082F01AtanDown ^ 2)) = N3.frac (402295019146931352690468540422820189335382627832328192193920912592333032475005160444324019259056140360780389088195547521) (((1 * 2 ^ 468 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (402295019146931352690468540422820189335382627832328192193920912592333032475005160444324019259056140360780389088195547521 : Int) * ((1 * 2 ^ 468 : Nat) : Int) = (402295019146931352690468540422820189335382627832328192193920912592333032475005160444324019259056140360780389088195547521 : Int) * ((1 * 2 ^ 468 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G037082F01AtanP5 * (q11EdgeS000G037082F01AtanDown ^ 2)) = q11EdgeS000G037082F01AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G037082F01AtanDown ^ 2) 5 q11EdgeS000G037082F01AtanP5 q11EdgeS000G037082F01AtanP6 q11EdgeS000G037082F01AtanP5_exact hBridge19
def q11EdgeS000G037082F01AtanSeries : QI := ⟨((35354629580574365962661718677629326412084247799871392053401570479875350534556303942964529231403688144305083167384504778199030520055423691881269280975972641 : Rat) / (5005 * 2 ^ 507)), ((35354629582481635432187483195048375281357833654781395010680631796176346141037495674351988206953886519957715447440313669923782375959279668586665329105213151 : Rat) / (5005 * 2 ^ 507))⟩
def q11EdgeS000G037082F01AtanShifted : QI := ⟨((35354629580574365962661718677629326412084247799871392053401570479875350534556303942964529231403688144305083167384504778199030520055423691881269280975972641 : Rat) / (5005 * 2 ^ 507)), ((35354629582481635432187483195048375281357833654781395010680631796176346141037495674351988206953886519957715447440313669923782375959279668586665329105213151 : Rat) / (5005 * 2 ^ 507))⟩
def q11EdgeS000G037082F01AtanPositive : QI := ⟨((62154909231794360163955079173855833789692886138364650808970632959949414660320452911101124486273173928204275551372716983828606826792449029506710561478254975519520859733469 : Rat) / (95462799072265625 * 2 ^ 507)), ((62154909231830738442306120763833707983023647763497939546490076645827903978026638645691139797556164420259304906227189050477289842282051240432043980597079373579907935912483 : Rat) / (95462799072265625 * 2 ^ 507))⟩
def q11EdgeS000G037082F01AtanValue : QI := ⟨((1708572048787 : Rat) / 1099511627776), ((1708572048789 : Rat) / 1099511627776)⟩
private theorem root158SharedFracBridge_cbfbbd536ae9768f : q11EdgeS000G037082F01AtanSeries.lo = N3.frac (35354629580574365962661718677629326412084247799871392053401570479875350534556303942964529231403688144305083167384504778199030520055423691881269280975972641) (((5005 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS000G037082F01AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_31870c964514385a : q11EdgeS000G037082F01AtanSeries.hi = N3.frac (35354629582481635432187483195048375281357833654781395010680631796176346141037495674351988206953886519957715447440313669923782375959279668586665329105213151) (((5005 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS000G037082F01AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G037082F01AtanSeries_exact : atser q11EdgeS000G037082F01AtanRatio = q11EdgeS000G037082F01AtanSeries := by
  refine q11Atser082_exact q11EdgeS000G037082F01AtanRatio q11EdgeS000G037082F01AtanDown q11EdgeS000G037082F01AtanUp q11EdgeS000G037082F01AtanH0 q11EdgeS000G037082F01AtanP6 q11EdgeS000G037082F01AtanSeries
    q11EdgeS000G037082F01AtanDown_exact q11EdgeS000G037082F01AtanUp_exact q11EdgeS000G037082F01AtanH0_exact q11EdgeS000G037082F01AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G037082F01AtanDown = N3.frac (9269266911) (549755813888) := rfl
  have hBridge5 : q11EdgeS000G037082F01AtanUp = N3.frac (18538533823) (1099511627776) := rfl
  have hBridge6 : q11EdgeS000G037082F01AtanH0 = N3.frac (970773448141662975454051512095933807306593380174725494216962910463741269774778130391738782651089763441023247539119514653) (((385 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_792ce60bbfa16f50
  have hBridge7 : q11EdgeS000G037082F01AtanP6 = N3.frac (402295019146931352690468540422820189335382627832328192193920912592333032475005160444324019259056140360780389088195547521) (((1 * 2 ^ 468 : Nat) : Int)) := root158SharedFracBridge_e7cf89c3f9e0baa4
  have hInt8 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt9 : 0 < (549755813888 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 549755813887 rfl
  have hInt10 : (0 : Int) * 549755813888 ≤ (9269266911 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 9269266911 rfl
  have hBridge11 : (0 : Rat) ≤ q11EdgeS000G037082F01AtanDown := by simpa only [hBridge1, hBridge4] using N3.le hInt8 hInt9 hInt10
  have hInt12 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((385 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt14 : (((385 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt15 : (9269266911 : Int) * (970773448141662975454051512095933807306593380174725494216962910463741269774778130391738782651089763441023247539119514653 : Int) * (((385 * 2 ^ 429 : Nat) : Int) : Int) = (8998358200936891058890044881960355497713256050985226422053416160875812617188475346406587765783167202354694288396122695247432546883 : Int) * 549755813888 * ((385 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS000G037082F01AtanDown * q11EdgeS000G037082F01AtanH0) = N3.frac (8998358200936891058890044881960355497713256050985226422053416160875812617188475346406587765783167202354694288396122695247432546883) (((385 * 2 ^ 429 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hInt17 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt19 : (((1 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (9269266911 : Int) * (402295019146931352690468540422820189335382627832328192193920912592333032475005160444324019259056140360780389088195547521 : Int) * (((1 * 2 ^ 507 : Nat) : Int) : Int) = (3728979909438762234682230866827713130309217273690427367995559610443035810212853768260818689480495818937553262712916449333933377631 : Int) * 549755813888 * ((1 * 2 ^ 468 : Nat) : Int) := rfl
  have hBridge21 : (q11EdgeS000G037082F01AtanDown * q11EdgeS000G037082F01AtanP6) = N3.frac (3728979909438762234682230866827713130309217273690427367995559610443035810212853768260818689480495818937553262712916449333933377631) (((1 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt23 : (((1 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (((13 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt26 : (13 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (3728979909438762234682230866827713130309217273690427367995559610443035810212853768260818689480495818937553262712916449333933377631 : Int) * 1 * (((13 * 2 ^ 507 : Nat) : Int) : Int) = (3728979909438762234682230866827713130309217273690427367995559610443035810212853768260818689480495818937553262712916449333933377631 : Int) * ((1 * 2 ^ 507 : Nat) : Int) * (13 : Int) := rfl
  have hBridge28 : ((q11EdgeS000G037082F01AtanDown * q11EdgeS000G037082F01AtanP6) / (13 : Rat)) = N3.frac (3728979909438762234682230866827713130309217273690427367995559610443035810212853768260818689480495818937553262712916449333933377631) (((13 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge21 hBridge22).trans (N3.div hInt23 hInt26 hInt24 hInt25 hInt27)
  have hInt29 : (((385 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt30 : (((13 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt31 : (((5005 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt32 : ((8998358200936891058890044881960355497713256050985226422053416160875812617188475346406587765783167202354694288396122695247432546883 : Int) * ((13 * 2 ^ 507 : Nat) : Int) - (3728979909438762234682230866827713130309217273690427367995559610443035810212853768260818689480495818937553262712916449333933377631 : Int) * ((385 * 2 ^ 429 : Nat) : Int)) * (((5005 * 2 ^ 507 : Nat) : Int) : Int) = (35354629580574365962661718677629326412084247799871392053401570479875350534556303942964529231403688144305083167384504778199030520055423691881269280975972641 : Int) * ((385 * 2 ^ 429 : Nat) : Int) * ((13 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge33 : ((q11EdgeS000G037082F01AtanDown * q11EdgeS000G037082F01AtanH0) - ((q11EdgeS000G037082F01AtanDown * q11EdgeS000G037082F01AtanP6) / (13 : Rat))) = N3.frac (35354629580574365962661718677629326412084247799871392053401570479875350534556303942964529231403688144305083167384504778199030520055423691881269280975972641) (((5005 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge28).trans (N3.sub hInt29 hInt30 hInt31 hInt32)
  have hInt34 : (((385 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt35 : (((13 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt36 : (((5005 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt37 : ((8998358200936891058890044881960355497713256050985226422053416160875812617188475346406587765783167202354694288396122695247432546883 : Int) * ((13 * 2 ^ 507 : Nat) : Int) + (3728979909438762234682230866827713130309217273690427367995559610443035810212853768260818689480495818937553262712916449333933377631 : Int) * ((385 * 2 ^ 429 : Nat) : Int)) * (((5005 * 2 ^ 507 : Nat) : Int) : Int) = (35354629580574365962664589992159594259004953117638849392511908577176092163629660523864570368977552041706643997775404759979612436067712637547256409676748511 : Int) * ((385 * 2 ^ 429 : Nat) : Int) * ((13 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge38 : ((q11EdgeS000G037082F01AtanDown * q11EdgeS000G037082F01AtanH0) + ((q11EdgeS000G037082F01AtanDown * q11EdgeS000G037082F01AtanP6) / (13 : Rat))) = N3.frac (35354629580574365962664589992159594259004953117638849392511908577176092163629660523864570368977552041706643997775404759979612436067712637547256409676748511) (((5005 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge28).trans (N3.add hInt34 hInt35 hInt36 hInt37)
  have hInt39 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((18538533823 : Int) * 549755813888 - (9269266911 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 549755813888 := rfl
  have hBridge43 : (q11EdgeS000G037082F01AtanUp - q11EdgeS000G037082F01AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (((5005 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt45 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (((5005 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt47 : ((35354629580574365962664589992159594259004953117638849392511908577176092163629660523864570368977552041706643997775404759979612436067712637547256409676748511 : Int) * 1099511627776 + (1 : Int) * ((5005 * 2 ^ 507 : Nat) : Int)) * (((5005 * 2 ^ 507 : Nat) : Int) : Int) = (35354629582481635432187483195048375281357833654781395010680631796176346141037495674351988206953886519957715447440313669923782375959279668586665329105213151 : Int) * ((5005 * 2 ^ 507 : Nat) : Int) * 1099511627776 := rfl
  have hBridge48 : (((q11EdgeS000G037082F01AtanDown * q11EdgeS000G037082F01AtanH0) + ((q11EdgeS000G037082F01AtanDown * q11EdgeS000G037082F01AtanP6) / (13 : Rat))) + (q11EdgeS000G037082F01AtanUp - q11EdgeS000G037082F01AtanDown)) = N3.frac (35354629582481635432187483195048375281357833654781395010680631796176346141037495674351988206953886519957715447440313669923782375959279668586665329105213151) (((5005 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge38 hBridge43).trans (N3.add hInt44 hInt45 hInt46 hInt47)
  have hInt49 : (2 : Nat) * 6 + 1 = 13 := rfl
  have hBridge50 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt49
  have hBridge51 : q11EdgeS000G037082F01AtanSeries.lo = N3.frac (35354629580574365962661718677629326412084247799871392053401570479875350534556303942964529231403688144305083167384504778199030520055423691881269280975972641) (((5005 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_cbfbbd536ae9768f
  have hBridge52 : q11EdgeS000G037082F01AtanSeries.hi = N3.frac (35354629582481635432187483195048375281357833654781395010680631796176346141037495674351988206953886519957715447440313669923782375959279668586665329105213151) (((5005 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_31870c964514385a
  have hInt53 : (((5005 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt54 : (((5005 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt55 : (35354629580574365962661718677629326412084247799871392053401570479875350534556303942964529231403688144305083167384504778199030520055423691881269280975972641 : Int) * ((5005 * 2 ^ 507 : Nat) : Int) = (35354629580574365962661718677629326412084247799871392053401570479875350534556303942964529231403688144305083167384504778199030520055423691881269280975972641 : Int) * ((5005 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge56 : ((q11EdgeS000G037082F01AtanDown * q11EdgeS000G037082F01AtanH0) - ((q11EdgeS000G037082F01AtanDown * q11EdgeS000G037082F01AtanP6) / (13 : Rat))) = q11EdgeS000G037082F01AtanSeries.lo := by simpa only [hBridge33, hBridge51] using N3.eq hInt53 hInt54 hInt55
  have hInt57 : (((5005 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt58 : (((5005 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt59 : (35354629582481635432187483195048375281357833654781395010680631796176346141037495674351988206953886519957715447440313669923782375959279668586665329105213151 : Int) * ((5005 * 2 ^ 507 : Nat) : Int) = (35354629582481635432187483195048375281357833654781395010680631796176346141037495674351988206953886519957715447440313669923782375959279668586665329105213151 : Int) * ((5005 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge60 : (((q11EdgeS000G037082F01AtanDown * q11EdgeS000G037082F01AtanH0) + ((q11EdgeS000G037082F01AtanDown * q11EdgeS000G037082F01AtanP6) / (13 : Rat))) + (q11EdgeS000G037082F01AtanUp - q11EdgeS000G037082F01AtanDown)) = q11EdgeS000G037082F01AtanSeries.hi := by simpa only [hBridge48, hBridge52] using N3.eq hInt57 hInt58 hInt59
  simp only [q11QIFields082, q11AtserFinish082, abs_of_nonneg hBridge11, nAtan, hBridge50]
  exact ⟨hBridge56, hBridge60⟩
private theorem root158SharedFracBridge_cc614650c313ce0e : q11EdgeS000G037082F01AtanShifted.lo = N3.frac (35354629580574365962661718677629326412084247799871392053401570479875350534556303942964529231403688144305083167384504778199030520055423691881269280975972641) (((5005 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS000G037082F01AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_07162ba810b2aabf : q11EdgeS000G037082F01AtanShifted.hi = N3.frac (35354629582481635432187483195048375281357833654781395010680631796176346141037495674351988206953886519957715447440313669923782375959279668586665329105213151) (((5005 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS000G037082F01AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G037082F01AtanShifted_exact : atanS q11EdgeS000G037082F01AtanReduced = q11EdgeS000G037082F01AtanShifted := by
  refine q11AtanS082_exact q11EdgeS000G037082F01AtanReduced q11EdgeS000G037082F01AtanRatio q11EdgeS000G037082F01AtanIndex q11EdgeS000G037082F01AtanSeries q11EdgeS000G037082F01AtanShifted
    q11EdgeS000G037082F01AtanIndex_exact q11EdgeS000G037082F01AtanRatio_exact q11EdgeS000G037082F01AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G037082F01AtanSeries.lo = N3.frac (35354629580574365962661718677629326412084247799871392053401570479875350534556303942964529231403688144305083167384504778199030520055423691881269280975972641) (((5005 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_cbfbbd536ae9768f
  have hBridge5 : q11EdgeS000G037082F01AtanSeries.hi = N3.frac (35354629582481635432187483195048375281357833654781395010680631796176346141037495674351988206953886519957715447440313669923782375959279668586665329105213151) (((5005 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_31870c964514385a
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (((5005 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt8 : (((5005 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt9 : ((0 : Int) * ((5005 * 2 ^ 507 : Nat) : Int) + (35354629580574365962661718677629326412084247799871392053401570479875350534556303942964529231403688144305083167384504778199030520055423691881269280975972641 : Int) * 1) * (((5005 * 2 ^ 507 : Nat) : Int) : Int) = (35354629580574365962661718677629326412084247799871392053401570479875350534556303942964529231403688144305083167384504778199030520055423691881269280975972641 : Int) * 1 * ((5005 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge10 : ((0 : Rat) + q11EdgeS000G037082F01AtanSeries.lo) = N3.frac (35354629580574365962661718677629326412084247799871392053401570479875350534556303942964529231403688144305083167384504778199030520055423691881269280975972641) (((5005 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge4).trans (N3.add hInt6 hInt7 hInt8 hInt9)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((5005 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt13 : (((5005 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt14 : ((0 : Int) * ((5005 * 2 ^ 507 : Nat) : Int) + (35354629582481635432187483195048375281357833654781395010680631796176346141037495674351988206953886519957715447440313669923782375959279668586665329105213151 : Int) * 1) * (((5005 * 2 ^ 507 : Nat) : Int) : Int) = (35354629582481635432187483195048375281357833654781395010680631796176346141037495674351988206953886519957715447440313669923782375959279668586665329105213151 : Int) * 1 * ((5005 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge15 : ((0 : Rat) + q11EdgeS000G037082F01AtanSeries.hi) = N3.frac (35354629582481635432187483195048375281357833654781395010680631796176346141037495674351988206953886519957715447440313669923782375959279668586665329105213151) (((5005 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge5).trans (N3.add hInt11 hInt12 hInt13 hInt14)
  have hBridge16 : q11EdgeS000G037082F01AtanShifted.lo = N3.frac (35354629580574365962661718677629326412084247799871392053401570479875350534556303942964529231403688144305083167384504778199030520055423691881269280975972641) (((5005 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_cc614650c313ce0e
  have hBridge17 : q11EdgeS000G037082F01AtanShifted.hi = N3.frac (35354629582481635432187483195048375281357833654781395010680631796176346141037495674351988206953886519957715447440313669923782375959279668586665329105213151) (((5005 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_07162ba810b2aabf
  have hInt18 : (((5005 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt19 : (((5005 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt20 : (35354629580574365962661718677629326412084247799871392053401570479875350534556303942964529231403688144305083167384504778199030520055423691881269280975972641 : Int) * ((5005 * 2 ^ 507 : Nat) : Int) = (35354629580574365962661718677629326412084247799871392053401570479875350534556303942964529231403688144305083167384504778199030520055423691881269280975972641 : Int) * ((5005 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge21 : ((0 : Rat) + q11EdgeS000G037082F01AtanSeries.lo) = q11EdgeS000G037082F01AtanShifted.lo := by simpa only [hBridge10, hBridge16] using N3.eq hInt18 hInt19 hInt20
  have hInt22 : (((5005 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt23 : (((5005 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt24 : (35354629582481635432187483195048375281357833654781395010680631796176346141037495674351988206953886519957715447440313669923782375959279668586665329105213151 : Int) * ((5005 * 2 ^ 507 : Nat) : Int) = (35354629582481635432187483195048375281357833654781395010680631796176346141037495674351988206953886519957715447440313669923782375959279668586665329105213151 : Int) * ((5005 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge25 : ((0 : Rat) + q11EdgeS000G037082F01AtanSeries.hi) = q11EdgeS000G037082F01AtanShifted.hi := by simpa only [hBridge15, hBridge17] using N3.eq hInt22 hInt23 hInt24
  simp only [q11QIFields082, q11EdgeS000G037082F01AtanIndex, atTab, add, pt]
  exact ⟨hBridge21, hBridge25⟩
private theorem root158SharedFracBridge_e2011bb1bab7ff36 : q11EdgeS000G037082F01AtanPositive.lo = N3.frac (62154909231794360163955079173855833789692886138364650808970632959949414660320452911101124486273173928204275551372716983828606826792449029506710561478254975519520859733469) (((95462799072265625 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS000G037082F01AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_000b131a0788d4c6 : q11EdgeS000G037082F01AtanPositive.hi = N3.frac (62154909231830738442306120763833707983023647763497939546490076645827903978026638645691139797556164420259304906227189050477289842282051240432043980597079373579907935912483) (((95462799072265625 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS000G037082F01AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G037082F01AtanPositive_exact : atanP q11EdgeS000G037082F01AtanMagnitude = q11EdgeS000G037082F01AtanPositive := by
  refine q11AtanP082_exact q11EdgeS000G037082F01AtanMagnitude q11EdgeS000G037082F01AtanReduced q11EdgeS000G037082F01AtanShifted q11EdgeS000G037082F01AtanPositive
    q11EdgeS000G037082F01AtanReduced_exact q11EdgeS000G037082F01AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G037082F01AtanMagnitude = N3.frac (4884396565774777249381) (82354336825000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (82354336825000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 82354336824999999999 rfl
  have hInt7 : (1 : Int) * 82354336825000000000 < (4884396565774777249381 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 4802042228949777249380 rfl
  have hBridge8 : (1 : Rat) < q11EdgeS000G037082F01AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS000G037082F01AtanShifted.lo = N3.frac (35354629580574365962661718677629326412084247799871392053401570479875350534556303942964529231403688144305083167384504778199030520055423691881269280975972641) (((5005 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_cc614650c313ce0e
  have hBridge24 : q11EdgeS000G037082F01AtanShifted.hi = N3.frac (35354629582481635432187483195048375281357833654781395010680631796176346141037495674351988206953886519957715447440313669923782375959279668586665329105213151) (((5005 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_07162ba810b2aabf
  have hInt25 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (((5005 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt32 : (((95462799072265625 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt33 : ((157079632679489661923 : Int) * ((5005 * 2 ^ 507 : Nat) : Int) - (35354629582481635432187483195048375281357833654781395010680631796176346141037495674351988206953886519957715447440313669923782375959279668586665329105213151 : Int) * 100000000000000000000) * (((95462799072265625 * 2 ^ 507 : Nat) : Int) : Int) = (62154909231794360163955079173855833789692886138364650808970632959949414660320452911101124486273173928204275551372716983828606826792449029506710561478254975519520859733469 : Int) * 100000000000000000000 * ((5005 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS000G037082F01AtanShifted.hi) = N3.frac (62154909231794360163955079173855833789692886138364650808970632959949414660320452911101124486273173928204275551372716983828606826792449029506710561478254975519520859733469) (((95462799072265625 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (((5005 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt42 : (((95462799072265625 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt43 : ((314159265358979323847 : Int) * ((5005 * 2 ^ 507 : Nat) : Int) - (35354629580574365962661718677629326412084247799871392053401570479875350534556303942964529231403688144305083167384504778199030520055423691881269280975972641 : Int) * 200000000000000000000) * (((95462799072265625 * 2 ^ 507 : Nat) : Int) : Int) = (62154909231830738442306120763833707983023647763497939546490076645827903978026638645691139797556164420259304906227189050477289842282051240432043980597079373579907935912483 : Int) * 200000000000000000000 * ((5005 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS000G037082F01AtanShifted.lo) = N3.frac (62154909231830738442306120763833707983023647763497939546490076645827903978026638645691139797556164420259304906227189050477289842282051240432043980597079373579907935912483) (((95462799072265625 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS000G037082F01AtanPositive.lo = N3.frac (62154909231794360163955079173855833789692886138364650808970632959949414660320452911101124486273173928204275551372716983828606826792449029506710561478254975519520859733469) (((95462799072265625 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_e2011bb1bab7ff36
  have hBridge46 : q11EdgeS000G037082F01AtanPositive.hi = N3.frac (62154909231830738442306120763833707983023647763497939546490076645827903978026638645691139797556164420259304906227189050477289842282051240432043980597079373579907935912483) (((95462799072265625 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_000b131a0788d4c6
  have hInt47 : (((95462799072265625 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt48 : (((95462799072265625 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt49 : (62154909231794360163955079173855833789692886138364650808970632959949414660320452911101124486273173928204275551372716983828606826792449029506710561478254975519520859733469 : Int) * ((95462799072265625 * 2 ^ 507 : Nat) : Int) = (62154909231794360163955079173855833789692886138364650808970632959949414660320452911101124486273173928204275551372716983828606826792449029506710561478254975519520859733469 : Int) * ((95462799072265625 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS000G037082F01AtanShifted.hi) = q11EdgeS000G037082F01AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((95462799072265625 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt52 : (((95462799072265625 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt53 : (62154909231830738442306120763833707983023647763497939546490076645827903978026638645691139797556164420259304906227189050477289842282051240432043980597079373579907935912483 : Int) * ((95462799072265625 * 2 ^ 507 : Nat) : Int) = (62154909231830738442306120763833707983023647763497939546490076645827903978026638645691139797556164420259304906227189050477289842282051240432043980597079373579907935912483 : Int) * ((95462799072265625 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS000G037082F01AtanShifted.lo) = q11EdgeS000G037082F01AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS000G037082F01AtanValue_exact : atanI q11EdgeS000G037082F01AtanArgument = q11EdgeS000G037082F01AtanValue := by
  refine q11AtanI082_exact q11EdgeS000G037082F01AtanArgument q11EdgeS000G037082F01AtanMagnitude q11EdgeS000G037082F01AtanPositive q11EdgeS000G037082F01AtanValue
    q11EdgeS000G037082F01AtanMagnitude_exact q11EdgeS000G037082F01AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G037082F01AtanArgument = N3.frac (4884396565774777249381) (82354336825000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (82354336825000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 82354336824999999999 rfl
  have hInt7 : (0 : Int) * 82354336825000000000 ≤ (4884396565774777249381 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 4884396565774777249381 rfl
  have hBridge8 : (0 : Rat) ≤ q11EdgeS000G037082F01AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS000G037082F01AtanPositive.lo = N3.frac (62154909231794360163955079173855833789692886138364650808970632959949414660320452911101124486273173928204275551372716983828606826792449029506710561478254975519520859733469) (((95462799072265625 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_e2011bb1bab7ff36
  have hBridge10 : q11EdgeS000G037082F01AtanPositive.hi = N3.frac (62154909231830738442306120763833707983023647763497939546490076645827903978026638645691139797556164420259304906227189050477289842282051240432043980597079373579907935912483) (((95462799072265625 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_000b131a0788d4c6
  have hInt11 : 0 < ((95462799072265625 * 2 ^ 507) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 95462799072265625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt12 : (1708572048787 : Int) * ((95462799072265625 * 2 ^ 507 : Nat) : Int) ≤ (62154909231794360163955079173855833789692886138364650808970632959949414660320452911101124486273173928204275551372716983828606826792449029506710561478254975519520859733469 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 5785100840851141700609815742600629913077950755014385913988001213804801980793029973227956656212775162737427011232097969692623719949404944135467156485811749133473697234944 rfl
  have hInt13 : (62154909231794360163955079173855833789692886138364650808970632959949414660320452911101124486273173928204275551372716983828606826792449029506710561478254975519520859733469 : Int) * 1099511627776 < ((1708572048787 : Int)+1) * ((95462799072265625 * 2 ^ 507 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 34213238984637603561636313243293251329217687527323356447740205078483161034356862964249501381119134765339203491840260808142172102834179997836967610566988250866526302765055 rfl
  have hBridge14 : (rdn q11EdgeS000G037082F01AtanPositive.lo) = N3.frac (1708572048787) 1099511627776 := root129_rdn_cert (1708572048787 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((95462799072265625 * 2 ^ 507) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 95462799072265625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt16 : ((1708572048789 : Int)-1) * ((95462799072265625 * 2 ^ 507 : Nat) : Int) < (62154909231830738442306120763833707983023647763497939546490076645827903978026638645691139797556164420259304906227189050477289842282051240432043980597079373579907935912483 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 5785101060804556180011308889955386294919725226888175062482809176472734508901179941274713519437386558164506102175962679474576434407658853033285864312583023354471207927807 rfl
  have hInt17 : (62154909231830738442306120763833707983023647763497939546490076645827903978026638645691139797556164420259304906227189050477289842282051240432043980597079373579907935912483 : Int) * 1099511627776 ≤ (1708572048789 : Int) * ((95462799072265625 * 2 ^ 507 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 34213238764684189082234820095938494947375913055449567299245397115815228506248712996202744517894523369912124400896396098360219388375926088939148902740216976645528792072192 rfl
  have hBridge18 : (rup q11EdgeS000G037082F01AtanPositive.hi) = N3.frac (1708572048789) 1099511627776 := root129_rup_cert (1708572048789 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS000G037082F01AtanValue.lo = N3.frac (1708572048787) (1099511627776) := rfl
  have hBridge20 : q11EdgeS000G037082F01AtanValue.hi = N3.frac (1708572048789) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1708572048787 : Int) * 1099511627776 = (1708572048787 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn q11EdgeS000G037082F01AtanPositive.lo) = q11EdgeS000G037082F01AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1708572048789 : Int) * 1099511627776 = (1708572048789 : Int) * 1099511627776 := rfl
  have hBridge28 : (rup q11EdgeS000G037082F01AtanPositive.hi) = q11EdgeS000G037082F01AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS000G037082F01 : EV := ⟨⟨((416850287387 : Rat) / 274877906944), ((1667401149553 : Rat) / 1099511627776)⟩, ⟨((2995546741481 : Rat) / 2199023255552), ((2995546741483 : Rat) / 2199023255552)⟩, ⟨((1708572048787 : Rat) / 1099511627776), ((1708572048789 : Rat) / 1099511627776)⟩⟩
theorem q11EdgeS000G037082F01AtU_exact : edge q11EdgeS000G037082F01U q11EdgeS000G037082Y = q11EdgeS000G037082F01 := by
  refine q11Edge082_exact q11EdgeS000G037082F01U q11EdgeS000G037082Y q11EdgeS000G037082F01LogArgument q11EdgeS000G037082F01AtanArgument q11EdgeS000G037082F01LogValue q11EdgeS000G037082F01AtanValue q11EdgeS000G037082F01
    q11EdgeS000G037082F01LogArgument_exact q11EdgeS000G037082F01AtanArgument_exact q11EdgeS000G037082F01LogValue_exact q11EdgeS000G037082F01AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G037082F01U = N3.frac (4884396565774777249381) (1251034646447456845000) := rfl
  have hBridge5 : q11EdgeS000G037082Y = N3.frac (16470867365000000) (250206929289491369) := rfl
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
  have hInt17 : 0 < (1251034646447456845000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1251034646447456844999 rfl
  have hInt18 : (0 : Int) * 1251034646447456845000 ≤ (4884396565774777249381 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 4884396565774777249381 rfl
  have hBridge19 : (0 : Rat) ≤ q11EdgeS000G037082F01U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt21 : 0 < (250206929289491369 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 250206929289491368 rfl
  have hInt22 : (0 : Int) * 250206929289491369 ≤ (16470867365000000 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 16470867365000000 rfl
  have hBridge23 : (0 : Rat) ≤ q11EdgeS000G037082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS000G037082F01LogValue.lo = N3.frac (2995546741481) (1099511627776) := rfl
  have hBridge25 : q11EdgeS000G037082F01LogValue.hi = N3.frac (2995546741483) (1099511627776) := rfl
  have hInt26 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) * (2995546741481 : Int) * (2199023255552 : Int) = (2995546741481 : Int) * 2 * 1099511627776 := rfl
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS000G037082F01LogValue.lo) = N3.frac (2995546741481) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1 : Int) * (2995546741483 : Int) * (2199023255552 : Int) = (2995546741483 : Int) * 2 * 1099511627776 := rfl
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS000G037082F01LogValue.hi) = N3.frac (2995546741483) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS000G037082F01AtanValue.lo = N3.frac (1708572048787) (1099511627776) := rfl
  have hBridge37 : q11EdgeS000G037082F01AtanValue.hi = N3.frac (1708572048789) (1099511627776) := rfl
  have hInt38 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : ((2995546741481 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (796523485929 : Int) * 2199023255552 * 1 := rfl
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G037082F01LogValue.lo) - (1 : Rat)) = N3.frac (796523485929) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (1251034646447456845000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt44 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (2751054281039231862602926653440000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (4884396565774777249381 : Int) * (796523485929 : Int) * (2751054281039231862602926653440000 : Int) = (3890536579230561709380436277459949 : Int) * 1251034646447456845000 * 2199023255552 := rfl
  have hBridge47 : (q11EdgeS000G037082F01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G037082F01LogValue.lo) - (1 : Rat))) = N3.frac (3890536579230561709380436277459949) (2751054281039231862602926653440000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (250206929289491369 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt50 : (4298522314123799785317072896 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (16470867365000000 : Int) * (1708572048787 : Int) * (4298522314123799785317072896 : Int) = (439713493736202908378984375 : Int) * 250206929289491369 * 1099511627776 := rfl
  have hBridge52 : (q11EdgeS000G037082Y * q11EdgeS000G037082F01AtanValue.lo) = N3.frac (439713493736202908378984375) (4298522314123799785317072896) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (2751054281039231862602926653440000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (4298522314123799785317072896 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt55 : (2751054281039231862602926653440000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt56 : ((3890536579230561709380436277459949 : Int) * 4298522314123799785317072896 + (439713493736202908378984375 : Int) * 2751054281039231862602926653440000) * (2751054281039231862602926653440000 : Int) = (4171953215221731570742986277459949 : Int) * 2751054281039231862602926653440000 * 4298522314123799785317072896 := rfl
  have hBridge57 : ((q11EdgeS000G037082F01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G037082F01LogValue.lo) - (1 : Rat))) + (q11EdgeS000G037082Y * q11EdgeS000G037082F01AtanValue.lo)) = N3.frac (4171953215221731570742986277459949) (2751054281039231862602926653440000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt59 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt60 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt61 : ((2995546741483 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (796523485931 : Int) * 2199023255552 * 1 := rfl
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G037082F01LogValue.hi) - (1 : Rat)) = N3.frac (796523485931) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (1251034646447456845000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt64 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt65 : (2751054281039231862602926653440000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt66 : (4884396565774777249381 : Int) * (796523485931 : Int) * (2751054281039231862602926653440000 : Int) = (3890536579240330502511985831958711 : Int) * 1251034646447456845000 * 2199023255552 := rfl
  have hBridge67 : (q11EdgeS000G037082F01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G037082F01LogValue.hi) - (1 : Rat))) = N3.frac (3890536579240330502511985831958711) (2751054281039231862602926653440000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (250206929289491369 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : (4298522314123799785317072896 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt71 : (16470867365000000 : Int) * (1708572048789 : Int) * (4298522314123799785317072896 : Int) = (439713493736717622984140625 : Int) * 250206929289491369 * 1099511627776 := rfl
  have hBridge72 : (q11EdgeS000G037082Y * q11EdgeS000G037082F01AtanValue.hi) = N3.frac (439713493736717622984140625) (4298522314123799785317072896) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (2751054281039231862602926653440000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (4298522314123799785317072896 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (2751054281039231862602926653440000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : ((3890536579240330502511985831958711 : Int) * 4298522314123799785317072896 + (439713493736717622984140625 : Int) * 2751054281039231862602926653440000) * (2751054281039231862602926653440000 : Int) = (4171953215231829781221835831958711 : Int) * 2751054281039231862602926653440000 * 4298522314123799785317072896 := rfl
  have hBridge77 : ((q11EdgeS000G037082F01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G037082F01LogValue.hi) - (1 : Rat))) + (q11EdgeS000G037082Y * q11EdgeS000G037082F01AtanValue.hi)) = N3.frac (4171953215231829781221835831958711) (2751054281039231862602926653440000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (2751054281039231862602926653440000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt79 : (1667401149548 : Int) * 2751054281039231862602926653440000 ≤ (4171953215221731570742986277459949 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1072325921046250234694990823424 rfl
  have hInt80 : (4171953215221731570742986277459949 : Int) * 1099511627776 < ((1667401149548 : Int)+1) * 2751054281039231862602926653440000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2749981955118185612368231662616575 rfl
  have hBridge81 : (rdn ((q11EdgeS000G037082F01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G037082F01LogValue.lo) - (1 : Rat))) + (q11EdgeS000G037082Y * q11EdgeS000G037082F01AtanValue.lo))) = N3.frac (1667401149548) 1099511627776 := root129_rdn_cert (1667401149548 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (2751054281039231862602926653440000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt83 : ((1667401149553 : Int)-1) * 2751054281039231862602926653440000 < (4171953215231829781221835831958711 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 99955042988652886569218773876735 rfl
  have hInt84 : (4171953215231829781221835831958711 : Int) * 1099511627776 ≤ (1667401149553 : Int) * 2751054281039231862602926653440000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2651099238050578976033707879563264 rfl
  have hBridge85 : (rup ((q11EdgeS000G037082F01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G037082F01LogValue.hi) - (1 : Rat))) + (q11EdgeS000G037082Y * q11EdgeS000G037082F01AtanValue.hi))) = N3.frac (1667401149553) 1099511627776 := root129_rup_cert (1667401149553 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS000G037082F01.g.lo = N3.frac (416850287387) (274877906944) := rfl
  have hInt87 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (1667401149548 : Int) * 274877906944 = (416850287387 : Int) * 1099511627776 := rfl
  have hBridge90 : (rdn ((q11EdgeS000G037082F01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G037082F01LogValue.lo) - (1 : Rat))) + (q11EdgeS000G037082Y * q11EdgeS000G037082F01AtanValue.lo))) = q11EdgeS000G037082F01.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS000G037082F01.g.hi = N3.frac (1667401149553) (1099511627776) := rfl
  have hInt92 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (1667401149553 : Int) * 1099511627776 = (1667401149553 : Int) * 1099511627776 := rfl
  have hBridge95 : (rup ((q11EdgeS000G037082F01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G037082F01LogValue.hi) - (1 : Rat))) + (q11EdgeS000G037082Y * q11EdgeS000G037082F01AtanValue.hi))) = q11EdgeS000G037082F01.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS000G037082F01.l.lo = N3.frac (2995546741481) (2199023255552) := rfl
  have hInt97 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (2995546741481 : Int) * 2199023255552 = (2995546741481 : Int) * 2199023255552 := rfl
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS000G037082F01LogValue.lo) = q11EdgeS000G037082F01.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS000G037082F01.l.hi = N3.frac (2995546741483) (2199023255552) := rfl
  have hInt102 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (2995546741483 : Int) * 2199023255552 = (2995546741483 : Int) * 2199023255552 := rfl
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS000G037082F01LogValue.hi) = q11EdgeS000G037082F01.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS000G037082F01.a.lo = N3.frac (1708572048787) (1099511627776) := rfl
  have hInt107 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (1708572048787 : Int) * 1099511627776 = (1708572048787 : Int) * 1099511627776 := rfl
  have hBridge110 : q11EdgeS000G037082F01AtanValue.lo = q11EdgeS000G037082F01.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS000G037082F01.a.hi = N3.frac (1708572048789) (1099511627776) := rfl
  have hInt112 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt113 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt114 : (1708572048789 : Int) * 1099511627776 = (1708572048789 : Int) * 1099511627776 := rfl
  have hBridge115 : q11EdgeS000G037082F01AtanValue.hi = q11EdgeS000G037082F01.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS000G037082F01_exact : edge (q11EdgeS000G037082X + frequencyEdge 1) q11EdgeS000G037082Y = q11EdgeS000G037082F01 := by
  rw [q11EdgeS000G037082F01U_exact]
  exact q11EdgeS000G037082F01AtU_exact

end Li2Lean.P0.Q11Data
end
