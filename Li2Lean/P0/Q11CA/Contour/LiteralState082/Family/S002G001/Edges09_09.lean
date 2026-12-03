/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
import N3IntBridge
public import Li2Lean.P0.Q11CA.Contour.LiteralState082.S002G001.Coordinates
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
def q11EdgeS002G001082F00U : Rat := ((14538851998190682610581 : Rat) / 5019588331019675845000)
def q11EdgeS002G001082F00LogArgument : Rat := ((211891833258794615005517715439653985293157561 : Rat) / 25196267012908894844929516528876464025000000)
def q11EdgeS002G001082F00AtanArgument : Rat := ((2076978856884383230083 : Rat) / 102381423050000000000)
theorem q11EdgeS002G001082F00U_exact : q11EdgeS002G001082X + frequencyEdge 0 = q11EdgeS002G001082F00U := by
  have hBridge1 : q11EdgeS002G001082X = N3.frac (12029057832680844688081) (5019588331019675845000) := rfl
  have hBridge2 : frequencyEdge 0 = N3.frac (1) (2) := by simp only [frequencyEdge, frequencyEdge2Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, Nat.cast_one, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (5019588331019675845000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (5019588331019675845000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((12029057832680844688081 : Int) * 2 + (1 : Int) * 5019588331019675845000) * (5019588331019675845000 : Int) = (14538851998190682610581 : Int) * 5019588331019675845000 * 2 := rfl
  have hBridge7 : (q11EdgeS002G001082X + frequencyEdge 0) = N3.frac (14538851998190682610581) (5019588331019675845000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge2).trans (N3.add hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS002G001082F00U = N3.frac (14538851998190682610581) (5019588331019675845000) := rfl
  have hInt9 : (5019588331019675845000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (5019588331019675845000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (14538851998190682610581 : Int) * 5019588331019675845000 = (14538851998190682610581 : Int) * 5019588331019675845000 := rfl
  have hBridge12 : (q11EdgeS002G001082X + frequencyEdge 0) = q11EdgeS002G001082F00U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS002G001082F00LogArgument_exact : q11EdgeS002G001082F00U ^ 2 + q11EdgeS002G001082Y ^ 2 = q11EdgeS002G001082F00LogArgument := by
  have hBridge1 : q11EdgeS002G001082F00U = N3.frac (14538851998190682610581) (5019588331019675845000) := rfl
  have hInt2 : (5019588331019675845000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (5019588331019675845000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (25196267012908894844929516528876464025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (14538851998190682610581 : Int) * (14538851998190682610581 : Int) * (25196267012908894844929516528876464025000000 : Int) = (211378217425293204511695215439653985293157561 : Int) * 5019588331019675845000 * 5019588331019675845000 := rfl
  have hBridge6 : (q11EdgeS002G001082F00U * q11EdgeS002G001082F00U) = N3.frac (211378217425293204511695215439653985293157561) (25196267012908894844929516528876464025000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G001082F00U ^ 2) = (q11EdgeS002G001082F00U * q11EdgeS002G001082F00U) := pow_two q11EdgeS002G001082F00U
  have hBridge8 : (q11EdgeS002G001082F00U ^ 2) = N3.frac (211378217425293204511695215439653985293157561) (25196267012908894844929516528876464025000000) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G001082Y = N3.frac (143333992270000000) (1003917666203935169) := rfl
  have hInt10 : (1003917666203935169 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1003917666203935169 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1007850680516355793797180661155058561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (143333992270000000 : Int) * (143333992270000000 : Int) * (1007850680516355793797180661155058561 : Int) = (20544633340056419752900000000000000 : Int) * 1003917666203935169 * 1003917666203935169 := rfl
  have hBridge14 : (q11EdgeS002G001082Y * q11EdgeS002G001082Y) = N3.frac (20544633340056419752900000000000000) (1007850680516355793797180661155058561) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge9).trans (N3.mul hInt10 hInt11 hInt12 hInt13)
  have hBridge15 : (q11EdgeS002G001082Y ^ 2) = (q11EdgeS002G001082Y * q11EdgeS002G001082Y) := pow_two q11EdgeS002G001082Y
  have hBridge16 : (q11EdgeS002G001082Y ^ 2) = N3.frac (20544633340056419752900000000000000) (1007850680516355793797180661155058561) := hBridge15.trans hBridge14
  have hInt17 : (25196267012908894844929516528876464025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1007850680516355793797180661155058561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (25196267012908894844929516528876464025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : ((211378217425293204511695215439653985293157561 : Int) * 1007850680516355793797180661155058561 + (20544633340056419752900000000000000 : Int) * 25196267012908894844929516528876464025000000) * (25196267012908894844929516528876464025000000 : Int) = (211891833258794615005517715439653985293157561 : Int) * 25196267012908894844929516528876464025000000 * 1007850680516355793797180661155058561 := rfl
  have hBridge21 : ((q11EdgeS002G001082F00U ^ 2) + (q11EdgeS002G001082Y ^ 2)) = N3.frac (211891833258794615005517715439653985293157561) (25196267012908894844929516528876464025000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS002G001082F00LogArgument = N3.frac (211891833258794615005517715439653985293157561) (25196267012908894844929516528876464025000000) := rfl
  have hInt23 : (25196267012908894844929516528876464025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (25196267012908894844929516528876464025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (211891833258794615005517715439653985293157561 : Int) * 25196267012908894844929516528876464025000000 = (211891833258794615005517715439653985293157561 : Int) * 25196267012908894844929516528876464025000000 := rfl
  have hBridge26 : ((q11EdgeS002G001082F00U ^ 2) + (q11EdgeS002G001082Y ^ 2)) = q11EdgeS002G001082F00LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS002G001082F00AtanArgument_exact : q11EdgeS002G001082F00U / q11EdgeS002G001082Y = q11EdgeS002G001082F00AtanArgument := by
  have hBridge1 : q11EdgeS002G001082F00U = N3.frac (14538851998190682610581) (5019588331019675845000) := rfl
  have hBridge2 : q11EdgeS002G001082Y = N3.frac (143333992270000000) (1003917666203935169) := rfl
  have hInt3 : (5019588331019675845000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1003917666203935169 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (102381423050000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (143333992270000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (14538851998190682610581 : Int) * 1003917666203935169 * (102381423050000000000 : Int) = (2076978856884383230083 : Int) * 5019588331019675845000 * (143333992270000000 : Int) := rfl
  have hBridge8 : (q11EdgeS002G001082F00U / q11EdgeS002G001082Y) = N3.frac (2076978856884383230083) (102381423050000000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS002G001082F00AtanArgument = N3.frac (2076978856884383230083) (102381423050000000000) := rfl
  have hInt10 : (102381423050000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (102381423050000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (2076978856884383230083 : Int) * 102381423050000000000 = (2076978856884383230083 : Int) * 102381423050000000000 := rfl
  have hBridge13 : (q11EdgeS002G001082F00U / q11EdgeS002G001082Y) = q11EdgeS002G001082F00AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS002G001082F00LogK : Int := 3
def q11EdgeS002G001082F00LogDown : Rat := ((1155813748021 : Rat) / 1099511627776)
def q11EdgeS002G001082F00LogUp : Rat := ((577906874011 : Rat) / 549755813888)
def q11EdgeS002G001082F00LogY : Rat := ((56302120245 : Rat) / 2255325375797)
theorem q11EdgeS002G001082F00LogK_exact : logRed q11EdgeS002G001082F00LogArgument = q11EdgeS002G001082F00LogK := by
  have hBridge1 : q11EdgeS002G001082F00LogArgument = N3.frac (211891833258794615005517715439653985293157561) (25196267012908894844929516528876464025000000) := rfl
  have hInt2 : (25196267012908894844929516528876464025000000 : Nat) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.natNe0 _ rfl
  have hInt3 : (11896044527501959190701186474397844102140041 : Int) * 211891833258794615005517715439653985293157561 + (-100041592755355978192884030482708900978738652 : Int) * 25196267012908894844929516528876464025000000 = 1 := rfl
  have hBridge4 : q11EdgeS002G001082F00LogArgument.num = (211891833258794615005517715439653985293157561 : Int) ∧ q11EdgeS002G001082F00LogArgument.den = (25196267012908894844929516528876464025000000 : Nat) := N3.canonical hInt2 (11896044527501959190701186474397844102140041) (-100041592755355978192884030482708900978738652) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 147 ≤ 211891833258794615005517715439653985293157561 := Nat.le_of_ble_eq_true rfl
  have hInt6 : (211891833258794615005517715439653985293157561 : Nat) < 2 ^ (147 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge7 : Nat.log2 211891833258794615005517715439653985293157561 = 147 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 144 ≤ 25196267012908894844929516528876464025000000 := Nat.le_of_ble_eq_true rfl
  have hInt9 : (25196267012908894844929516528876464025000000 : Nat) < 2 ^ (144 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge10 : Nat.log2 25196267012908894844929516528876464025000000 = 144 := N3.log2 hInt8 hInt9
  have hBridge11 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt12 : 0 ≤ (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3 rfl
  have hInt13 : ((2 : Int) ^ 3) = 8 := rfl
  have hBridge14 : pow2z (3 : Int) = (8 : Rat) := by rw [root129_pow2z_nonneg _ hInt12]; exact_mod_cast hInt13
  have hBridge15 : pow2z (3 : Int) = (8 : Rat) := hBridge14
  have hBridge16 : pow2z (3 : Int) = N3.frac (8) (1) := hBridge15.trans hBridge11
  have hInt17 : (25196267012908894844929516528876464025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (201570136103271158759436132231011712200000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (211891833258794615005517715439653985293157561 : Int) * 1 * (201570136103271158759436132231011712200000000 : Int) = (211891833258794615005517715439653985293157561 : Int) * 25196267012908894844929516528876464025000000 * (8 : Int) := rfl
  have hBridge22 : (q11EdgeS002G001082F00LogArgument / pow2z (3 : Int)) = N3.frac (211891833258794615005517715439653985293157561) (201570136103271158759436132231011712200000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt39 : 0 < (201570136103271158759436132231011712200000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 201570136103271158759436132231011712199999999 rfl
  have hInt40 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt41 : (211891833258794615005517715439653985293157561 : Int) * 3 ≤ (4 : Int) * 201570136103271158759436132231011712200000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 170605044636700790021191382605084892920527317 rfl
  have hBridge42 : (q11EdgeS002G001082F00LogArgument / pow2z (3 : Int)) ≤ ((4 : Rat) / (3 : Rat)) := by simpa only [hBridge22, hBridge30] using N3.le hInt39 hInt40 hInt41
  have hInt43 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt44 : 0 < (201570136103271158759436132231011712200000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 201570136103271158759436132231011712199999999 rfl
  have hInt45 : (2 : Int) * 201570136103271158759436132231011712200000000 ≤ (211891833258794615005517715439653985293157561 : Int) * 3 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 232535227569841527497680881856938531479472683 rfl
  have hBridge46 : ((2 : Rat) / (3 : Rat)) ≤ (q11EdgeS002G001082F00LogArgument / pow2z (3 : Int)) := by simpa only [hBridge38, hBridge22] using N3.le hInt43 hInt44 hInt45
  have hInt47 : (147 : Int) - 144 = 3 := rfl
  have he : (Nat.log2 q11EdgeS002G001082F00LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS002G001082F00LogArgument.den : Int) = 3 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 211891833258794615005517715439653985293157561 : Int) - (Nat.log2 25196267012908894844929516528876464025000000 : Int)) = 3
    rw [hBridge7, hBridge10]
    exact hInt47
  exact root129_logRed_middle q11EdgeS002G001082F00LogArgument (3) he hBridge42 hBridge46
theorem q11EdgeS002G001082F00LogDown_exact : rdn (q11EdgeS002G001082F00LogArgument / pow2z q11EdgeS002G001082F00LogK) = q11EdgeS002G001082F00LogDown := by
  have hBridge1 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt2 : 0 ≤ (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3 rfl
  have hInt3 : ((2 : Int) ^ 3) = 8 := rfl
  have hBridge4 : pow2z (3 : Int) = (8 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (3 : Int) = (8 : Rat) := hBridge4
  have hBridge6 : pow2z (3 : Int) = N3.frac (8) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS002G001082F00LogK = pow2z (3 : Int) := by simp only [q11EdgeS002G001082F00LogK]
  have hBridge8 : pow2z q11EdgeS002G001082F00LogK = N3.frac (8) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G001082F00LogArgument = N3.frac (211891833258794615005517715439653985293157561) (25196267012908894844929516528876464025000000) := rfl
  have hInt10 : (25196267012908894844929516528876464025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (201570136103271158759436132231011712200000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (211891833258794615005517715439653985293157561 : Int) * 1 * (201570136103271158759436132231011712200000000 : Int) = (211891833258794615005517715439653985293157561 : Int) * 25196267012908894844929516528876464025000000 * (8 : Int) := rfl
  have hBridge15 : (q11EdgeS002G001082F00LogArgument / pow2z q11EdgeS002G001082F00LogK) = N3.frac (211891833258794615005517715439653985293157561) (201570136103271158759436132231011712200000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (201570136103271158759436132231011712200000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : (1155813748021 : Int) * 201570136103271158759436132231011712200000000 ≤ (211891833258794615005517715439653985293157561 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 193115888164417830161313181254662893752014336 rfl
  have hInt18 : (211891833258794615005517715439653985293157561 : Int) * 1099511627776 < ((1155813748021 : Int)+1) * 201570136103271158759436132231011712200000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 8454247938853328598122950976348818447985663 rfl
  have hBridge19 : (rdn (q11EdgeS002G001082F00LogArgument / pow2z q11EdgeS002G001082F00LogK)) = N3.frac (1155813748021) 1099511627776 := root129_rdn_cert (1155813748021 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS002G001082F00LogDown = N3.frac (1155813748021) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1155813748021 : Int) * 1099511627776 = (1155813748021 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn (q11EdgeS002G001082F00LogArgument / pow2z q11EdgeS002G001082F00LogK)) = q11EdgeS002G001082F00LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS002G001082F00LogUp_exact : rup (q11EdgeS002G001082F00LogArgument / pow2z q11EdgeS002G001082F00LogK) = q11EdgeS002G001082F00LogUp := by
  have hBridge1 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt2 : 0 ≤ (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3 rfl
  have hInt3 : ((2 : Int) ^ 3) = 8 := rfl
  have hBridge4 : pow2z (3 : Int) = (8 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (3 : Int) = (8 : Rat) := hBridge4
  have hBridge6 : pow2z (3 : Int) = N3.frac (8) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS002G001082F00LogK = pow2z (3 : Int) := by simp only [q11EdgeS002G001082F00LogK]
  have hBridge8 : pow2z q11EdgeS002G001082F00LogK = N3.frac (8) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G001082F00LogArgument = N3.frac (211891833258794615005517715439653985293157561) (25196267012908894844929516528876464025000000) := rfl
  have hInt10 : (25196267012908894844929516528876464025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (201570136103271158759436132231011712200000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (211891833258794615005517715439653985293157561 : Int) * 1 * (201570136103271158759436132231011712200000000 : Int) = (211891833258794615005517715439653985293157561 : Int) * 25196267012908894844929516528876464025000000 * (8 : Int) := rfl
  have hBridge15 : (q11EdgeS002G001082F00LogArgument / pow2z q11EdgeS002G001082F00LogK) = N3.frac (211891833258794615005517715439653985293157561) (201570136103271158759436132231011712200000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (201570136103271158759436132231011712200000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : ((1155813748022 : Int)-1) * 201570136103271158759436132231011712200000000 < (211891833258794615005517715439653985293157561 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 193115888164417830161313181254662893752014335 rfl
  have hInt18 : (211891833258794615005517715439653985293157561 : Int) * 1099511627776 ≤ (1155813748022 : Int) * 201570136103271158759436132231011712200000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 8454247938853328598122950976348818447985664 rfl
  have hBridge19 : (rup (q11EdgeS002G001082F00LogArgument / pow2z q11EdgeS002G001082F00LogK)) = N3.frac (1155813748022) 1099511627776 := root129_rup_cert (1155813748022 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS002G001082F00LogUp = N3.frac (577906874011) (549755813888) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1155813748022 : Int) * 549755813888 = (577906874011 : Int) * 1099511627776 := rfl
  have hBridge24 : (rup (q11EdgeS002G001082F00LogArgument / pow2z q11EdgeS002G001082F00LogK)) = q11EdgeS002G001082F00LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS002G001082F00LogY_exact : logCoordinate q11EdgeS002G001082F00LogDown = q11EdgeS002G001082F00LogY := by
  have hBridge1 : q11EdgeS002G001082F00LogDown = N3.frac (1155813748021) (1099511627776) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((1155813748021 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (56302120245 : Int) * 1099511627776 * 1 := rfl
  have hBridge7 : (q11EdgeS002G001082F00LogDown - (1 : Rat)) = N3.frac (56302120245) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : ((1155813748021 : Int) * 1 + (1 : Int) * 1099511627776) * (1099511627776 : Int) = (2255325375797 : Int) * 1099511627776 * 1 := rfl
  have hBridge13 : (q11EdgeS002G001082F00LogDown + (1 : Rat)) = N3.frac (2255325375797) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (2255325375797 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (2255325375797 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (56302120245 : Int) * 1099511627776 * (2255325375797 : Int) = (56302120245 : Int) * 1099511627776 * (2255325375797 : Int) := rfl
  have hBridge19 : ((q11EdgeS002G001082F00LogDown - (1 : Rat)) / (q11EdgeS002G001082F00LogDown + (1 : Rat))) = N3.frac (56302120245) (2255325375797) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS002G001082F00LogDown = ((q11EdgeS002G001082F00LogDown - (1 : Rat)) / (q11EdgeS002G001082F00LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS002G001082F00LogDown = N3.frac (56302120245) (2255325375797) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS002G001082F00LogY = N3.frac (56302120245) (2255325375797) := rfl
  have hInt23 : (2255325375797 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (2255325375797 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (56302120245 : Int) * 2255325375797 = (56302120245 : Int) * 2255325375797 := rfl
  have hBridge26 : logCoordinate q11EdgeS002G001082F00LogDown = q11EdgeS002G001082F00LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS002G001082F00LogH0 : Rat := ((37460622652007324659073280228711450776668171611136601622246984606807178081271893249150709434551951176522065759248526325044964 : Rat) / 37452839473048945035038980634612138907414478991859287009139447730791554879571841812434574219183371378694471423674985914595539)
def q11EdgeS002G001082F00LogH1 : Rat := ((7365950076552140812281540145212122178906396741927450995733093634967624913186690758238932114503067531 : Rat) / 22089586743497252732885567290472286551318429579785670638080936971281780573466788306531825219858762113)
def q11EdgeS002G001082F00LogH2 : Rat := ((1448242536225217244950952918307910964939780215114732580329806991779454691744 : Rat) / 7237989152399663716783421242692130199423925218681485115100181596985107638095)
def q11EdgeS002G001082F00LogH3 : Rat := ((284734489721018487737255217263611246385651916326791 : Rat) / 1992175298072019499812925962745326835758876497973437)
def q11EdgeS002G001082F00LogH4 : Rat := ((55979947416549413956977524 : Rat) / 503562762520674048065135691)
def q11EdgeS002G001082F00LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS002G001082F00LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS002G001082F00LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS002G001082F00LogP1 : Rat := ((3169928744082438860025 : Rat) / 5086492550713879273385209)
def q11EdgeS002G001082F00LogP2 : Rat := ((10048448242560068160038476282842221543000625 : Rat) / 25872406468467785711856181334354893970894499973681)
def q11EdgeS002G001082F00LogP3 : Rat := ((31852864917515826825242024821643703330869225408408468042862515625 : Rat) / 131599802770902976668789477139856912716798640339663365729094210854274684329)
def q11EdgeS002G001082F00LogP4 : Rat := ((100971312083408522400591279657258115936149960976445296477099271474846853625928750390625 : Rat) / 669381416469613719178350523953705653070255441811686989032755665796417593135357221410055309692689761)
def q11EdgeS002G001082F00LogP5 : Rat := ((320071864500915160515586886284359391414186561788667740716705304507921526765936544633623019589075898447265625 : Rat) / 3404803588458995003185361875873830809764952635623571546285404339162868625415621982948597656289397398063133765788635083145049)
def q11EdgeS002G001082F00LogP6 : Rat := ((1014605003453510541259264442264395066619298687808018237529955299245110685169211157162901892396570171906133933901820245703369140625 : Rat) / 17318508089340562775938028979377564980202655473245649455369826141831235171730990272875072016021370128908539576056321248219367087488506465412598180241)
theorem q11EdgeS002G001082F00LogH6_exact : hsum (q11EdgeS002G001082F00LogY ^ 2) 6 0 = q11EdgeS002G001082F00LogH6 := by
  have hBridge1 : q11EdgeS002G001082F00LogY = N3.frac (56302120245) (2255325375797) := rfl
  have hInt2 : (2255325375797 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2255325375797 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (5086492550713879273385209 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (56302120245 : Int) * (56302120245 : Int) * (5086492550713879273385209 : Int) = (3169928744082438860025 : Int) * 2255325375797 * 2255325375797 := rfl
  have hBridge6 : (q11EdgeS002G001082F00LogY * q11EdgeS002G001082F00LogY) = N3.frac (3169928744082438860025) (5086492550713879273385209) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G001082F00LogY ^ 2) = (q11EdgeS002G001082F00LogY * q11EdgeS002G001082F00LogY) := pow_two q11EdgeS002G001082F00LogY
  have hBridge8 : (q11EdgeS002G001082F00LogY ^ 2) = N3.frac (3169928744082438860025) (5086492550713879273385209) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G001082F00LogH6 = N3.frac (0) (1) := rfl
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge14 : (0 : Rat) = q11EdgeS002G001082F00LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS002G001082F00LogH5_exact : hsum (q11EdgeS002G001082F00LogY ^ 2) 5 1 = q11EdgeS002G001082F00LogH5 := by
  have hBridge1 : q11EdgeS002G001082F00LogY = N3.frac (56302120245) (2255325375797) := rfl
  have hInt2 : (2255325375797 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2255325375797 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (5086492550713879273385209 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (56302120245 : Int) * (56302120245 : Int) * (5086492550713879273385209 : Int) = (3169928744082438860025 : Int) * 2255325375797 * 2255325375797 := rfl
  have hBridge6 : (q11EdgeS002G001082F00LogY * q11EdgeS002G001082F00LogY) = N3.frac (3169928744082438860025) (5086492550713879273385209) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G001082F00LogY ^ 2) = (q11EdgeS002G001082F00LogY * q11EdgeS002G001082F00LogY) := pow_two q11EdgeS002G001082F00LogY
  have hBridge8 : (q11EdgeS002G001082F00LogY ^ 2) = N3.frac (3169928744082438860025) (5086492550713879273385209) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G001082F00LogH5 = N3.frac (1) (11) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G001082F00LogH6 = N3.frac (0) (1) := rfl
  have hInt19 : (5086492550713879273385209 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (3169928744082438860025 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 5086492550713879273385209 * 1 := rfl
  have hBridge23 : ((q11EdgeS002G001082F00LogY ^ 2) * q11EdgeS002G001082F00LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS002G001082F00LogY ^ 2) * q11EdgeS002G001082F00LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS002G001082F00LogY ^ 2) * q11EdgeS002G001082F00LogH6)) = q11EdgeS002G001082F00LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G001082F00LogY ^ 2) 5 0 q11EdgeS002G001082F00LogH6 q11EdgeS002G001082F00LogH5 q11EdgeS002G001082F00LogH6_exact hBridge32
theorem q11EdgeS002G001082F00LogH4_exact : hsum (q11EdgeS002G001082F00LogY ^ 2) 4 2 = q11EdgeS002G001082F00LogH4 := by
  have hBridge1 : q11EdgeS002G001082F00LogY = N3.frac (56302120245) (2255325375797) := rfl
  have hInt2 : (2255325375797 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2255325375797 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (5086492550713879273385209 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (56302120245 : Int) * (56302120245 : Int) * (5086492550713879273385209 : Int) = (3169928744082438860025 : Int) * 2255325375797 * 2255325375797 := rfl
  have hBridge6 : (q11EdgeS002G001082F00LogY * q11EdgeS002G001082F00LogY) = N3.frac (3169928744082438860025) (5086492550713879273385209) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G001082F00LogY ^ 2) = (q11EdgeS002G001082F00LogY * q11EdgeS002G001082F00LogY) := pow_two q11EdgeS002G001082F00LogY
  have hBridge8 : (q11EdgeS002G001082F00LogY ^ 2) = N3.frac (3169928744082438860025) (5086492550713879273385209) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G001082F00LogH4 = N3.frac (55979947416549413956977524) (503562762520674048065135691) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G001082F00LogH5 = N3.frac (1) (11) := rfl
  have hInt19 : (5086492550713879273385209 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (55951418057852672007237299 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (3169928744082438860025 : Int) * (1 : Int) * (55951418057852672007237299 : Int) = (3169928744082438860025 : Int) * 5086492550713879273385209 * 11 := rfl
  have hBridge23 : ((q11EdgeS002G001082F00LogY ^ 2) * q11EdgeS002G001082F00LogH5) = N3.frac (3169928744082438860025) (55951418057852672007237299) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (55951418057852672007237299 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (503562762520674048065135691 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 55951418057852672007237299 + (3169928744082438860025 : Int) * 9) * (503562762520674048065135691 : Int) = (55979947416549413956977524 : Int) * 9 * 55951418057852672007237299 := rfl
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS002G001082F00LogY ^ 2) * q11EdgeS002G001082F00LogH5)) = N3.frac (55979947416549413956977524) (503562762520674048065135691) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (503562762520674048065135691 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (503562762520674048065135691 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (55979947416549413956977524 : Int) * 503562762520674048065135691 = (55979947416549413956977524 : Int) * 503562762520674048065135691 := rfl
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS002G001082F00LogY ^ 2) * q11EdgeS002G001082F00LogH5)) = q11EdgeS002G001082F00LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G001082F00LogY ^ 2) 4 1 q11EdgeS002G001082F00LogH5 q11EdgeS002G001082F00LogH4 q11EdgeS002G001082F00LogH5_exact hBridge32
theorem q11EdgeS002G001082F00LogH3_exact : hsum (q11EdgeS002G001082F00LogY ^ 2) 3 3 = q11EdgeS002G001082F00LogH3 := by
  have hBridge1 : q11EdgeS002G001082F00LogY = N3.frac (56302120245) (2255325375797) := rfl
  have hInt2 : (2255325375797 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2255325375797 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (5086492550713879273385209 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (56302120245 : Int) * (56302120245 : Int) * (5086492550713879273385209 : Int) = (3169928744082438860025 : Int) * 2255325375797 * 2255325375797 := rfl
  have hBridge6 : (q11EdgeS002G001082F00LogY * q11EdgeS002G001082F00LogY) = N3.frac (3169928744082438860025) (5086492550713879273385209) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G001082F00LogY ^ 2) = (q11EdgeS002G001082F00LogY * q11EdgeS002G001082F00LogY) := pow_two q11EdgeS002G001082F00LogY
  have hBridge8 : (q11EdgeS002G001082F00LogY ^ 2) = N3.frac (3169928744082438860025) (5086492550713879273385209) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G001082F00LogH3 = N3.frac (284734489721018487737255217263611246385651916326791) (1992175298072019499812925962745326835758876497973437) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G001082F00LogH4 = N3.frac (55979947416549413956977524) (503562762520674048065135691) := rfl
  have hInt19 : (5086492550713879273385209 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (503562762520674048065135691 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (284596471153145642830417994677903833679839499710491 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (3169928744082438860025 : Int) * (55979947416549413956977524 : Int) * (284596471153145642830417994677903833679839499710491 : Int) = (19716938267549272405317512243916100830345230900 : Int) * 5086492550713879273385209 * 503562762520674048065135691 := rfl
  have hBridge23 : ((q11EdgeS002G001082F00LogY ^ 2) * q11EdgeS002G001082F00LogH4) = N3.frac (19716938267549272405317512243916100830345230900) (284596471153145642830417994677903833679839499710491) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (284596471153145642830417994677903833679839499710491 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1992175298072019499812925962745326835758876497973437 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 284596471153145642830417994677903833679839499710491 + (19716938267549272405317512243916100830345230900 : Int) * 7) * (1992175298072019499812925962745326835758876497973437 : Int) = (284734489721018487737255217263611246385651916326791 : Int) * 7 * 284596471153145642830417994677903833679839499710491 := rfl
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS002G001082F00LogY ^ 2) * q11EdgeS002G001082F00LogH4)) = N3.frac (284734489721018487737255217263611246385651916326791) (1992175298072019499812925962745326835758876497973437) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (1992175298072019499812925962745326835758876497973437 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (1992175298072019499812925962745326835758876497973437 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (284734489721018487737255217263611246385651916326791 : Int) * 1992175298072019499812925962745326835758876497973437 = (284734489721018487737255217263611246385651916326791 : Int) * 1992175298072019499812925962745326835758876497973437 := rfl
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS002G001082F00LogY ^ 2) * q11EdgeS002G001082F00LogH4)) = q11EdgeS002G001082F00LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G001082F00LogY ^ 2) 3 2 q11EdgeS002G001082F00LogH4 q11EdgeS002G001082F00LogH3 q11EdgeS002G001082F00LogH4_exact hBridge32
theorem q11EdgeS002G001082F00LogH2_exact : hsum (q11EdgeS002G001082F00LogY ^ 2) 2 4 = q11EdgeS002G001082F00LogH2 := by
  have hBridge1 : q11EdgeS002G001082F00LogY = N3.frac (56302120245) (2255325375797) := rfl
  have hInt2 : (2255325375797 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2255325375797 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (5086492550713879273385209 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (56302120245 : Int) * (56302120245 : Int) * (5086492550713879273385209 : Int) = (3169928744082438860025 : Int) * 2255325375797 * 2255325375797 := rfl
  have hBridge6 : (q11EdgeS002G001082F00LogY * q11EdgeS002G001082F00LogY) = N3.frac (3169928744082438860025) (5086492550713879273385209) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G001082F00LogY ^ 2) = (q11EdgeS002G001082F00LogY * q11EdgeS002G001082F00LogY) := pow_two q11EdgeS002G001082F00LogY
  have hBridge8 : (q11EdgeS002G001082F00LogY ^ 2) = N3.frac (3169928744082438860025) (5086492550713879273385209) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G001082F00LogH2 = N3.frac (1448242536225217244950952918307910964939780215114732580329806991779454691744) (7237989152399663716783421242692130199423925218681485115100181596985107638095) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G001082F00LogH3 = N3.frac (284734489721018487737255217263611246385651916326791) (1992175298072019499812925962745326835758876497973437) := rfl
  have hInt19 : (5086492550713879273385209 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1992175298072019499812925962745326835758876497973437 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1447597830479932743356684248538426039884785043736297023020036319397021527619 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (3169928744082438860025 : Int) * (284734489721018487737255217263611246385651916326791 : Int) * (1447597830479932743356684248538426039884785043736297023020036319397021527619 : Int) = (128941149056900318853733953896985010999034275687111461954134476486632825 : Int) * 5086492550713879273385209 * 1992175298072019499812925962745326835758876497973437 := rfl
  have hBridge23 : ((q11EdgeS002G001082F00LogY ^ 2) * q11EdgeS002G001082F00LogH3) = N3.frac (128941149056900318853733953896985010999034275687111461954134476486632825) (1447597830479932743356684248538426039884785043736297023020036319397021527619) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1447597830479932743356684248538426039884785043736297023020036319397021527619 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (7237989152399663716783421242692130199423925218681485115100181596985107638095 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1447597830479932743356684248538426039884785043736297023020036319397021527619 + (128941149056900318853733953896985010999034275687111461954134476486632825 : Int) * 5) * (7237989152399663716783421242692130199423925218681485115100181596985107638095 : Int) = (1448242536225217244950952918307910964939780215114732580329806991779454691744 : Int) * 5 * 1447597830479932743356684248538426039884785043736297023020036319397021527619 := rfl
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS002G001082F00LogY ^ 2) * q11EdgeS002G001082F00LogH3)) = N3.frac (1448242536225217244950952918307910964939780215114732580329806991779454691744) (7237989152399663716783421242692130199423925218681485115100181596985107638095) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (7237989152399663716783421242692130199423925218681485115100181596985107638095 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (7237989152399663716783421242692130199423925218681485115100181596985107638095 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1448242536225217244950952918307910964939780215114732580329806991779454691744 : Int) * 7237989152399663716783421242692130199423925218681485115100181596985107638095 = (1448242536225217244950952918307910964939780215114732580329806991779454691744 : Int) * 7237989152399663716783421242692130199423925218681485115100181596985107638095 := rfl
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS002G001082F00LogY ^ 2) * q11EdgeS002G001082F00LogH3)) = q11EdgeS002G001082F00LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G001082F00LogY ^ 2) 2 3 q11EdgeS002G001082F00LogH3 q11EdgeS002G001082F00LogH2 q11EdgeS002G001082F00LogH3_exact hBridge32
theorem q11EdgeS002G001082F00LogH1_exact : hsum (q11EdgeS002G001082F00LogY ^ 2) 1 5 = q11EdgeS002G001082F00LogH1 := by
  have hBridge1 : q11EdgeS002G001082F00LogY = N3.frac (56302120245) (2255325375797) := rfl
  have hInt2 : (2255325375797 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2255325375797 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (5086492550713879273385209 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (56302120245 : Int) * (56302120245 : Int) * (5086492550713879273385209 : Int) = (3169928744082438860025 : Int) * 2255325375797 * 2255325375797 := rfl
  have hBridge6 : (q11EdgeS002G001082F00LogY * q11EdgeS002G001082F00LogY) = N3.frac (3169928744082438860025) (5086492550713879273385209) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G001082F00LogY ^ 2) = (q11EdgeS002G001082F00LogY * q11EdgeS002G001082F00LogY) := pow_two q11EdgeS002G001082F00LogY
  have hBridge8 : (q11EdgeS002G001082F00LogY ^ 2) = N3.frac (3169928744082438860025) (5086492550713879273385209) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G001082F00LogH1 = N3.frac (7365950076552140812281540145212122178906396741927450995733093634967624913186690758238932114503067531) (22089586743497252732885567290472286551318429579785670638080936971281780573466788306531825219858762113) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G001082F00LogH2 = N3.frac (1448242536225217244950952918307910964939780215114732580329806991779454691744) (7237989152399663716783421242692130199423925218681485115100181596985107638095) := rfl
  have hInt19 : (5086492550713879273385209 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (7237989152399663716783421242692130199423925218681485115100181596985107638095 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (7363195581165750910961855763490762183772809859928556879360312323760593524488929435510608406619587371 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (3169928744082438860025 : Int) * (1448242536225217244950952918307910964939780215114732580329806991779454691744 : Int) * (7363195581165750910961855763490762183772809859928556879360312323760593524488929435510608406619587371 : Int) = (918165128796633773228127240453331711195627332964705457593770402343796232587107576107902627826720 : Int) * 5086492550713879273385209 * 7237989152399663716783421242692130199423925218681485115100181596985107638095 := rfl
  have hBridge23 : ((q11EdgeS002G001082F00LogY ^ 2) * q11EdgeS002G001082F00LogH2) = N3.frac (918165128796633773228127240453331711195627332964705457593770402343796232587107576107902627826720) (7363195581165750910961855763490762183772809859928556879360312323760593524488929435510608406619587371) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (7363195581165750910961855763490762183772809859928556879360312323760593524488929435510608406619587371 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (22089586743497252732885567290472286551318429579785670638080936971281780573466788306531825219858762113 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 7363195581165750910961855763490762183772809859928556879360312323760593524488929435510608406619587371 + (918165128796633773228127240453331711195627332964705457593770402343796232587107576107902627826720 : Int) * 3) * (22089586743497252732885567290472286551318429579785670638080936971281780573466788306531825219858762113 : Int) = (7365950076552140812281540145212122178906396741927450995733093634967624913186690758238932114503067531 : Int) * 3 * 7363195581165750910961855763490762183772809859928556879360312323760593524488929435510608406619587371 := rfl
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS002G001082F00LogY ^ 2) * q11EdgeS002G001082F00LogH2)) = N3.frac (7365950076552140812281540145212122178906396741927450995733093634967624913186690758238932114503067531) (22089586743497252732885567290472286551318429579785670638080936971281780573466788306531825219858762113) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (22089586743497252732885567290472286551318429579785670638080936971281780573466788306531825219858762113 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (22089586743497252732885567290472286551318429579785670638080936971281780573466788306531825219858762113 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (7365950076552140812281540145212122178906396741927450995733093634967624913186690758238932114503067531 : Int) * 22089586743497252732885567290472286551318429579785670638080936971281780573466788306531825219858762113 = (7365950076552140812281540145212122178906396741927450995733093634967624913186690758238932114503067531 : Int) * 22089586743497252732885567290472286551318429579785670638080936971281780573466788306531825219858762113 := rfl
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS002G001082F00LogY ^ 2) * q11EdgeS002G001082F00LogH2)) = q11EdgeS002G001082F00LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G001082F00LogY ^ 2) 1 4 q11EdgeS002G001082F00LogH2 q11EdgeS002G001082F00LogH1 q11EdgeS002G001082F00LogH2_exact hBridge32
theorem q11EdgeS002G001082F00LogH0_exact : hsum (q11EdgeS002G001082F00LogY ^ 2) 0 6 = q11EdgeS002G001082F00LogH0 := by
  have hBridge1 : q11EdgeS002G001082F00LogY = N3.frac (56302120245) (2255325375797) := rfl
  have hInt2 : (2255325375797 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2255325375797 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (5086492550713879273385209 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (56302120245 : Int) * (56302120245 : Int) * (5086492550713879273385209 : Int) = (3169928744082438860025 : Int) * 2255325375797 * 2255325375797 := rfl
  have hBridge6 : (q11EdgeS002G001082F00LogY * q11EdgeS002G001082F00LogY) = N3.frac (3169928744082438860025) (5086492550713879273385209) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G001082F00LogY ^ 2) = (q11EdgeS002G001082F00LogY * q11EdgeS002G001082F00LogY) := pow_two q11EdgeS002G001082F00LogY
  have hBridge8 : (q11EdgeS002G001082F00LogY ^ 2) = N3.frac (3169928744082438860025) (5086492550713879273385209) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G001082F00LogH0 = N3.frac (37460622652007324659073280228711450776668171611136601622246984606807178081271893249150709434551951176522065759248526325044964) (37452839473048945035038980634612138907414478991859287009139447730791554879571841812434574219183371378694471423674985914595539) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G001082F00LogH1 = N3.frac (7365950076552140812281540145212122178906396741927450995733093634967624913186690758238932114503067531) (22089586743497252732885567290472286551318429579785670638080936971281780573466788306531825219858762113) := rfl
  have hInt19 : (5086492550713879273385209 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (22089586743497252732885567290472286551318429579785670638080936971281780573466788306531825219858762113 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (37452839473048945035038980634612138907414478991859287009139447730791554879571841812434574219183371378694471423674985914595539 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (3169928744082438860025 : Int) * (7365950076552140812281540145212122178906396741927450995733093634967624913186690758238932114503067531 : Int) * (37452839473048945035038980634612138907414478991859287009139447730791554879571841812434574219183371378694471423674985914595539 : Int) = (7783178958379624034299594099311869253692619277314613107536876015623201700051436716135215368579797827594335573540410449425 : Int) * 5086492550713879273385209 * 22089586743497252732885567290472286551318429579785670638080936971281780573466788306531825219858762113 := rfl
  have hBridge23 : ((q11EdgeS002G001082F00LogY ^ 2) * q11EdgeS002G001082F00LogH1) = N3.frac (7783178958379624034299594099311869253692619277314613107536876015623201700051436716135215368579797827594335573540410449425) (37452839473048945035038980634612138907414478991859287009139447730791554879571841812434574219183371378694471423674985914595539) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (37452839473048945035038980634612138907414478991859287009139447730791554879571841812434574219183371378694471423674985914595539 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (37452839473048945035038980634612138907414478991859287009139447730791554879571841812434574219183371378694471423674985914595539 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 37452839473048945035038980634612138907414478991859287009139447730791554879571841812434574219183371378694471423674985914595539 + (7783178958379624034299594099311869253692619277314613107536876015623201700051436716135215368579797827594335573540410449425 : Int) * 1) * (37452839473048945035038980634612138907414478991859287009139447730791554879571841812434574219183371378694471423674985914595539 : Int) = (37460622652007324659073280228711450776668171611136601622246984606807178081271893249150709434551951176522065759248526325044964 : Int) * 1 * 37452839473048945035038980634612138907414478991859287009139447730791554879571841812434574219183371378694471423674985914595539 := rfl
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS002G001082F00LogY ^ 2) * q11EdgeS002G001082F00LogH1)) = N3.frac (37460622652007324659073280228711450776668171611136601622246984606807178081271893249150709434551951176522065759248526325044964) (37452839473048945035038980634612138907414478991859287009139447730791554879571841812434574219183371378694471423674985914595539) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (37452839473048945035038980634612138907414478991859287009139447730791554879571841812434574219183371378694471423674985914595539 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (37452839473048945035038980634612138907414478991859287009139447730791554879571841812434574219183371378694471423674985914595539 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (37460622652007324659073280228711450776668171611136601622246984606807178081271893249150709434551951176522065759248526325044964 : Int) * 37452839473048945035038980634612138907414478991859287009139447730791554879571841812434574219183371378694471423674985914595539 = (37460622652007324659073280228711450776668171611136601622246984606807178081271893249150709434551951176522065759248526325044964 : Int) * 37452839473048945035038980634612138907414478991859287009139447730791554879571841812434574219183371378694471423674985914595539 := rfl
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS002G001082F00LogY ^ 2) * q11EdgeS002G001082F00LogH1)) = q11EdgeS002G001082F00LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G001082F00LogY ^ 2) 0 5 q11EdgeS002G001082F00LogH1 q11EdgeS002G001082F00LogH0 q11EdgeS002G001082F00LogH1_exact hBridge32
theorem q11EdgeS002G001082F00LogP0_exact : (q11EdgeS002G001082F00LogY ^ 2) ^ (0 : Nat) = q11EdgeS002G001082F00LogP0 := by
  have hBridge1 : q11EdgeS002G001082F00LogP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS002G001082F00LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS002G001082F00LogP1_exact : (q11EdgeS002G001082F00LogY ^ 2) ^ (1 : Nat) = q11EdgeS002G001082F00LogP1 := by
  have hBridge1 : q11EdgeS002G001082F00LogP1 = N3.frac (3169928744082438860025) (5086492550713879273385209) := rfl
  have hBridge2 : q11EdgeS002G001082F00LogP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS002G001082F00LogY = N3.frac (56302120245) (2255325375797) := rfl
  have hInt4 : (2255325375797 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2255325375797 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (5086492550713879273385209 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (56302120245 : Int) * (56302120245 : Int) * (5086492550713879273385209 : Int) = (3169928744082438860025 : Int) * 2255325375797 * 2255325375797 := rfl
  have hBridge8 : (q11EdgeS002G001082F00LogY * q11EdgeS002G001082F00LogY) = N3.frac (3169928744082438860025) (5086492550713879273385209) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G001082F00LogY ^ 2) = (q11EdgeS002G001082F00LogY * q11EdgeS002G001082F00LogY) := pow_two q11EdgeS002G001082F00LogY
  have hBridge10 : (q11EdgeS002G001082F00LogY ^ 2) = N3.frac (3169928744082438860025) (5086492550713879273385209) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (5086492550713879273385209 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (5086492550713879273385209 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) * (3169928744082438860025 : Int) * (5086492550713879273385209 : Int) = (3169928744082438860025 : Int) * 1 * 5086492550713879273385209 := rfl
  have hBridge15 : (q11EdgeS002G001082F00LogP0 * (q11EdgeS002G001082F00LogY ^ 2)) = N3.frac (3169928744082438860025) (5086492550713879273385209) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (5086492550713879273385209 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (5086492550713879273385209 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (3169928744082438860025 : Int) * 5086492550713879273385209 = (3169928744082438860025 : Int) * 5086492550713879273385209 := rfl
  have hBridge19 : (q11EdgeS002G001082F00LogP0 * (q11EdgeS002G001082F00LogY ^ 2)) = q11EdgeS002G001082F00LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G001082F00LogY ^ 2) 0 q11EdgeS002G001082F00LogP0 q11EdgeS002G001082F00LogP1 q11EdgeS002G001082F00LogP0_exact hBridge19
theorem q11EdgeS002G001082F00LogP2_exact : (q11EdgeS002G001082F00LogY ^ 2) ^ (2 : Nat) = q11EdgeS002G001082F00LogP2 := by
  have hBridge1 : q11EdgeS002G001082F00LogP2 = N3.frac (10048448242560068160038476282842221543000625) (25872406468467785711856181334354893970894499973681) := rfl
  have hBridge2 : q11EdgeS002G001082F00LogP1 = N3.frac (3169928744082438860025) (5086492550713879273385209) := rfl
  have hBridge3 : q11EdgeS002G001082F00LogY = N3.frac (56302120245) (2255325375797) := rfl
  have hInt4 : (2255325375797 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2255325375797 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (5086492550713879273385209 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (56302120245 : Int) * (56302120245 : Int) * (5086492550713879273385209 : Int) = (3169928744082438860025 : Int) * 2255325375797 * 2255325375797 := rfl
  have hBridge8 : (q11EdgeS002G001082F00LogY * q11EdgeS002G001082F00LogY) = N3.frac (3169928744082438860025) (5086492550713879273385209) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G001082F00LogY ^ 2) = (q11EdgeS002G001082F00LogY * q11EdgeS002G001082F00LogY) := pow_two q11EdgeS002G001082F00LogY
  have hBridge10 : (q11EdgeS002G001082F00LogY ^ 2) = N3.frac (3169928744082438860025) (5086492550713879273385209) := hBridge9.trans hBridge8
  have hInt11 : (5086492550713879273385209 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (5086492550713879273385209 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (25872406468467785711856181334354893970894499973681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3169928744082438860025 : Int) * (3169928744082438860025 : Int) * (25872406468467785711856181334354893970894499973681 : Int) = (10048448242560068160038476282842221543000625 : Int) * 5086492550713879273385209 * 5086492550713879273385209 := rfl
  have hBridge15 : (q11EdgeS002G001082F00LogP1 * (q11EdgeS002G001082F00LogY ^ 2)) = N3.frac (10048448242560068160038476282842221543000625) (25872406468467785711856181334354893970894499973681) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (25872406468467785711856181334354893970894499973681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (25872406468467785711856181334354893970894499973681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (10048448242560068160038476282842221543000625 : Int) * 25872406468467785711856181334354893970894499973681 = (10048448242560068160038476282842221543000625 : Int) * 25872406468467785711856181334354893970894499973681 := rfl
  have hBridge19 : (q11EdgeS002G001082F00LogP1 * (q11EdgeS002G001082F00LogY ^ 2)) = q11EdgeS002G001082F00LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G001082F00LogY ^ 2) 1 q11EdgeS002G001082F00LogP1 q11EdgeS002G001082F00LogP2 q11EdgeS002G001082F00LogP1_exact hBridge19
theorem q11EdgeS002G001082F00LogP3_exact : (q11EdgeS002G001082F00LogY ^ 2) ^ (3 : Nat) = q11EdgeS002G001082F00LogP3 := by
  have hBridge1 : q11EdgeS002G001082F00LogP3 = N3.frac (31852864917515826825242024821643703330869225408408468042862515625) (131599802770902976668789477139856912716798640339663365729094210854274684329) := rfl
  have hBridge2 : q11EdgeS002G001082F00LogP2 = N3.frac (10048448242560068160038476282842221543000625) (25872406468467785711856181334354893970894499973681) := rfl
  have hBridge3 : q11EdgeS002G001082F00LogY = N3.frac (56302120245) (2255325375797) := rfl
  have hInt4 : (2255325375797 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2255325375797 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (5086492550713879273385209 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (56302120245 : Int) * (56302120245 : Int) * (5086492550713879273385209 : Int) = (3169928744082438860025 : Int) * 2255325375797 * 2255325375797 := rfl
  have hBridge8 : (q11EdgeS002G001082F00LogY * q11EdgeS002G001082F00LogY) = N3.frac (3169928744082438860025) (5086492550713879273385209) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G001082F00LogY ^ 2) = (q11EdgeS002G001082F00LogY * q11EdgeS002G001082F00LogY) := pow_two q11EdgeS002G001082F00LogY
  have hBridge10 : (q11EdgeS002G001082F00LogY ^ 2) = N3.frac (3169928744082438860025) (5086492550713879273385209) := hBridge9.trans hBridge8
  have hInt11 : (25872406468467785711856181334354893970894499973681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (5086492550713879273385209 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (131599802770902976668789477139856912716798640339663365729094210854274684329 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (10048448242560068160038476282842221543000625 : Int) * (3169928744082438860025 : Int) * (131599802770902976668789477139856912716798640339663365729094210854274684329 : Int) = (31852864917515826825242024821643703330869225408408468042862515625 : Int) * 25872406468467785711856181334354893970894499973681 * 5086492550713879273385209 := rfl
  have hBridge15 : (q11EdgeS002G001082F00LogP2 * (q11EdgeS002G001082F00LogY ^ 2)) = N3.frac (31852864917515826825242024821643703330869225408408468042862515625) (131599802770902976668789477139856912716798640339663365729094210854274684329) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (131599802770902976668789477139856912716798640339663365729094210854274684329 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (131599802770902976668789477139856912716798640339663365729094210854274684329 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (31852864917515826825242024821643703330869225408408468042862515625 : Int) * 131599802770902976668789477139856912716798640339663365729094210854274684329 = (31852864917515826825242024821643703330869225408408468042862515625 : Int) * 131599802770902976668789477139856912716798640339663365729094210854274684329 := rfl
  have hBridge19 : (q11EdgeS002G001082F00LogP2 * (q11EdgeS002G001082F00LogY ^ 2)) = q11EdgeS002G001082F00LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G001082F00LogY ^ 2) 2 q11EdgeS002G001082F00LogP2 q11EdgeS002G001082F00LogP3 q11EdgeS002G001082F00LogP2_exact hBridge19
theorem q11EdgeS002G001082F00LogP4_exact : (q11EdgeS002G001082F00LogY ^ 2) ^ (4 : Nat) = q11EdgeS002G001082F00LogP4 := by
  have hBridge1 : q11EdgeS002G001082F00LogP4 = N3.frac (100971312083408522400591279657258115936149960976445296477099271474846853625928750390625) (669381416469613719178350523953705653070255441811686989032755665796417593135357221410055309692689761) := rfl
  have hBridge2 : q11EdgeS002G001082F00LogP3 = N3.frac (31852864917515826825242024821643703330869225408408468042862515625) (131599802770902976668789477139856912716798640339663365729094210854274684329) := rfl
  have hBridge3 : q11EdgeS002G001082F00LogY = N3.frac (56302120245) (2255325375797) := rfl
  have hInt4 : (2255325375797 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2255325375797 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (5086492550713879273385209 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (56302120245 : Int) * (56302120245 : Int) * (5086492550713879273385209 : Int) = (3169928744082438860025 : Int) * 2255325375797 * 2255325375797 := rfl
  have hBridge8 : (q11EdgeS002G001082F00LogY * q11EdgeS002G001082F00LogY) = N3.frac (3169928744082438860025) (5086492550713879273385209) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G001082F00LogY ^ 2) = (q11EdgeS002G001082F00LogY * q11EdgeS002G001082F00LogY) := pow_two q11EdgeS002G001082F00LogY
  have hBridge10 : (q11EdgeS002G001082F00LogY ^ 2) = N3.frac (3169928744082438860025) (5086492550713879273385209) := hBridge9.trans hBridge8
  have hInt11 : (131599802770902976668789477139856912716798640339663365729094210854274684329 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (5086492550713879273385209 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (669381416469613719178350523953705653070255441811686989032755665796417593135357221410055309692689761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (31852864917515826825242024821643703330869225408408468042862515625 : Int) * (3169928744082438860025 : Int) * (669381416469613719178350523953705653070255441811686989032755665796417593135357221410055309692689761 : Int) = (100971312083408522400591279657258115936149960976445296477099271474846853625928750390625 : Int) * 131599802770902976668789477139856912716798640339663365729094210854274684329 * 5086492550713879273385209 := rfl
  have hBridge15 : (q11EdgeS002G001082F00LogP3 * (q11EdgeS002G001082F00LogY ^ 2)) = N3.frac (100971312083408522400591279657258115936149960976445296477099271474846853625928750390625) (669381416469613719178350523953705653070255441811686989032755665796417593135357221410055309692689761) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (669381416469613719178350523953705653070255441811686989032755665796417593135357221410055309692689761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (669381416469613719178350523953705653070255441811686989032755665796417593135357221410055309692689761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (100971312083408522400591279657258115936149960976445296477099271474846853625928750390625 : Int) * 669381416469613719178350523953705653070255441811686989032755665796417593135357221410055309692689761 = (100971312083408522400591279657258115936149960976445296477099271474846853625928750390625 : Int) * 669381416469613719178350523953705653070255441811686989032755665796417593135357221410055309692689761 := rfl
  have hBridge19 : (q11EdgeS002G001082F00LogP3 * (q11EdgeS002G001082F00LogY ^ 2)) = q11EdgeS002G001082F00LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G001082F00LogY ^ 2) 3 q11EdgeS002G001082F00LogP3 q11EdgeS002G001082F00LogP4 q11EdgeS002G001082F00LogP3_exact hBridge19
theorem q11EdgeS002G001082F00LogP5_exact : (q11EdgeS002G001082F00LogY ^ 2) ^ (5 : Nat) = q11EdgeS002G001082F00LogP5 := by
  have hBridge1 : q11EdgeS002G001082F00LogP5 = N3.frac (320071864500915160515586886284359391414186561788667740716705304507921526765936544633623019589075898447265625) (3404803588458995003185361875873830809764952635623571546285404339162868625415621982948597656289397398063133765788635083145049) := rfl
  have hBridge2 : q11EdgeS002G001082F00LogP4 = N3.frac (100971312083408522400591279657258115936149960976445296477099271474846853625928750390625) (669381416469613719178350523953705653070255441811686989032755665796417593135357221410055309692689761) := rfl
  have hBridge3 : q11EdgeS002G001082F00LogY = N3.frac (56302120245) (2255325375797) := rfl
  have hInt4 : (2255325375797 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2255325375797 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (5086492550713879273385209 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (56302120245 : Int) * (56302120245 : Int) * (5086492550713879273385209 : Int) = (3169928744082438860025 : Int) * 2255325375797 * 2255325375797 := rfl
  have hBridge8 : (q11EdgeS002G001082F00LogY * q11EdgeS002G001082F00LogY) = N3.frac (3169928744082438860025) (5086492550713879273385209) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G001082F00LogY ^ 2) = (q11EdgeS002G001082F00LogY * q11EdgeS002G001082F00LogY) := pow_two q11EdgeS002G001082F00LogY
  have hBridge10 : (q11EdgeS002G001082F00LogY ^ 2) = N3.frac (3169928744082438860025) (5086492550713879273385209) := hBridge9.trans hBridge8
  have hInt11 : (669381416469613719178350523953705653070255441811686989032755665796417593135357221410055309692689761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (5086492550713879273385209 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (3404803588458995003185361875873830809764952635623571546285404339162868625415621982948597656289397398063133765788635083145049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (100971312083408522400591279657258115936149960976445296477099271474846853625928750390625 : Int) * (3169928744082438860025 : Int) * (3404803588458995003185361875873830809764952635623571546285404339162868625415621982948597656289397398063133765788635083145049 : Int) = (320071864500915160515586886284359391414186561788667740716705304507921526765936544633623019589075898447265625 : Int) * 669381416469613719178350523953705653070255441811686989032755665796417593135357221410055309692689761 * 5086492550713879273385209 := rfl
  have hBridge15 : (q11EdgeS002G001082F00LogP4 * (q11EdgeS002G001082F00LogY ^ 2)) = N3.frac (320071864500915160515586886284359391414186561788667740716705304507921526765936544633623019589075898447265625) (3404803588458995003185361875873830809764952635623571546285404339162868625415621982948597656289397398063133765788635083145049) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (3404803588458995003185361875873830809764952635623571546285404339162868625415621982948597656289397398063133765788635083145049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (3404803588458995003185361875873830809764952635623571546285404339162868625415621982948597656289397398063133765788635083145049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (320071864500915160515586886284359391414186561788667740716705304507921526765936544633623019589075898447265625 : Int) * 3404803588458995003185361875873830809764952635623571546285404339162868625415621982948597656289397398063133765788635083145049 = (320071864500915160515586886284359391414186561788667740716705304507921526765936544633623019589075898447265625 : Int) * 3404803588458995003185361875873830809764952635623571546285404339162868625415621982948597656289397398063133765788635083145049 := rfl
  have hBridge19 : (q11EdgeS002G001082F00LogP4 * (q11EdgeS002G001082F00LogY ^ 2)) = q11EdgeS002G001082F00LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G001082F00LogY ^ 2) 4 q11EdgeS002G001082F00LogP4 q11EdgeS002G001082F00LogP5 q11EdgeS002G001082F00LogP4_exact hBridge19
theorem q11EdgeS002G001082F00LogP6_exact : (q11EdgeS002G001082F00LogY ^ 2) ^ (6 : Nat) = q11EdgeS002G001082F00LogP6 := by
  have hBridge1 : q11EdgeS002G001082F00LogP6 = N3.frac (1014605003453510541259264442264395066619298687808018237529955299245110685169211157162901892396570171906133933901820245703369140625) (17318508089340562775938028979377564980202655473245649455369826141831235171730990272875072016021370128908539576056321248219367087488506465412598180241) := rfl
  have hBridge2 : q11EdgeS002G001082F00LogP5 = N3.frac (320071864500915160515586886284359391414186561788667740716705304507921526765936544633623019589075898447265625) (3404803588458995003185361875873830809764952635623571546285404339162868625415621982948597656289397398063133765788635083145049) := rfl
  have hBridge3 : q11EdgeS002G001082F00LogY = N3.frac (56302120245) (2255325375797) := rfl
  have hInt4 : (2255325375797 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2255325375797 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (5086492550713879273385209 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (56302120245 : Int) * (56302120245 : Int) * (5086492550713879273385209 : Int) = (3169928744082438860025 : Int) * 2255325375797 * 2255325375797 := rfl
  have hBridge8 : (q11EdgeS002G001082F00LogY * q11EdgeS002G001082F00LogY) = N3.frac (3169928744082438860025) (5086492550713879273385209) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G001082F00LogY ^ 2) = (q11EdgeS002G001082F00LogY * q11EdgeS002G001082F00LogY) := pow_two q11EdgeS002G001082F00LogY
  have hBridge10 : (q11EdgeS002G001082F00LogY ^ 2) = N3.frac (3169928744082438860025) (5086492550713879273385209) := hBridge9.trans hBridge8
  have hInt11 : (3404803588458995003185361875873830809764952635623571546285404339162868625415621982948597656289397398063133765788635083145049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (5086492550713879273385209 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (17318508089340562775938028979377564980202655473245649455369826141831235171730990272875072016021370128908539576056321248219367087488506465412598180241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (320071864500915160515586886284359391414186561788667740716705304507921526765936544633623019589075898447265625 : Int) * (3169928744082438860025 : Int) * (17318508089340562775938028979377564980202655473245649455369826141831235171730990272875072016021370128908539576056321248219367087488506465412598180241 : Int) = (1014605003453510541259264442264395066619298687808018237529955299245110685169211157162901892396570171906133933901820245703369140625 : Int) * 3404803588458995003185361875873830809764952635623571546285404339162868625415621982948597656289397398063133765788635083145049 * 5086492550713879273385209 := rfl
  have hBridge15 : (q11EdgeS002G001082F00LogP5 * (q11EdgeS002G001082F00LogY ^ 2)) = N3.frac (1014605003453510541259264442264395066619298687808018237529955299245110685169211157162901892396570171906133933901820245703369140625) (17318508089340562775938028979377564980202655473245649455369826141831235171730990272875072016021370128908539576056321248219367087488506465412598180241) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (17318508089340562775938028979377564980202655473245649455369826141831235171730990272875072016021370128908539576056321248219367087488506465412598180241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (17318508089340562775938028979377564980202655473245649455369826141831235171730990272875072016021370128908539576056321248219367087488506465412598180241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1014605003453510541259264442264395066619298687808018237529955299245110685169211157162901892396570171906133933901820245703369140625 : Int) * 17318508089340562775938028979377564980202655473245649455369826141831235171730990272875072016021370128908539576056321248219367087488506465412598180241 = (1014605003453510541259264442264395066619298687808018237529955299245110685169211157162901892396570171906133933901820245703369140625 : Int) * 17318508089340562775938028979377564980202655473245649455369826141831235171730990272875072016021370128908539576056321248219367087488506465412598180241 := rfl
  have hBridge19 : (q11EdgeS002G001082F00LogP5 * (q11EdgeS002G001082F00LogY ^ 2)) = q11EdgeS002G001082F00LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G001082F00LogY ^ 2) 5 q11EdgeS002G001082F00LogP5 q11EdgeS002G001082F00LogP6 q11EdgeS002G001082F00LogP5_exact hBridge19
def q11EdgeS002G001082F00LogPositive : QI := ⟨((2341278152253 : Rat) / 1099511627776), ((2341278152255 : Rat) / 1099511627776)⟩
theorem q11EdgeS002G001082F00LogPositive_exact : logPos q11EdgeS002G001082F00LogArgument q11EdgeS002G001082F00LogK = q11EdgeS002G001082F00LogPositive := by
  refine q11LogPos082_exact q11EdgeS002G001082F00LogArgument q11EdgeS002G001082F00LogK q11EdgeS002G001082F00LogDown q11EdgeS002G001082F00LogUp q11EdgeS002G001082F00LogY q11EdgeS002G001082F00LogH0 q11EdgeS002G001082F00LogP6 q11EdgeS002G001082F00LogPositive
    q11EdgeS002G001082F00LogDown_exact q11EdgeS002G001082F00LogUp_exact q11EdgeS002G001082F00LogY_exact q11EdgeS002G001082F00LogH0_exact q11EdgeS002G001082F00LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G001082F00LogDown = N3.frac (1155813748021) (1099511627776) := rfl
  have hBridge5 : q11EdgeS002G001082F00LogUp = N3.frac (577906874011) (549755813888) := rfl
  have hBridge6 : q11EdgeS002G001082F00LogY = N3.frac (56302120245) (2255325375797) := rfl
  have hBridge7 : q11EdgeS002G001082F00LogH0 = N3.frac (37460622652007324659073280228711450776668171611136601622246984606807178081271893249150709434551951176522065759248526325044964) (37452839473048945035038980634612138907414478991859287009139447730791554879571841812434574219183371378694471423674985914595539) := rfl
  have hBridge8 : q11EdgeS002G001082F00LogP6 = N3.frac (1014605003453510541259264442264395066619298687808018237529955299245110685169211157162901892396570171906133933901820245703369140625) (17318508089340562775938028979377564980202655473245649455369826141831235171730990272875072016021370128908539576056321248219367087488506465412598180241) := rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt11 : (0 : Int) * 1099511627776 < (1155813748021 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1155813748020 rfl
  have hBridge12 : (0 : Rat) < q11EdgeS002G001082F00LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt14 : 0 < (2255325375797 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2255325375796 rfl
  have hInt15 : (0 : Int) * 2255325375797 ≤ (56302120245 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 56302120245 rfl
  have hBridge16 : (0 : Rat) ≤ q11EdgeS002G001082F00LogY := by simpa only [hBridge1, hBridge6] using N3.le hInt13 hInt14 hInt15
  have hInt17 : (2255325375797 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (37452839473048945035038980634612138907414478991859287009139447730791554879571841812434574219183371378694471423674985914595539 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (84468339259218827414523686332300427726702524821954008177631905127024502397044313214088443688355424901107522762846065210623865742434769583 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (56302120245 : Int) * (37460622652007324659073280228711450776668171611136601622246984606807178081271893249150709434551951176522065759248526325044964 : Int) * (84468339259218827414523686332300427726702524821954008177631905127024502397044313214088443688355424901107522762846065210623865742434769583 : Int) = (2109112481005887183575897453703493203036370038514508325656411794421121785860898516252486986711199912839914567273007749991729518159696180 : Int) * 2255325375797 * 37452839473048945035038980634612138907414478991859287009139447730791554879571841812434574219183371378694471423674985914595539 := rfl
  have hBridge21 : (q11EdgeS002G001082F00LogY * q11EdgeS002G001082F00LogH0) = N3.frac (2109112481005887183575897453703493203036370038514508325656411794421121785860898516252486986711199912839914567273007749991729518159696180) (84468339259218827414523686332300427726702524821954008177631905127024502397044313214088443688355424901107522762846065210623865742434769583) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (84468339259218827414523686332300427726702524821954008177631905127024502397044313214088443688355424901107522762846065210623865742434769583 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (84468339259218827414523686332300427726702524821954008177631905127024502397044313214088443688355424901107522762846065210623865742434769583 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (2 : Int) * (2109112481005887183575897453703493203036370038514508325656411794421121785860898516252486986711199912839914567273007749991729518159696180 : Int) * (84468339259218827414523686332300427726702524821954008177631905127024502397044313214088443688355424901107522762846065210623865742434769583 : Int) = (4218224962011774367151794907406986406072740077029016651312823588842243571721797032504973973422399825679829134546015499983459036319392360 : Int) * 1 * 84468339259218827414523686332300427726702524821954008177631905127024502397044313214088443688355424901107522762846065210623865742434769583 := rfl
  have hBridge26 : ((2 : Rat) * (q11EdgeS002G001082F00LogY * q11EdgeS002G001082F00LogH0)) = N3.frac (4218224962011774367151794907406986406072740077029016651312823588842243571721797032504973973422399825679829134546015499983459036319392360) (84468339259218827414523686332300427726702524821954008177631905127024502397044313214088443688355424901107522762846065210623865742434769583) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge21).trans (N3.mul hInt22 hInt23 hInt24 hInt25)
  have hInt27 : (2255325375797 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (17318508089340562775938028979377564980202655473245649455369826141831235171730990272875072016021370128908539576056321248219367087488506465412598180241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (39058870764835389192557904717098183102126340820415063237227281522940085085436879468162923370166834990763482352811669782377700193683509221024932173510191665027077 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (56302120245 : Int) * (1014605003453510541259264442264395066619298687808018237529955299245110685169211157162901892396570171906133933901820245703369140625 : Int) * (39058870764835389192557904717098183102126340820415063237227281522940085085436879468162923370166834990763482352811669782377700193683509221024932173510191665027077 : Int) = (57124412905618190761354140348622831122984540358537758284564515047573179524731264742381295398849745044239473599615165497966533957091064453125 : Int) * 2255325375797 * 17318508089340562775938028979377564980202655473245649455369826141831235171730990272875072016021370128908539576056321248219367087488506465412598180241 := rfl
  have hBridge31 : (q11EdgeS002G001082F00LogY * q11EdgeS002G001082F00LogP6) = N3.frac (57124412905618190761354140348622831122984540358537758284564515047573179524731264742381295398849745044239473599615165497966533957091064453125) (39058870764835389192557904717098183102126340820415063237227281522940085085436879468162923370166834990763482352811669782377700193683509221024932173510191665027077) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge8).trans (N3.mul hInt27 hInt28 hInt29 hInt30)
  have hInt32 : (2255325375797 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (2255325375797 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (5086492550713879273385209 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (56302120245 : Int) * (56302120245 : Int) * (5086492550713879273385209 : Int) = (3169928744082438860025 : Int) * 2255325375797 * 2255325375797 := rfl
  have hBridge36 : (q11EdgeS002G001082F00LogY * q11EdgeS002G001082F00LogY) = N3.frac (3169928744082438860025) (5086492550713879273385209) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt32 hInt33 hInt34 hInt35)
  have hBridge37 : (q11EdgeS002G001082F00LogY ^ 2) = (q11EdgeS002G001082F00LogY * q11EdgeS002G001082F00LogY) := pow_two q11EdgeS002G001082F00LogY
  have hBridge38 : (q11EdgeS002G001082F00LogY ^ 2) = N3.frac (3169928744082438860025) (5086492550713879273385209) := hBridge37.trans hBridge36
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (5086492550713879273385209 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (5086492550713879273385209 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((1 : Int) * 5086492550713879273385209 - (3169928744082438860025 : Int) * 1) * (5086492550713879273385209 : Int) = (5083322621969796834525184 : Int) * 1 * 5086492550713879273385209 := rfl
  have hBridge43 : ((1 : Rat) - (q11EdgeS002G001082F00LogY ^ 2)) = N3.frac (5083322621969796834525184) (5086492550713879273385209) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge38).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (39058870764835389192557904717098183102126340820415063237227281522940085085436879468162923370166834990763482352811669782377700193683509221024932173510191665027077 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (5086492550713879273385209 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (39034529072418779656048449372600213137369616781290690987121199923990923317863840511626838534119860287622614305408355978750884214208067264692474576562523840970752 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (5083322621969796834525184 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt48 : (57124412905618190761354140348622831122984540358537758284564515047573179524731264742381295398849745044239473599615165497966533957091064453125 : Int) * 5086492550713879273385209 * (39034529072418779656048449372600213137369616781290690987121199923990923317863840511626838534119860287622614305408355978750884214208067264692474576562523840970752 : Int) = (57124412905618190761354140348622831122984540358537758284564515047573179524731264742381295398849745044239473599615165497966533957091064453125 : Int) * 39058870764835389192557904717098183102126340820415063237227281522940085085436879468162923370166834990763482352811669782377700193683509221024932173510191665027077 * (5083322621969796834525184 : Int) := rfl
  have hBridge49 : ((q11EdgeS002G001082F00LogY * q11EdgeS002G001082F00LogP6) / ((1 : Rat) - (q11EdgeS002G001082F00LogY ^ 2))) = N3.frac (57124412905618190761354140348622831122984540358537758284564515047573179524731264742381295398849745044239473599615165497966533957091064453125) (39034529072418779656048449372600213137369616781290690987121199923990923317863840511626838534119860287622614305408355978750884214208067264692474576562523840970752) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge31 hBridge43).trans (N3.div hInt44 hInt47 hInt45 hInt46 hInt48)
  have hInt50 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (39034529072418779656048449372600213137369616781290690987121199923990923317863840511626838534119860287622614305408355978750884214208067264692474576562523840970752 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt52 : (19517264536209389828024224686300106568684808390645345493560599961995461658931920255813419267059930143811307152704177989375442107104033632346237288281261920485376 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt53 : (2 : Int) * (57124412905618190761354140348622831122984540358537758284564515047573179524731264742381295398849745044239473599615165497966533957091064453125 : Int) * (19517264536209389828024224686300106568684808390645345493560599961995461658931920255813419267059930143811307152704177989375442107104033632346237288281261920485376 : Int) = (57124412905618190761354140348622831122984540358537758284564515047573179524731264742381295398849745044239473599615165497966533957091064453125 : Int) * 1 * 39034529072418779656048449372600213137369616781290690987121199923990923317863840511626838534119860287622614305408355978750884214208067264692474576562523840970752 := rfl
  have hBridge54 : ((2 : Rat) * ((q11EdgeS002G001082F00LogY * q11EdgeS002G001082F00LogP6) / ((1 : Rat) - (q11EdgeS002G001082F00LogY ^ 2)))) = N3.frac (57124412905618190761354140348622831122984540358537758284564515047573179524731264742381295398849745044239473599615165497966533957091064453125) (19517264536209389828024224686300106568684808390645345493560599961995461658931920255813419267059930143811307152704177989375442107104033632346237288281261920485376) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge49).trans (N3.mul hInt50 hInt51 hInt52 hInt53)
  have hInt55 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge56 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt55
  have hBridge57 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge56, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge58 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge56, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hBridge60 : (q11EdgeS002G001082F00LogK : Rat) = (3 : Rat) := by simp only [q11EdgeS002G001082F00LogK, Int.cast_ofNat]
  have hBridge61 : (q11EdgeS002G001082F00LogK : Rat) = N3.frac (3) (1) := hBridge60.trans hBridge59
  have hInt62 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt63 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt64 : (0 : Int) * 1 ≤ (3 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3 rfl
  have hBridge65 : (0 : Rat) ≤ (q11EdgeS002G001082F00LogK : Rat) := by simpa only [hBridge1, hBridge61] using N3.le hInt62 hInt63 hInt64
  have hInt66 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt67 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt68 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : ((577906874011 : Int) * 1099511627776 - (1155813748021 : Int) * 549755813888) * (1099511627776 : Int) = (1 : Int) * 549755813888 * 1099511627776 := rfl
  have hBridge70 : (q11EdgeS002G001082F00LogUp - q11EdgeS002G001082F00LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt66 hInt67 hInt68 hInt69)
  have hInt71 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt72 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt73 : (1155813748021 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (1155813748021 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (1 : Int) * 1099511627776 * (1155813748021 : Int) = (1 : Int) * 1099511627776 * (1155813748021 : Int) := rfl
  have hBridge76 : ((q11EdgeS002G001082F00LogUp - q11EdgeS002G001082F00LogDown) / q11EdgeS002G001082F00LogDown) = N3.frac (1) (1155813748021) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge70 hBridge4).trans (N3.div hInt71 hInt74 hInt72 hInt73 hInt75)
  have hInt77 : (84468339259218827414523686332300427726702524821954008177631905127024502397044313214088443688355424901107522762846065210623865742434769583 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt78 : (19517264536209389828024224686300106568684808390645345493560599961995461658931920255813419267059930143811307152704177989375442107104033632346237288281261920485376 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt79 : (214689909898303288108266471549301172255532892297098800429166599581950078248251122813947611937659231581924378679745957883129863178144369955808610171093881125339136 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt80 : ((4218224962011774367151794907406986406072740077029016651312823588842243571721797032504973973422399825679829134546015499983459036319392360 : Int) * 19517264536209389828024224686300106568684808390645345493560599961995461658931920255813419267059930143811307152704177989375442107104033632346237288281261920485376 - (57124412905618190761354140348622831122984540358537758284564515047573179524731264742381295398849745044239473599615165497966533957091064453125 : Int) * 84468339259218827414523686332300427726702524821954008177631905127024502397044313214088443688355424901107522762846065210623865742434769583) * (214689909898303288108266471549301172255532892297098800429166599581950078248251122813947611937659231581924378679745957883129863178144369955808610171093881125339136 : Int) = (10721299186976069761554037310043145131269063570043596490696524003923607303663813464025886041727654549524439695581119293951397634676997176870931243503074289612745 : Int) * 84468339259218827414523686332300427726702524821954008177631905127024502397044313214088443688355424901107522762846065210623865742434769583 * 19517264536209389828024224686300106568684808390645345493560599961995461658931920255813419267059930143811307152704177989375442107104033632346237288281261920485376 := rfl
  have hBridge81 : (((2 : Rat) * (q11EdgeS002G001082F00LogY * q11EdgeS002G001082F00LogH0)) - ((2 : Rat) * ((q11EdgeS002G001082F00LogY * q11EdgeS002G001082F00LogP6) / ((1 : Rat) - (q11EdgeS002G001082F00LogY ^ 2))))) = N3.frac (10721299186976069761554037310043145131269063570043596490696524003923607303663813464025886041727654549524439695581119293951397634676997176870931243503074289612745) (214689909898303288108266471549301172255532892297098800429166599581950078248251122813947611937659231581924378679745957883129863178144369955808610171093881125339136) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge26 hBridge54).trans (N3.sub hInt77 hInt78 hInt79 hInt80)
  have hInt82 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt83 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt84 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt85 : (3 : Int) * (693147180559945309417 : Int) * (1000000000000000000000 : Int) = (2079441541679835928251 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge86 : ((q11EdgeS002G001082F00LogK : Rat) * L2.lo) = N3.frac (2079441541679835928251) (1000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge61 hBridge57).trans (N3.mul hInt82 hInt83 hInt84 hInt85)
  have hInt87 : (214689909898303288108266471549301172255532892297098800429166599581950078248251122813947611937659231581924378679745957883129863178144369955808610171093881125339136 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (102372126530791896871693835997248254897848554752873802389701175490355528949857293517087751358823409834825696315644244138302737797805962541488938413187923968000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt90 : ((10721299186976069761554037310043145131269063570043596490696524003923607303663813464025886041727654549524439695581119293951397634676997176870931243503074289612745 : Int) * 1000000000000000000000 + (2079441541679835928251 : Int) * 214689909898303288108266471549301172255532892297098800429166599581950078248251122813947611937659231581924378679745957883129863178144369955808610171093881125339136) * (102372126530791896871693835997248254897848554752873802389701175490355528949857293517087751358823409834825696315644244138302737797805962541488938413187923968000000000000000000000 : Int) = (217989166454796279264741522134858826976585612990957454247396063732321217633437141816083550738438053576679434723604457176017563512468063767025037862466578701745310170345190048093 : Int) * 214689909898303288108266471549301172255532892297098800429166599581950078248251122813947611937659231581924378679745957883129863178144369955808610171093881125339136 * 1000000000000000000000 := rfl
  have hBridge91 : ((((2 : Rat) * (q11EdgeS002G001082F00LogY * q11EdgeS002G001082F00LogH0)) - ((2 : Rat) * ((q11EdgeS002G001082F00LogY * q11EdgeS002G001082F00LogP6) / ((1 : Rat) - (q11EdgeS002G001082F00LogY ^ 2))))) + ((q11EdgeS002G001082F00LogK : Rat) * L2.lo)) = N3.frac (217989166454796279264741522134858826976585612990957454247396063732321217633437141816083550738438053576679434723604457176017563512468063767025037862466578701745310170345190048093) (102372126530791896871693835997248254897848554752873802389701175490355528949857293517087751358823409834825696315644244138302737797805962541488938413187923968000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge81 hBridge86).trans (N3.add hInt87 hInt88 hInt89 hInt90)
  have hInt92 : (84468339259218827414523686332300427726702524821954008177631905127024502397044313214088443688355424901107522762846065210623865742434769583 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (19517264536209389828024224686300106568684808390645345493560599961995461658931920255813419267059930143811307152704177989375442107104033632346237288281261920485376 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (214689909898303288108266471549301172255532892297098800429166599581950078248251122813947611937659231581924378679745957883129863178144369955808610171093881125339136 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt95 : ((4218224962011774367151794907406986406072740077029016651312823588842243571721797032504973973422399825679829134546015499983459036319392360 : Int) * 19517264536209389828024224686300106568684808390645345493560599961995461658931920255813419267059930143811307152704177989375442107104033632346237288281261920485376 + (57124412905618190761354140348622831122984540358537758284564515047573179524731264742381295398849745044239473599615165497966533957091064453125 : Int) * 84468339259218827414523686332300427726702524821954008177631905127024502397044313214088443688355424901107522762846065210623865742434769583) * (214689909898303288108266471549301172255532892297098800429166599581950078248251122813947611937659231581924378679745957883129863178144369955808610171093881125339136 : Int) = (10721299186976069762810774393966745328018854657713298775402183891811437985924232795072495991271742373856828194355813684924666053868530817826194990559077707581495 : Int) * 84468339259218827414523686332300427726702524821954008177631905127024502397044313214088443688355424901107522762846065210623865742434769583 * 19517264536209389828024224686300106568684808390645345493560599961995461658931920255813419267059930143811307152704177989375442107104033632346237288281261920485376 := rfl
  have hBridge96 : (((2 : Rat) * (q11EdgeS002G001082F00LogY * q11EdgeS002G001082F00LogH0)) + ((2 : Rat) * ((q11EdgeS002G001082F00LogY * q11EdgeS002G001082F00LogP6) / ((1 : Rat) - (q11EdgeS002G001082F00LogY ^ 2))))) = N3.frac (10721299186976069762810774393966745328018854657713298775402183891811437985924232795072495991271742373856828194355813684924666053868530817826194990559077707581495) (214689909898303288108266471549301172255532892297098800429166599581950078248251122813947611937659231581924378679745957883129863178144369955808610171093881125339136) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge26 hBridge54).trans (N3.add hInt92 hInt93 hInt94 hInt95)
  have hInt97 : (214689909898303288108266471549301172255532892297098800429166599581950078248251122813947611937659231581924378679745957883129863178144369955808610171093881125339136 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (1155813748021 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (214689909898303288108266471549301172255532892297098800429166599581950078248251122813947611937659231581924378679745957883129863178144369955808610171093881125339136 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt100 : ((10721299186976069762810774393966745328018854657713298775402183891811437985924232795072495991271742373856828194355813684924666053868530817826194990559077707581495 : Int) * 1155813748021 + (1 : Int) * 214689909898303288108266471549301172255532892297098800429166599581950078248251122813947611937659231581924378679745957883129863178144369955808610171093881125339136) * (214689909898303288108266471549301172255532892297098800429166599581950078248251122813947611937659231581924378679745957883129863178144369955808610171093881125339136 : Int) = (10721299187161817605199652591856203231744726030786194248058015284036229328642566216428517204618195116048456567334727397281017753817030199648071263082485353056311 : Int) * 214689909898303288108266471549301172255532892297098800429166599581950078248251122813947611937659231581924378679745957883129863178144369955808610171093881125339136 * 1155813748021 := rfl
  have hBridge101 : ((((2 : Rat) * (q11EdgeS002G001082F00LogY * q11EdgeS002G001082F00LogH0)) + ((2 : Rat) * ((q11EdgeS002G001082F00LogY * q11EdgeS002G001082F00LogP6) / ((1 : Rat) - (q11EdgeS002G001082F00LogY ^ 2))))) + ((q11EdgeS002G001082F00LogUp - q11EdgeS002G001082F00LogDown) / q11EdgeS002G001082F00LogDown)) = N3.frac (10721299187161817605199652591856203231744726030786194248058015284036229328642566216428517204618195116048456567334727397281017753817030199648071263082485353056311) (214689909898303288108266471549301172255532892297098800429166599581950078248251122813947611937659231581924378679745957883129863178144369955808610171093881125339136) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge96 hBridge76).trans (N3.add hInt97 hInt98 hInt99 hInt100)
  have hInt102 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt105 : (3 : Int) * (693147180559945309418 : Int) * (500000000000000000000 : Int) = (1039720770839917964127 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge106 : ((q11EdgeS002G001082F00LogK : Rat) * L2.hi) = N3.frac (1039720770839917964127) (500000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge61 hBridge58).trans (N3.mul hInt102 hInt103 hInt104 hInt105)
  have hInt107 : (214689909898303288108266471549301172255532892297098800429166599581950078248251122813947611937659231581924378679745957883129863178144369955808610171093881125339136 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (102372126530791896871693835997248254897848554752873802389701175490355528949857293517087751358823409834825696315644244138302737797805962541488938413187923968000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt110 : ((10721299187161817605199652591856203231744726030786194248058015284036229328642566216428517204618195116048456567334727397281017753817030199648071263082485353056311 : Int) * 500000000000000000000 + (1039720770839917964127 : Int) * 214689909898303288108266471549301172255532892297098800429166599581950078248251122813947611937659231581924378679745957883129863178144369955808610171093881125339136) * (102372126530791896871693835997248254897848554752873802389701175490355528949857293517087751358823409834825696315644244138302737797805962541488938413187923968000000000000000000000 : Int) = (217989166454884850738954972095332825983238665261556104833585376646694576563198195164218774793554370341017861174127159296834458642234180336747465997915913882653032562672156163747 : Int) * 214689909898303288108266471549301172255532892297098800429166599581950078248251122813947611937659231581924378679745957883129863178144369955808610171093881125339136 * 500000000000000000000 := rfl
  have hBridge111 : (((((2 : Rat) * (q11EdgeS002G001082F00LogY * q11EdgeS002G001082F00LogH0)) + ((2 : Rat) * ((q11EdgeS002G001082F00LogY * q11EdgeS002G001082F00LogP6) / ((1 : Rat) - (q11EdgeS002G001082F00LogY ^ 2))))) + ((q11EdgeS002G001082F00LogUp - q11EdgeS002G001082F00LogDown) / q11EdgeS002G001082F00LogDown)) + ((q11EdgeS002G001082F00LogK : Rat) * L2.hi)) = N3.frac (217989166454884850738954972095332825983238665261556104833585376646694576563198195164218774793554370341017861174127159296834458642234180336747465997915913882653032562672156163747) (102372126530791896871693835997248254897848554752873802389701175490355528949857293517087751358823409834825696315644244138302737797805962541488938413187923968000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge101 hBridge106).trans (N3.add hInt107 hInt108 hInt109 hInt110)
  have hInt112 : 0 < (102372126530791896871693835997248254897848554752873802389701175490355528949857293517087751358823409834825696315644244138302737797805962541488938413187923968000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt113 : (2341278152253 : Int) * 102372126530791896871693835997248254897848554752873802389701175490355528949857293517087751358823409834825696315644244138302737797805962541488938413187923968000000000000000000000 ≤ (217989166454796279264741522134858826976585612990957454247396063732321217633437141816083550738438053576679434723604457176017563512468063767025037862466578701745310170345190048093 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 23700720219952084427551621223966441475525387665667054817855901278492630256295506593148133634249905678207586151695271980938567133312233641523087701506897666247753590810154631168 rfl
  have hInt114 : (217989166454796279264741522134858826976585612990957454247396063732321217633437141816083550738438053576679434723604457176017563512468063767025037862466578701745310170345190048093 : Int) * 1099511627776 < ((2341278152253 : Int)+1) * 102372126530791896871693835997248254897848554752873802389701175490355528949857293517087751358823409834825696315644244138302737797805962541488938413187923968000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 78671406310839812444142214773281813422323167087206747571845274211862898693561786923939617724573504156618110163948972157364170664493728899965850711681026301752246409189845368831 rfl
  have hBridge115 : (rdn ((((2 : Rat) * (q11EdgeS002G001082F00LogY * q11EdgeS002G001082F00LogH0)) - ((2 : Rat) * ((q11EdgeS002G001082F00LogY * q11EdgeS002G001082F00LogP6) / ((1 : Rat) - (q11EdgeS002G001082F00LogY ^ 2))))) + ((q11EdgeS002G001082F00LogK : Rat) * L2.lo))) = N3.frac (2341278152253) 1099511627776 := root129_rdn_cert (2341278152253 : Int) hInt112 hBridge91 hInt113 hInt114
  have hInt116 : 0 < (102372126530791896871693835997248254897848554752873802389701175490355528949857293517087751358823409834825696315644244138302737797805962541488938413187923968000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt117 : ((2341278152255 : Int)-1) * 102372126530791896871693835997248254897848554752873802389701175490355528949857293517087751358823409834825696315644244138302737797805962541488938413187923968000000000000000000000 < (217989166454884850738954972095332825983238665261556104833585376646694576563198195164218774793554370341017861174127159296834458642234180336747465997915913882653032562672156163747 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 18713959476110562869347293556022742302411964922861279805825109658418118842973228079473368850807150204052024737402806814065409081178626803113283225192258534395159833135569436671 rfl
  have hInt118 : (217989166454884850738954972095332825983238665261556104833585376646694576563198195164218774793554370341017861174127159296834458642234180336747465997915913882653032562672156163747 : Int) * 1099511627776 ≤ (2341278152255 : Int) * 102372126530791896871693835997248254897848554752873802389701175490355528949857293517087751358823409834825696315644244138302737797805962541488938413187923968000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 83658167054681334002346542441225512595436589830012522583876065831937410106884065437614382508016259630773671578241437324237328716627335738375655187995665433604840166864430563328 rfl
  have hBridge119 : (rup (((((2 : Rat) * (q11EdgeS002G001082F00LogY * q11EdgeS002G001082F00LogH0)) + ((2 : Rat) * ((q11EdgeS002G001082F00LogY * q11EdgeS002G001082F00LogP6) / ((1 : Rat) - (q11EdgeS002G001082F00LogY ^ 2))))) + ((q11EdgeS002G001082F00LogUp - q11EdgeS002G001082F00LogDown) / q11EdgeS002G001082F00LogDown)) + ((q11EdgeS002G001082F00LogK : Rat) * L2.hi))) = N3.frac (2341278152255) 1099511627776 := root129_rup_cert (2341278152255 : Int) hInt116 hBridge111 hInt117 hInt118
  have hBridge120 : q11EdgeS002G001082F00LogPositive.lo = N3.frac (2341278152253) (1099511627776) := rfl
  have hBridge121 : q11EdgeS002G001082F00LogPositive.hi = N3.frac (2341278152255) (1099511627776) := rfl
  have hInt122 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt123 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt124 : (2341278152253 : Int) * 1099511627776 = (2341278152253 : Int) * 1099511627776 := rfl
  have hBridge125 : (rdn ((((2 : Rat) * (q11EdgeS002G001082F00LogY * q11EdgeS002G001082F00LogH0)) - ((2 : Rat) * ((q11EdgeS002G001082F00LogY * q11EdgeS002G001082F00LogP6) / ((1 : Rat) - (q11EdgeS002G001082F00LogY ^ 2))))) + ((q11EdgeS002G001082F00LogK : Rat) * L2.lo))) = q11EdgeS002G001082F00LogPositive.lo := by simpa only [hBridge115, hBridge120] using N3.eq hInt122 hInt123 hInt124
  have hInt126 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt127 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt128 : (2341278152255 : Int) * 1099511627776 = (2341278152255 : Int) * 1099511627776 := rfl
  have hBridge129 : (rup (((((2 : Rat) * (q11EdgeS002G001082F00LogY * q11EdgeS002G001082F00LogH0)) + ((2 : Rat) * ((q11EdgeS002G001082F00LogY * q11EdgeS002G001082F00LogP6) / ((1 : Rat) - (q11EdgeS002G001082F00LogY ^ 2))))) + ((q11EdgeS002G001082F00LogUp - q11EdgeS002G001082F00LogDown) / q11EdgeS002G001082F00LogDown)) + ((q11EdgeS002G001082F00LogK : Rat) * L2.hi))) = q11EdgeS002G001082F00LogPositive.hi := by simpa only [hBridge119, hBridge121] using N3.eq hInt126 hInt127 hInt128
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge65, abs_of_nonneg hBridge16]
  exact ⟨hBridge125, hBridge129⟩
def q11EdgeS002G001082F00LogValue : QI := ⟨((2341278152253 : Rat) / 1099511627776), ((2341278152255 : Rat) / 1099511627776)⟩
theorem q11EdgeS002G001082F00LogValue_exact : logI q11EdgeS002G001082F00LogArgument = q11EdgeS002G001082F00LogValue := by
  refine q11LogI082_exact q11EdgeS002G001082F00LogArgument q11EdgeS002G001082F00LogK q11EdgeS002G001082F00LogPositive q11EdgeS002G001082F00LogValue q11EdgeS002G001082F00LogK_exact q11EdgeS002G001082F00LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G001082F00LogArgument = N3.frac (211891833258794615005517715439653985293157561) (25196267012908894844929516528876464025000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (25196267012908894844929516528876464025000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 25196267012908894844929516528876464024999999 rfl
  have hInt7 : (0 : Int) * 25196267012908894844929516528876464025000000 < (211891833258794615005517715439653985293157561 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 211891833258794615005517715439653985293157560 rfl
  have hBridge8 : (0 : Rat) < q11EdgeS002G001082F00LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS002G001082F00LogPositive.lo = N3.frac (2341278152253) (1099511627776) := rfl
  have hBridge10 : q11EdgeS002G001082F00LogPositive.hi = N3.frac (2341278152255) (1099511627776) := rfl
  have hBridge11 : q11EdgeS002G001082F00LogValue.lo = N3.frac (2341278152253) (1099511627776) := rfl
  have hBridge12 : q11EdgeS002G001082F00LogValue.hi = N3.frac (2341278152255) (1099511627776) := rfl
  have hInt13 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (2341278152253 : Int) * 1099511627776 = (2341278152253 : Int) * 1099511627776 := rfl
  have hBridge16 : q11EdgeS002G001082F00LogPositive.lo = q11EdgeS002G001082F00LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (2341278152255 : Int) * 1099511627776 = (2341278152255 : Int) * 1099511627776 := rfl
  have hBridge20 : q11EdgeS002G001082F00LogPositive.hi = q11EdgeS002G001082F00LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS002G001082F00AtanMagnitude : Rat := ((2076978856884383230083 : Rat) / 102381423050000000000)
def q11EdgeS002G001082F00AtanReduced : Rat := ((102381423050000000000 : Rat) / 2076978856884383230083)
def q11EdgeS002G001082F00AtanRatio : Rat := ((102381423050000000000 : Rat) / 2076978856884383230083)
def q11EdgeS002G001082F00AtanDown : Rat := ((13549676341 : Rat) / 274877906944)
def q11EdgeS002G001082F00AtanUp : Rat := ((54198705365 : Rat) / 1099511627776)
def q11EdgeS002G001082F00AtanIndex : Nat := 0
theorem q11EdgeS002G001082F00AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS002G001082F00AtanArgument = q11EdgeS002G001082F00AtanMagnitude := by
  have hBridge1 : q11EdgeS002G001082F00AtanArgument = N3.frac (2076978856884383230083) (102381423050000000000) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (102381423050000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 102381423049999999999 rfl
  have hInt5 : (0 : Int) * 102381423050000000000 ≤ (2076978856884383230083 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2076978856884383230083 rfl
  have hBridge6 : (0 : Rat) ≤ q11EdgeS002G001082F00AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS002G001082F00AtanMagnitude = N3.frac (2076978856884383230083) (102381423050000000000) := rfl
  have hInt8 : (102381423050000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (102381423050000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (2076978856884383230083 : Int) * 102381423050000000000 = (2076978856884383230083 : Int) * 102381423050000000000 := rfl
  have hBridge11 : q11EdgeS002G001082F00AtanArgument = q11EdgeS002G001082F00AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS002G001082F00AtanReduced_exact : q11AtanPArg082 q11EdgeS002G001082F00AtanMagnitude = q11EdgeS002G001082F00AtanReduced := by
  have hBridge1 : q11EdgeS002G001082F00AtanMagnitude = N3.frac (2076978856884383230083) (102381423050000000000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (102381423050000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 102381423049999999999 rfl
  have hInt5 : (1 : Int) * 102381423050000000000 < (2076978856884383230083 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1974597433834383230082 rfl
  have hBridge6 : (1 : Rat) < q11EdgeS002G001082F00AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (102381423050000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (2076978856884383230083 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (2076978856884383230083 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) * 102381423050000000000 * (2076978856884383230083 : Int) = (102381423050000000000 : Int) * 1 * (2076978856884383230083 : Int) := rfl
  have hBridge12 : ((1 : Rat) / q11EdgeS002G001082F00AtanMagnitude) = N3.frac (102381423050000000000) (2076978856884383230083) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS002G001082F00AtanReduced = N3.frac (102381423050000000000) (2076978856884383230083) := rfl
  have hInt14 : (2076978856884383230083 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (2076978856884383230083 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (102381423050000000000 : Int) * 2076978856884383230083 = (102381423050000000000 : Int) * 2076978856884383230083 := rfl
  have hBridge17 : ((1 : Rat) / q11EdgeS002G001082F00AtanMagnitude) = q11EdgeS002G001082F00AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS002G001082F00AtanIndex_exact : atIdx q11EdgeS002G001082F00AtanReduced = q11EdgeS002G001082F00AtanIndex := by
  have hBridge1 : q11EdgeS002G001082F00AtanReduced = N3.frac (102381423050000000000) (2076978856884383230083) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (2076978856884383230083 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2076978856884383230082 rfl
  have hInt11 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt12 : (102381423050000000000 : Int) * 8 < (1 : Int) * 2076978856884383230083 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1257927472484383230082 rfl
  have hBridge13 : q11EdgeS002G001082F00AtanReduced < ((1 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge9] using N3.lt hInt10 hInt11 hInt12
  simp only [atIdx, if_pos hBridge13, q11EdgeS002G001082F00AtanIndex]
theorem q11EdgeS002G001082F00AtanRatio_exact : (q11EdgeS002G001082F00AtanReduced - (q11EdgeS002G001082F00AtanIndex : Rat) / 4) / (1 + q11EdgeS002G001082F00AtanReduced * ((q11EdgeS002G001082F00AtanIndex : Rat) / 4)) = q11EdgeS002G001082F00AtanRatio := by
  have hBridge1 : q11EdgeS002G001082F00AtanReduced = N3.frac (102381423050000000000) (2076978856884383230083) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge3 : (q11EdgeS002G001082F00AtanIndex : Rat) = (0 : Rat) := by simp only [q11EdgeS002G001082F00AtanIndex, Nat.cast_zero]
  have hBridge4 : (q11EdgeS002G001082F00AtanIndex : Rat) = N3.frac (0) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (0 : Int) * 1 * (1 : Int) = (0 : Int) * 1 * (4 : Int) := rfl
  have hBridge11 : ((q11EdgeS002G001082F00AtanIndex : Rat) / (4 : Rat)) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (2076978856884383230083 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (2076978856884383230083 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : ((102381423050000000000 : Int) * 1 - (0 : Int) * 2076978856884383230083) * (2076978856884383230083 : Int) = (102381423050000000000 : Int) * 2076978856884383230083 * 1 := rfl
  have hBridge16 : (q11EdgeS002G001082F00AtanReduced - ((q11EdgeS002G001082F00AtanIndex : Rat) / (4 : Rat))) = N3.frac (102381423050000000000) (2076978856884383230083) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (2076978856884383230083 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (102381423050000000000 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 2076978856884383230083 * 1 := rfl
  have hBridge22 : (q11EdgeS002G001082F00AtanReduced * ((q11EdgeS002G001082F00AtanIndex : Rat) / (4 : Rat))) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : ((1 : Int) * 1 + (0 : Int) * 1) * (1 : Int) = (1 : Int) * 1 * 1 := rfl
  have hBridge27 : ((1 : Rat) + (q11EdgeS002G001082F00AtanReduced * ((q11EdgeS002G001082F00AtanIndex : Rat) / (4 : Rat)))) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (2076978856884383230083 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (2076978856884383230083 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (102381423050000000000 : Int) * 1 * (2076978856884383230083 : Int) = (102381423050000000000 : Int) * 2076978856884383230083 * (1 : Int) := rfl
  have hBridge33 : ((q11EdgeS002G001082F00AtanReduced - ((q11EdgeS002G001082F00AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS002G001082F00AtanReduced * ((q11EdgeS002G001082F00AtanIndex : Rat) / (4 : Rat))))) = N3.frac (102381423050000000000) (2076978856884383230083) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS002G001082F00AtanRatio = N3.frac (102381423050000000000) (2076978856884383230083) := rfl
  have hInt35 : (2076978856884383230083 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (2076978856884383230083 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (102381423050000000000 : Int) * 2076978856884383230083 = (102381423050000000000 : Int) * 2076978856884383230083 := rfl
  have hBridge38 : ((q11EdgeS002G001082F00AtanReduced - ((q11EdgeS002G001082F00AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS002G001082F00AtanReduced * ((q11EdgeS002G001082F00AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS002G001082F00AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS002G001082F00AtanDown_exact : rdn q11EdgeS002G001082F00AtanRatio = q11EdgeS002G001082F00AtanDown := by
  have hBridge1 : q11EdgeS002G001082F00AtanRatio = N3.frac (102381423050000000000) (2076978856884383230083) := rfl
  have hInt2 : 0 < (2076978856884383230083 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : (54198705364 : Int) * 2076978856884383230083 ≤ (102381423050000000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 194576936668861734788 rfl
  have hInt4 : (102381423050000000000 : Int) * 1099511627776 < ((54198705364 : Int)+1) * 2076978856884383230083 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1882401920215521495294 rfl
  have hBridge5 : (rdn q11EdgeS002G001082F00AtanRatio) = N3.frac (54198705364) 1099511627776 := root129_rdn_cert (54198705364 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS002G001082F00AtanDown = N3.frac (13549676341) (274877906944) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (54198705364 : Int) * 274877906944 = (13549676341 : Int) * 1099511627776 := rfl
  have hBridge10 : (rdn q11EdgeS002G001082F00AtanRatio) = q11EdgeS002G001082F00AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS002G001082F00AtanUp_exact : rup q11EdgeS002G001082F00AtanRatio = q11EdgeS002G001082F00AtanUp := by
  have hBridge1 : q11EdgeS002G001082F00AtanRatio = N3.frac (102381423050000000000) (2076978856884383230083) := rfl
  have hInt2 : 0 < (2076978856884383230083 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : ((54198705365 : Int)-1) * 2076978856884383230083 < (102381423050000000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 194576936668861734787 rfl
  have hInt4 : (102381423050000000000 : Int) * 1099511627776 ≤ (54198705365 : Int) * 2076978856884383230083 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1882401920215521495295 rfl
  have hBridge5 : (rup q11EdgeS002G001082F00AtanRatio) = N3.frac (54198705365) 1099511627776 := root129_rup_cert (54198705365 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS002G001082F00AtanUp = N3.frac (54198705365) (1099511627776) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (54198705365 : Int) * 1099511627776 = (54198705365 : Int) * 1099511627776 := rfl
  have hBridge10 : (rup q11EdgeS002G001082F00AtanRatio) = q11EdgeS002G001082F00AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS002G001082F00AtanH0 : Rat := ((8526095745115590230001161610185458354161738894729033585816608904404416123810215764215827912467429740746764987013640573 : Rat) / (3465 * 2 ^ 380))
def q11EdgeS002G001082F00AtanH1 : Rat := ((37589637896207553897873454164336240188228160092490362720893751046950600710549052038508231497307 : Rat) / (3465 * 2 ^ 304))
def q11EdgeS002G001082F00AtanH2 : Rat := ((298414040437658741262272960740604513518971893985801960345357395908465933 : Rat) / (3465 * 2 ^ 228))
def q11EdgeS002G001082F00AtanH3 : Rat := ((564124069684618532385564227985837427616041024015 : Rat) / (693 * 2 ^ 152))
def q11EdgeS002G001082F00AtanH4 : Rat := ((829484157424544861275967 : Rat) / (99 * 2 ^ 76))
def q11EdgeS002G001082F00AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS002G001082F00AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS002G001082F00AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS002G001082F00AtanP1 : Rat := ((183593728945855148281 : Rat) / (1 * 2 ^ 76))
def q11EdgeS002G001082F00AtanP2 : Rat := ((33706657308244130536445124665672497254961 : Rat) / (1 * 2 ^ 152))
def q11EdgeS002G001082F00AtanP3 : Rat := ((6188330905520600405650704717092790863377246926282702117872041 : Rat) / (1 * 2 ^ 228))
def q11EdgeS002G001082F00AtanP4 : Rat := ((1136138746895407455524807643025146857009715290888590367634300121984060080239111521 : Rat) / (1 * 2 ^ 304))
def q11EdgeS002G001082F00AtanP5 : Rat := ((208587949142398963751338778909209755093448958321566098979892390495717591767967150661117873631150445401 : Rat) / (1 * 2 ^ 380))
def q11EdgeS002G001082F00AtanP6 : Rat := ((38295439396221414184158610053992877209009350976418802395085332440709400557613718028603089301884520744641269363382049505681 : Rat) / (1 * 2 ^ 456))
theorem q11EdgeS002G001082F00AtanH6_exact : hsum (-q11EdgeS002G001082F00AtanDown ^ 2) 6 0 = q11EdgeS002G001082F00AtanH6 := by
  have hBridge1 : q11EdgeS002G001082F00AtanDown = N3.frac (13549676341) (274877906944) := rfl
  have hInt2 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (13549676341 : Int) * (13549676341 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (183593728945855148281 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS002G001082F00AtanDown * q11EdgeS002G001082F00AtanDown) = N3.frac (183593728945855148281) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G001082F00AtanDown ^ 2) = (q11EdgeS002G001082F00AtanDown * q11EdgeS002G001082F00AtanDown) := pow_two q11EdgeS002G001082F00AtanDown
  have hBridge8 : (q11EdgeS002G001082F00AtanDown ^ 2) = N3.frac (183593728945855148281) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G001082F00AtanDown ^ 2)) = N3.frac (-183593728945855148281) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (183593728945855148281) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G001082F00AtanH6 = N3.frac (0) (1) := rfl
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge15 : (0 : Rat) = q11EdgeS002G001082F00AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS002G001082F00AtanH5_exact : hsum (-q11EdgeS002G001082F00AtanDown ^ 2) 5 1 = q11EdgeS002G001082F00AtanH5 := by
  have hBridge1 : q11EdgeS002G001082F00AtanDown = N3.frac (13549676341) (274877906944) := rfl
  have hInt2 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (13549676341 : Int) * (13549676341 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (183593728945855148281 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS002G001082F00AtanDown * q11EdgeS002G001082F00AtanDown) = N3.frac (183593728945855148281) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G001082F00AtanDown ^ 2) = (q11EdgeS002G001082F00AtanDown * q11EdgeS002G001082F00AtanDown) := pow_two q11EdgeS002G001082F00AtanDown
  have hBridge8 : (q11EdgeS002G001082F00AtanDown ^ 2) = N3.frac (183593728945855148281) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G001082F00AtanDown ^ 2)) = N3.frac (-183593728945855148281) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (183593728945855148281) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G001082F00AtanH5 = N3.frac (1) (11) := rfl
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G001082F00AtanH6 = N3.frac (0) (1) := rfl
  have hInt20 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (-183593728945855148281 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS002G001082F00AtanDown ^ 2)) * q11EdgeS002G001082F00AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS002G001082F00AtanDown ^ 2)) * q11EdgeS002G001082F00AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS002G001082F00AtanDown ^ 2)) * q11EdgeS002G001082F00AtanH6)) = q11EdgeS002G001082F00AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G001082F00AtanDown ^ 2) 5 0 q11EdgeS002G001082F00AtanH6 q11EdgeS002G001082F00AtanH5 q11EdgeS002G001082F00AtanH6_exact hBridge33
private theorem root158SharedFracBridge_b7a1e8300f11b9f6 : q11EdgeS002G001082F00AtanH4 = N3.frac (829484157424544861275967) (((99 * 2 ^ 76 : Nat) : Int)) := by simp only [q11EdgeS002G001082F00AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G001082F00AtanH4_exact : hsum (-q11EdgeS002G001082F00AtanDown ^ 2) 4 2 = q11EdgeS002G001082F00AtanH4 := by
  have hBridge1 : q11EdgeS002G001082F00AtanDown = N3.frac (13549676341) (274877906944) := rfl
  have hInt2 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (13549676341 : Int) * (13549676341 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (183593728945855148281 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS002G001082F00AtanDown * q11EdgeS002G001082F00AtanDown) = N3.frac (183593728945855148281) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G001082F00AtanDown ^ 2) = (q11EdgeS002G001082F00AtanDown * q11EdgeS002G001082F00AtanDown) := pow_two q11EdgeS002G001082F00AtanDown
  have hBridge8 : (q11EdgeS002G001082F00AtanDown ^ 2) = N3.frac (183593728945855148281) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G001082F00AtanDown ^ 2)) = N3.frac (-183593728945855148281) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (183593728945855148281) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G001082F00AtanH4 = N3.frac (829484157424544861275967) (((99 * 2 ^ 76 : Nat) : Int)) := root158SharedFracBridge_b7a1e8300f11b9f6
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G001082F00AtanH5 = N3.frac (1) (11) := rfl
  have hInt20 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (((11 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-183593728945855148281 : Int) * (1 : Int) * (((11 * 2 ^ 76 : Nat) : Int) : Int) = (-183593728945855148281 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS002G001082F00AtanDown ^ 2)) * q11EdgeS002G001082F00AtanH5) = N3.frac (-183593728945855148281) (((11 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 76 : Nat) : Int) + (-183593728945855148281 : Int) * 9) * (((99 * 2 ^ 76 : Nat) : Int) : Int) = (829484157424544861275967 : Int) * 9 * ((11 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS002G001082F00AtanDown ^ 2)) * q11EdgeS002G001082F00AtanH5)) = N3.frac (829484157424544861275967) (((99 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (829484157424544861275967 : Int) * ((99 * 2 ^ 76 : Nat) : Int) = (829484157424544861275967 : Int) * ((99 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS002G001082F00AtanDown ^ 2)) * q11EdgeS002G001082F00AtanH5)) = q11EdgeS002G001082F00AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G001082F00AtanDown ^ 2) 4 1 q11EdgeS002G001082F00AtanH5 q11EdgeS002G001082F00AtanH4 q11EdgeS002G001082F00AtanH5_exact hBridge33
private theorem root158SharedFracBridge_4852fa2035e4d92c : q11EdgeS002G001082F00AtanH3 = N3.frac (564124069684618532385564227985837427616041024015) (((693 * 2 ^ 152 : Nat) : Int)) := by simp only [q11EdgeS002G001082F00AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G001082F00AtanH3_exact : hsum (-q11EdgeS002G001082F00AtanDown ^ 2) 3 3 = q11EdgeS002G001082F00AtanH3 := by
  have hBridge1 : q11EdgeS002G001082F00AtanDown = N3.frac (13549676341) (274877906944) := rfl
  have hInt2 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (13549676341 : Int) * (13549676341 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (183593728945855148281 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS002G001082F00AtanDown * q11EdgeS002G001082F00AtanDown) = N3.frac (183593728945855148281) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G001082F00AtanDown ^ 2) = (q11EdgeS002G001082F00AtanDown * q11EdgeS002G001082F00AtanDown) := pow_two q11EdgeS002G001082F00AtanDown
  have hBridge8 : (q11EdgeS002G001082F00AtanDown ^ 2) = N3.frac (183593728945855148281) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G001082F00AtanDown ^ 2)) = N3.frac (-183593728945855148281) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (183593728945855148281) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G001082F00AtanH3 = N3.frac (564124069684618532385564227985837427616041024015) (((693 * 2 ^ 152 : Nat) : Int)) := root158SharedFracBridge_4852fa2035e4d92c
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G001082F00AtanH4 = N3.frac (829484157424544861275967) (((99 * 2 ^ 76 : Nat) : Int)) := root158SharedFracBridge_b7a1e8300f11b9f6
  have hInt20 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((99 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt23 : (-183593728945855148281 : Int) * (829484157424544861275967 : Int) * (((99 * 2 ^ 152 : Nat) : Int) : Int) = (-152288089563082930502430845166092341646662727 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * ((99 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS002G001082F00AtanDown ^ 2)) * q11EdgeS002G001082F00AtanH4) = N3.frac (-152288089563082930502430845166092341646662727) (((99 * 2 ^ 152 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((99 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt27 : (((693 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt28 : ((1 : Int) * ((99 * 2 ^ 152 : Nat) : Int) + (-152288089563082930502430845166092341646662727 : Int) * 7) * (((693 * 2 ^ 152 : Nat) : Int) : Int) = (564124069684618532385564227985837427616041024015 : Int) * 7 * ((99 * 2 ^ 152 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS002G001082F00AtanDown ^ 2)) * q11EdgeS002G001082F00AtanH4)) = N3.frac (564124069684618532385564227985837427616041024015) (((693 * 2 ^ 152 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((693 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt31 : (((693 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt32 : (564124069684618532385564227985837427616041024015 : Int) * ((693 * 2 ^ 152 : Nat) : Int) = (564124069684618532385564227985837427616041024015 : Int) * ((693 * 2 ^ 152 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS002G001082F00AtanDown ^ 2)) * q11EdgeS002G001082F00AtanH4)) = q11EdgeS002G001082F00AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G001082F00AtanDown ^ 2) 3 2 q11EdgeS002G001082F00AtanH4 q11EdgeS002G001082F00AtanH3 q11EdgeS002G001082F00AtanH4_exact hBridge33
private theorem root158SharedFracBridge_a2f4f47e34f77501 : q11EdgeS002G001082F00AtanH2 = N3.frac (298414040437658741262272960740604513518971893985801960345357395908465933) (((3465 * 2 ^ 228 : Nat) : Int)) := by simp only [q11EdgeS002G001082F00AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G001082F00AtanH2_exact : hsum (-q11EdgeS002G001082F00AtanDown ^ 2) 2 4 = q11EdgeS002G001082F00AtanH2 := by
  have hBridge1 : q11EdgeS002G001082F00AtanDown = N3.frac (13549676341) (274877906944) := rfl
  have hInt2 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (13549676341 : Int) * (13549676341 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (183593728945855148281 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS002G001082F00AtanDown * q11EdgeS002G001082F00AtanDown) = N3.frac (183593728945855148281) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G001082F00AtanDown ^ 2) = (q11EdgeS002G001082F00AtanDown * q11EdgeS002G001082F00AtanDown) := pow_two q11EdgeS002G001082F00AtanDown
  have hBridge8 : (q11EdgeS002G001082F00AtanDown ^ 2) = N3.frac (183593728945855148281) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G001082F00AtanDown ^ 2)) = N3.frac (-183593728945855148281) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (183593728945855148281) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G001082F00AtanH2 = N3.frac (298414040437658741262272960740604513518971893985801960345357395908465933) (((3465 * 2 ^ 228 : Nat) : Int)) := root158SharedFracBridge_a2f4f47e34f77501
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G001082F00AtanH3 = N3.frac (564124069684618532385564227985837427616041024015) (((693 * 2 ^ 152 : Nat) : Int)) := root158SharedFracBridge_4852fa2035e4d92c
  have hInt20 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((693 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt22 : (((693 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt23 : (-183593728945855148281 : Int) * (564124069684618532385564227985837427616041024015 : Int) * (((693 * 2 ^ 228 : Nat) : Int) : Int) = (-103569641541510556198980508853830278063352674265581465023886906968215 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * ((693 * 2 ^ 152 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS002G001082F00AtanDown ^ 2)) * q11EdgeS002G001082F00AtanH3) = N3.frac (-103569641541510556198980508853830278063352674265581465023886906968215) (((693 * 2 ^ 228 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((693 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt27 : (((3465 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((693 * 2 ^ 228 : Nat) : Int) + (-103569641541510556198980508853830278063352674265581465023886906968215 : Int) * 5) * (((3465 * 2 ^ 228 : Nat) : Int) : Int) = (298414040437658741262272960740604513518971893985801960345357395908465933 : Int) * 5 * ((693 * 2 ^ 228 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS002G001082F00AtanDown ^ 2)) * q11EdgeS002G001082F00AtanH3)) = N3.frac (298414040437658741262272960740604513518971893985801960345357395908465933) (((3465 * 2 ^ 228 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (298414040437658741262272960740604513518971893985801960345357395908465933 : Int) * ((3465 * 2 ^ 228 : Nat) : Int) = (298414040437658741262272960740604513518971893985801960345357395908465933 : Int) * ((3465 * 2 ^ 228 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS002G001082F00AtanDown ^ 2)) * q11EdgeS002G001082F00AtanH3)) = q11EdgeS002G001082F00AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G001082F00AtanDown ^ 2) 2 3 q11EdgeS002G001082F00AtanH3 q11EdgeS002G001082F00AtanH2 q11EdgeS002G001082F00AtanH3_exact hBridge33
private theorem root158SharedFracBridge_db991ae058404c60 : q11EdgeS002G001082F00AtanH1 = N3.frac (37589637896207553897873454164336240188228160092490362720893751046950600710549052038508231497307) (((3465 * 2 ^ 304 : Nat) : Int)) := by simp only [q11EdgeS002G001082F00AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G001082F00AtanH1_exact : hsum (-q11EdgeS002G001082F00AtanDown ^ 2) 1 5 = q11EdgeS002G001082F00AtanH1 := by
  have hBridge1 : q11EdgeS002G001082F00AtanDown = N3.frac (13549676341) (274877906944) := rfl
  have hInt2 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (13549676341 : Int) * (13549676341 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (183593728945855148281 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS002G001082F00AtanDown * q11EdgeS002G001082F00AtanDown) = N3.frac (183593728945855148281) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G001082F00AtanDown ^ 2) = (q11EdgeS002G001082F00AtanDown * q11EdgeS002G001082F00AtanDown) := pow_two q11EdgeS002G001082F00AtanDown
  have hBridge8 : (q11EdgeS002G001082F00AtanDown ^ 2) = N3.frac (183593728945855148281) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G001082F00AtanDown ^ 2)) = N3.frac (-183593728945855148281) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (183593728945855148281) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G001082F00AtanH1 = N3.frac (37589637896207553897873454164336240188228160092490362720893751046950600710549052038508231497307) (((3465 * 2 ^ 304 : Nat) : Int)) := root158SharedFracBridge_db991ae058404c60
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G001082F00AtanH2 = N3.frac (298414040437658741262272960740604513518971893985801960345357395908465933) (((3465 * 2 ^ 228 : Nat) : Int)) := root158SharedFracBridge_a2f4f47e34f77501
  have hInt20 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-183593728945855148281 : Int) * (298414040437658741262272960740604513518971893985801960345357395908465933 : Int) * (((3465 * 2 ^ 304 : Nat) : Int) : Int) = (-54786946453748976367422157469068228002975822456139190862124457118365709077410291760952011173 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * ((3465 * 2 ^ 228 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS002G001082F00AtanDown ^ 2)) * q11EdgeS002G001082F00AtanH2) = N3.frac (-54786946453748976367422157469068228002975822456139190862124457118365709077410291760952011173) (((3465 * 2 ^ 304 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((3465 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 304 : Nat) : Int) + (-54786946453748976367422157469068228002975822456139190862124457118365709077410291760952011173 : Int) * 3) * (((3465 * 2 ^ 304 : Nat) : Int) : Int) = (37589637896207553897873454164336240188228160092490362720893751046950600710549052038508231497307 : Int) * 3 * ((3465 * 2 ^ 304 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS002G001082F00AtanDown ^ 2)) * q11EdgeS002G001082F00AtanH2)) = N3.frac (37589637896207553897873454164336240188228160092490362720893751046950600710549052038508231497307) (((3465 * 2 ^ 304 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (37589637896207553897873454164336240188228160092490362720893751046950600710549052038508231497307 : Int) * ((3465 * 2 ^ 304 : Nat) : Int) = (37589637896207553897873454164336240188228160092490362720893751046950600710549052038508231497307 : Int) * ((3465 * 2 ^ 304 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS002G001082F00AtanDown ^ 2)) * q11EdgeS002G001082F00AtanH2)) = q11EdgeS002G001082F00AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G001082F00AtanDown ^ 2) 1 4 q11EdgeS002G001082F00AtanH2 q11EdgeS002G001082F00AtanH1 q11EdgeS002G001082F00AtanH2_exact hBridge33
private theorem root158SharedFracBridge_1af0604a6c641b92 : q11EdgeS002G001082F00AtanH0 = N3.frac (8526095745115590230001161610185458354161738894729033585816608904404416123810215764215827912467429740746764987013640573) (((3465 * 2 ^ 380 : Nat) : Int)) := by simp only [q11EdgeS002G001082F00AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G001082F00AtanH0_exact : hsum (-q11EdgeS002G001082F00AtanDown ^ 2) 0 6 = q11EdgeS002G001082F00AtanH0 := by
  have hBridge1 : q11EdgeS002G001082F00AtanDown = N3.frac (13549676341) (274877906944) := rfl
  have hInt2 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (13549676341 : Int) * (13549676341 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (183593728945855148281 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS002G001082F00AtanDown * q11EdgeS002G001082F00AtanDown) = N3.frac (183593728945855148281) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G001082F00AtanDown ^ 2) = (q11EdgeS002G001082F00AtanDown * q11EdgeS002G001082F00AtanDown) := pow_two q11EdgeS002G001082F00AtanDown
  have hBridge8 : (q11EdgeS002G001082F00AtanDown ^ 2) = N3.frac (183593728945855148281) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G001082F00AtanDown ^ 2)) = N3.frac (-183593728945855148281) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (183593728945855148281) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G001082F00AtanH0 = N3.frac (8526095745115590230001161610185458354161738894729033585816608904404416123810215764215827912467429740746764987013640573) (((3465 * 2 ^ 380 : Nat) : Int)) := root158SharedFracBridge_1af0604a6c641b92
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G001082F00AtanH1 = N3.frac (37589637896207553897873454164336240188228160092490362720893751046950600710549052038508231497307) (((3465 * 2 ^ 304 : Nat) : Int)) := root158SharedFracBridge_db991ae058404c60
  have hInt20 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-183593728945855148281 : Int) * (37589637896207553897873454164336240188228160092490362720893751046950600710549052038508231497307 : Int) * (((3465 * 2 ^ 380 : Nat) : Int) : Int) = (-6901221791089174408018011501893010500842141031139708210943385952547997329648908818574123356084802715420387137179267 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * ((3465 * 2 ^ 304 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS002G001082F00AtanDown ^ 2)) * q11EdgeS002G001082F00AtanH1) = N3.frac (-6901221791089174408018011501893010500842141031139708210943385952547997329648908818574123356084802715420387137179267) (((3465 * 2 ^ 380 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((3465 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 380 : Nat) : Int) + (-6901221791089174408018011501893010500842141031139708210943385952547997329648908818574123356084802715420387137179267 : Int) * 1) * (((3465 * 2 ^ 380 : Nat) : Int) : Int) = (8526095745115590230001161610185458354161738894729033585816608904404416123810215764215827912467429740746764987013640573 : Int) * 1 * ((3465 * 2 ^ 380 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS002G001082F00AtanDown ^ 2)) * q11EdgeS002G001082F00AtanH1)) = N3.frac (8526095745115590230001161610185458354161738894729033585816608904404416123810215764215827912467429740746764987013640573) (((3465 * 2 ^ 380 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (8526095745115590230001161610185458354161738894729033585816608904404416123810215764215827912467429740746764987013640573 : Int) * ((3465 * 2 ^ 380 : Nat) : Int) = (8526095745115590230001161610185458354161738894729033585816608904404416123810215764215827912467429740746764987013640573 : Int) * ((3465 * 2 ^ 380 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS002G001082F00AtanDown ^ 2)) * q11EdgeS002G001082F00AtanH1)) = q11EdgeS002G001082F00AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G001082F00AtanDown ^ 2) 0 5 q11EdgeS002G001082F00AtanH1 q11EdgeS002G001082F00AtanH0 q11EdgeS002G001082F00AtanH1_exact hBridge33
theorem q11EdgeS002G001082F00AtanP0_exact : (q11EdgeS002G001082F00AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS002G001082F00AtanP0 := by
  have hBridge1 : q11EdgeS002G001082F00AtanP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS002G001082F00AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_5ac4fb7263c9bddc : q11EdgeS002G001082F00AtanP1 = N3.frac (183593728945855148281) (((1 * 2 ^ 76 : Nat) : Int)) := by simp only [q11EdgeS002G001082F00AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G001082F00AtanP1_exact : (q11EdgeS002G001082F00AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS002G001082F00AtanP1 := by
  have hBridge1 : q11EdgeS002G001082F00AtanP1 = N3.frac (183593728945855148281) (((1 * 2 ^ 76 : Nat) : Int)) := root158SharedFracBridge_5ac4fb7263c9bddc
  have hBridge2 : q11EdgeS002G001082F00AtanP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS002G001082F00AtanDown = N3.frac (13549676341) (274877906944) := rfl
  have hInt4 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (13549676341 : Int) * (13549676341 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (183593728945855148281 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge8 : (q11EdgeS002G001082F00AtanDown * q11EdgeS002G001082F00AtanDown) = N3.frac (183593728945855148281) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G001082F00AtanDown ^ 2) = (q11EdgeS002G001082F00AtanDown * q11EdgeS002G001082F00AtanDown) := pow_two q11EdgeS002G001082F00AtanDown
  have hBridge10 : (q11EdgeS002G001082F00AtanDown ^ 2) = N3.frac (183593728945855148281) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (183593728945855148281 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (183593728945855148281 : Int) * 1 * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G001082F00AtanP0 * (q11EdgeS002G001082F00AtanDown ^ 2)) = N3.frac (183593728945855148281) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (183593728945855148281 : Int) * ((1 * 2 ^ 76 : Nat) : Int) = (183593728945855148281 : Int) * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G001082F00AtanP0 * (q11EdgeS002G001082F00AtanDown ^ 2)) = q11EdgeS002G001082F00AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G001082F00AtanDown ^ 2) 0 q11EdgeS002G001082F00AtanP0 q11EdgeS002G001082F00AtanP1 q11EdgeS002G001082F00AtanP0_exact hBridge19
private theorem root158SharedFracBridge_2ffe5c861ed25408 : q11EdgeS002G001082F00AtanP2 = N3.frac (33706657308244130536445124665672497254961) (((1 * 2 ^ 152 : Nat) : Int)) := by simp only [q11EdgeS002G001082F00AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G001082F00AtanP2_exact : (q11EdgeS002G001082F00AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS002G001082F00AtanP2 := by
  have hBridge1 : q11EdgeS002G001082F00AtanP2 = N3.frac (33706657308244130536445124665672497254961) (((1 * 2 ^ 152 : Nat) : Int)) := root158SharedFracBridge_2ffe5c861ed25408
  have hBridge2 : q11EdgeS002G001082F00AtanP1 = N3.frac (183593728945855148281) (((1 * 2 ^ 76 : Nat) : Int)) := root158SharedFracBridge_5ac4fb7263c9bddc
  have hBridge3 : q11EdgeS002G001082F00AtanDown = N3.frac (13549676341) (274877906944) := rfl
  have hInt4 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (13549676341 : Int) * (13549676341 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (183593728945855148281 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge8 : (q11EdgeS002G001082F00AtanDown * q11EdgeS002G001082F00AtanDown) = N3.frac (183593728945855148281) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G001082F00AtanDown ^ 2) = (q11EdgeS002G001082F00AtanDown * q11EdgeS002G001082F00AtanDown) := pow_two q11EdgeS002G001082F00AtanDown
  have hBridge10 : (q11EdgeS002G001082F00AtanDown ^ 2) = N3.frac (183593728945855148281) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (183593728945855148281 : Int) * (183593728945855148281 : Int) * (((1 * 2 ^ 152 : Nat) : Int) : Int) = (33706657308244130536445124665672497254961 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G001082F00AtanP1 * (q11EdgeS002G001082F00AtanDown ^ 2)) = N3.frac (33706657308244130536445124665672497254961) (((1 * 2 ^ 152 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (33706657308244130536445124665672497254961 : Int) * ((1 * 2 ^ 152 : Nat) : Int) = (33706657308244130536445124665672497254961 : Int) * ((1 * 2 ^ 152 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G001082F00AtanP1 * (q11EdgeS002G001082F00AtanDown ^ 2)) = q11EdgeS002G001082F00AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G001082F00AtanDown ^ 2) 1 q11EdgeS002G001082F00AtanP1 q11EdgeS002G001082F00AtanP2 q11EdgeS002G001082F00AtanP1_exact hBridge19
private theorem root158SharedFracBridge_f37bc2119b137626 : q11EdgeS002G001082F00AtanP3 = N3.frac (6188330905520600405650704717092790863377246926282702117872041) (((1 * 2 ^ 228 : Nat) : Int)) := by simp only [q11EdgeS002G001082F00AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G001082F00AtanP3_exact : (q11EdgeS002G001082F00AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS002G001082F00AtanP3 := by
  have hBridge1 : q11EdgeS002G001082F00AtanP3 = N3.frac (6188330905520600405650704717092790863377246926282702117872041) (((1 * 2 ^ 228 : Nat) : Int)) := root158SharedFracBridge_f37bc2119b137626
  have hBridge2 : q11EdgeS002G001082F00AtanP2 = N3.frac (33706657308244130536445124665672497254961) (((1 * 2 ^ 152 : Nat) : Int)) := root158SharedFracBridge_2ffe5c861ed25408
  have hBridge3 : q11EdgeS002G001082F00AtanDown = N3.frac (13549676341) (274877906944) := rfl
  have hInt4 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (13549676341 : Int) * (13549676341 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (183593728945855148281 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge8 : (q11EdgeS002G001082F00AtanDown * q11EdgeS002G001082F00AtanDown) = N3.frac (183593728945855148281) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G001082F00AtanDown ^ 2) = (q11EdgeS002G001082F00AtanDown * q11EdgeS002G001082F00AtanDown) := pow_two q11EdgeS002G001082F00AtanDown
  have hBridge10 : (q11EdgeS002G001082F00AtanDown ^ 2) = N3.frac (183593728945855148281) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (33706657308244130536445124665672497254961 : Int) * (183593728945855148281 : Int) * (((1 * 2 ^ 228 : Nat) : Int) : Int) = (6188330905520600405650704717092790863377246926282702117872041 : Int) * ((1 * 2 ^ 152 : Nat) : Int) * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G001082F00AtanP2 * (q11EdgeS002G001082F00AtanDown ^ 2)) = N3.frac (6188330905520600405650704717092790863377246926282702117872041) (((1 * 2 ^ 228 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (6188330905520600405650704717092790863377246926282702117872041 : Int) * ((1 * 2 ^ 228 : Nat) : Int) = (6188330905520600405650704717092790863377246926282702117872041 : Int) * ((1 * 2 ^ 228 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G001082F00AtanP2 * (q11EdgeS002G001082F00AtanDown ^ 2)) = q11EdgeS002G001082F00AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G001082F00AtanDown ^ 2) 2 q11EdgeS002G001082F00AtanP2 q11EdgeS002G001082F00AtanP3 q11EdgeS002G001082F00AtanP2_exact hBridge19
private theorem root158SharedFracBridge_2de4953f2b808a39 : q11EdgeS002G001082F00AtanP4 = N3.frac (1136138746895407455524807643025146857009715290888590367634300121984060080239111521) (((1 * 2 ^ 304 : Nat) : Int)) := by simp only [q11EdgeS002G001082F00AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G001082F00AtanP4_exact : (q11EdgeS002G001082F00AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS002G001082F00AtanP4 := by
  have hBridge1 : q11EdgeS002G001082F00AtanP4 = N3.frac (1136138746895407455524807643025146857009715290888590367634300121984060080239111521) (((1 * 2 ^ 304 : Nat) : Int)) := root158SharedFracBridge_2de4953f2b808a39
  have hBridge2 : q11EdgeS002G001082F00AtanP3 = N3.frac (6188330905520600405650704717092790863377246926282702117872041) (((1 * 2 ^ 228 : Nat) : Int)) := root158SharedFracBridge_f37bc2119b137626
  have hBridge3 : q11EdgeS002G001082F00AtanDown = N3.frac (13549676341) (274877906944) := rfl
  have hInt4 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (13549676341 : Int) * (13549676341 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (183593728945855148281 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge8 : (q11EdgeS002G001082F00AtanDown * q11EdgeS002G001082F00AtanDown) = N3.frac (183593728945855148281) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G001082F00AtanDown ^ 2) = (q11EdgeS002G001082F00AtanDown * q11EdgeS002G001082F00AtanDown) := pow_two q11EdgeS002G001082F00AtanDown
  have hBridge10 : (q11EdgeS002G001082F00AtanDown ^ 2) = N3.frac (183593728945855148281) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (6188330905520600405650704717092790863377246926282702117872041 : Int) * (183593728945855148281 : Int) * (((1 * 2 ^ 304 : Nat) : Int) : Int) = (1136138746895407455524807643025146857009715290888590367634300121984060080239111521 : Int) * ((1 * 2 ^ 228 : Nat) : Int) * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G001082F00AtanP3 * (q11EdgeS002G001082F00AtanDown ^ 2)) = N3.frac (1136138746895407455524807643025146857009715290888590367634300121984060080239111521) (((1 * 2 ^ 304 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (1136138746895407455524807643025146857009715290888590367634300121984060080239111521 : Int) * ((1 * 2 ^ 304 : Nat) : Int) = (1136138746895407455524807643025146857009715290888590367634300121984060080239111521 : Int) * ((1 * 2 ^ 304 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G001082F00AtanP3 * (q11EdgeS002G001082F00AtanDown ^ 2)) = q11EdgeS002G001082F00AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G001082F00AtanDown ^ 2) 3 q11EdgeS002G001082F00AtanP3 q11EdgeS002G001082F00AtanP4 q11EdgeS002G001082F00AtanP3_exact hBridge19
private theorem root158SharedFracBridge_8fe082f482412c78 : q11EdgeS002G001082F00AtanP5 = N3.frac (208587949142398963751338778909209755093448958321566098979892390495717591767967150661117873631150445401) (((1 * 2 ^ 380 : Nat) : Int)) := by simp only [q11EdgeS002G001082F00AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G001082F00AtanP5_exact : (q11EdgeS002G001082F00AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS002G001082F00AtanP5 := by
  have hBridge1 : q11EdgeS002G001082F00AtanP5 = N3.frac (208587949142398963751338778909209755093448958321566098979892390495717591767967150661117873631150445401) (((1 * 2 ^ 380 : Nat) : Int)) := root158SharedFracBridge_8fe082f482412c78
  have hBridge2 : q11EdgeS002G001082F00AtanP4 = N3.frac (1136138746895407455524807643025146857009715290888590367634300121984060080239111521) (((1 * 2 ^ 304 : Nat) : Int)) := root158SharedFracBridge_2de4953f2b808a39
  have hBridge3 : q11EdgeS002G001082F00AtanDown = N3.frac (13549676341) (274877906944) := rfl
  have hInt4 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (13549676341 : Int) * (13549676341 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (183593728945855148281 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge8 : (q11EdgeS002G001082F00AtanDown * q11EdgeS002G001082F00AtanDown) = N3.frac (183593728945855148281) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G001082F00AtanDown ^ 2) = (q11EdgeS002G001082F00AtanDown * q11EdgeS002G001082F00AtanDown) := pow_two q11EdgeS002G001082F00AtanDown
  have hBridge10 : (q11EdgeS002G001082F00AtanDown ^ 2) = N3.frac (183593728945855148281) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1136138746895407455524807643025146857009715290888590367634300121984060080239111521 : Int) * (183593728945855148281 : Int) * (((1 * 2 ^ 380 : Nat) : Int) : Int) = (208587949142398963751338778909209755093448958321566098979892390495717591767967150661117873631150445401 : Int) * ((1 * 2 ^ 304 : Nat) : Int) * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G001082F00AtanP4 * (q11EdgeS002G001082F00AtanDown ^ 2)) = N3.frac (208587949142398963751338778909209755093448958321566098979892390495717591767967150661117873631150445401) (((1 * 2 ^ 380 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (208587949142398963751338778909209755093448958321566098979892390495717591767967150661117873631150445401 : Int) * ((1 * 2 ^ 380 : Nat) : Int) = (208587949142398963751338778909209755093448958321566098979892390495717591767967150661117873631150445401 : Int) * ((1 * 2 ^ 380 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G001082F00AtanP4 * (q11EdgeS002G001082F00AtanDown ^ 2)) = q11EdgeS002G001082F00AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G001082F00AtanDown ^ 2) 4 q11EdgeS002G001082F00AtanP4 q11EdgeS002G001082F00AtanP5 q11EdgeS002G001082F00AtanP4_exact hBridge19
private theorem root158SharedFracBridge_09a969140d52f3ce : q11EdgeS002G001082F00AtanP6 = N3.frac (38295439396221414184158610053992877209009350976418802395085332440709400557613718028603089301884520744641269363382049505681) (((1 * 2 ^ 456 : Nat) : Int)) := by simp only [q11EdgeS002G001082F00AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G001082F00AtanP6_exact : (q11EdgeS002G001082F00AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS002G001082F00AtanP6 := by
  have hBridge1 : q11EdgeS002G001082F00AtanP6 = N3.frac (38295439396221414184158610053992877209009350976418802395085332440709400557613718028603089301884520744641269363382049505681) (((1 * 2 ^ 456 : Nat) : Int)) := root158SharedFracBridge_09a969140d52f3ce
  have hBridge2 : q11EdgeS002G001082F00AtanP5 = N3.frac (208587949142398963751338778909209755093448958321566098979892390495717591767967150661117873631150445401) (((1 * 2 ^ 380 : Nat) : Int)) := root158SharedFracBridge_8fe082f482412c78
  have hBridge3 : q11EdgeS002G001082F00AtanDown = N3.frac (13549676341) (274877906944) := rfl
  have hInt4 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (13549676341 : Int) * (13549676341 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (183593728945855148281 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge8 : (q11EdgeS002G001082F00AtanDown * q11EdgeS002G001082F00AtanDown) = N3.frac (183593728945855148281) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G001082F00AtanDown ^ 2) = (q11EdgeS002G001082F00AtanDown * q11EdgeS002G001082F00AtanDown) := pow_two q11EdgeS002G001082F00AtanDown
  have hBridge10 : (q11EdgeS002G001082F00AtanDown ^ 2) = N3.frac (183593728945855148281) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 456 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 456 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (208587949142398963751338778909209755093448958321566098979892390495717591767967150661117873631150445401 : Int) * (183593728945855148281 : Int) * (((1 * 2 ^ 456 : Nat) : Int) : Int) = (38295439396221414184158610053992877209009350976418802395085332440709400557613718028603089301884520744641269363382049505681 : Int) * ((1 * 2 ^ 380 : Nat) : Int) * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G001082F00AtanP5 * (q11EdgeS002G001082F00AtanDown ^ 2)) = N3.frac (38295439396221414184158610053992877209009350976418802395085332440709400557613718028603089301884520744641269363382049505681) (((1 * 2 ^ 456 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 456 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 456 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 456 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 456 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (38295439396221414184158610053992877209009350976418802395085332440709400557613718028603089301884520744641269363382049505681 : Int) * ((1 * 2 ^ 456 : Nat) : Int) = (38295439396221414184158610053992877209009350976418802395085332440709400557613718028603089301884520744641269363382049505681 : Int) * ((1 * 2 ^ 456 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G001082F00AtanP5 * (q11EdgeS002G001082F00AtanDown ^ 2)) = q11EdgeS002G001082F00AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G001082F00AtanDown ^ 2) 5 q11EdgeS002G001082F00AtanP5 q11EdgeS002G001082F00AtanP6 q11EdgeS002G001082F00AtanP5_exact hBridge19
def q11EdgeS002G001082F00AtanSeries : QI := ⟨((113475511619804928475765681551817836443572335307313375982669236686813346718472104046264385790134586970649313404605981116246851950520971578030798475199059 : Rat) / (45045 * 2 ^ 494)), ((113475511621900320893176308189846371603640753804732706435492048938961022525162100517820391838443458570145500037746231487716429064377403173704873291709869 : Rat) / (45045 * 2 ^ 494))⟩
def q11EdgeS002G001082F00AtanShifted : QI := ⟨((113475511619804928475765681551817836443572335307313375982669236686813346718472104046264385790134586970649313404605981116246851950520971578030798475199059 : Rat) / (45045 * 2 ^ 494)), ((113475511621900320893176308189846371603640753804732706435492048938961022525162100517820391838443458570145500037746231487716429064377403173704873291709869 : Rat) / (45045 * 2 ^ 494))⟩
def q11EdgeS002G001082F00AtanPositive : QI := ⟨((66861896825076147545148850248606150384742414920275322308244208137581546932529402402921186208527830888741450386513105669286382405304064497635938474272703476379766821063 : Rat) / (859165191650390625 * 2 ^ 494)), ((66861896825116113983994106071889713880294388332700492601110036767599036282025628139228996789671630494406460734792903040783644343375148919245635740154670686449195478841 : Rat) / (859165191650390625 * 2 ^ 494))⟩
def q11EdgeS002G001082F00AtanValue : QI := ⟨((418238488759 : Rat) / 274877906944), ((836476977519 : Rat) / 549755813888)⟩
private theorem root158SharedFracBridge_bbad284c458a4441 : q11EdgeS002G001082F00AtanSeries.lo = N3.frac (113475511619804928475765681551817836443572335307313375982669236686813346718472104046264385790134586970649313404605981116246851950520971578030798475199059) (((45045 * 2 ^ 494 : Nat) : Int)) := by simp only [q11EdgeS002G001082F00AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_781339d64816cecf : q11EdgeS002G001082F00AtanSeries.hi = N3.frac (113475511621900320893176308189846371603640753804732706435492048938961022525162100517820391838443458570145500037746231487716429064377403173704873291709869) (((45045 * 2 ^ 494 : Nat) : Int)) := by simp only [q11EdgeS002G001082F00AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G001082F00AtanSeries_exact : atser q11EdgeS002G001082F00AtanRatio = q11EdgeS002G001082F00AtanSeries := by
  refine q11Atser082_exact q11EdgeS002G001082F00AtanRatio q11EdgeS002G001082F00AtanDown q11EdgeS002G001082F00AtanUp q11EdgeS002G001082F00AtanH0 q11EdgeS002G001082F00AtanP6 q11EdgeS002G001082F00AtanSeries
    q11EdgeS002G001082F00AtanDown_exact q11EdgeS002G001082F00AtanUp_exact q11EdgeS002G001082F00AtanH0_exact q11EdgeS002G001082F00AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G001082F00AtanDown = N3.frac (13549676341) (274877906944) := rfl
  have hBridge5 : q11EdgeS002G001082F00AtanUp = N3.frac (54198705365) (1099511627776) := rfl
  have hBridge6 : q11EdgeS002G001082F00AtanH0 = N3.frac (8526095745115590230001161610185458354161738894729033585816608904404416123810215764215827912467429740746764987013640573) (((3465 * 2 ^ 380 : Nat) : Int)) := root158SharedFracBridge_1af0604a6c641b92
  have hBridge7 : q11EdgeS002G001082F00AtanP6 = N3.frac (38295439396221414184158610053992877209009350976418802395085332440709400557613718028603089301884520744641269363382049505681) (((1 * 2 ^ 456 : Nat) : Int)) := root158SharedFracBridge_09a969140d52f3ce
  have hInt8 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt9 : 0 < (274877906944 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 274877906943 rfl
  have hInt10 : (0 : Int) * 274877906944 ≤ (13549676341 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 13549676341 rfl
  have hBridge11 : (0 : Rat) ≤ q11EdgeS002G001082F00AtanDown := by simpa only [hBridge1, hBridge4] using N3.le hInt8 hInt9 hInt10
  have hInt12 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((3465 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt14 : (((3465 * 2 ^ 418 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 418 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt15 : (13549676341 : Int) * (8526095745115590230001161610185458354161738894729033585816608904404416123810215764215827912467429740746764987013640573 : Int) * (((3465 * 2 ^ 418 : Nat) : Int) : Int) = (115525837798693479249697487872047369683626112389329475983533698836858447848710207314500437883287351691276205216825897916255783393 : Int) * 274877906944 * ((3465 * 2 ^ 380 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS002G001082F00AtanDown * q11EdgeS002G001082F00AtanH0) = N3.frac (115525837798693479249697487872047369683626112389329475983533698836858447848710207314500437883287351691276205216825897916255783393) (((3465 * 2 ^ 418 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hInt17 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (((1 * 2 ^ 456 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 456 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt19 : (((1 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (13549676341 : Int) * (38295439396221414184158610053992877209009350976418802395085332440709400557613718028603089301884520744641269363382049505681 : Int) * (((1 * 2 ^ 494 : Nat) : Int) : Int) = (518890809155180620568655735640032020901432114972947095720241863647999949991790802589208440393254897447789510025225887931216590793221 : Int) * 274877906944 * ((1 * 2 ^ 456 : Nat) : Int) := rfl
  have hBridge21 : (q11EdgeS002G001082F00AtanDown * q11EdgeS002G001082F00AtanP6) = N3.frac (518890809155180620568655735640032020901432114972947095720241863647999949991790802589208440393254897447789510025225887931216590793221) (((1 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt23 : (((1 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (((13 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt26 : (13 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (518890809155180620568655735640032020901432114972947095720241863647999949991790802589208440393254897447789510025225887931216590793221 : Int) * 1 * (((13 * 2 ^ 494 : Nat) : Int) : Int) = (518890809155180620568655735640032020901432114972947095720241863647999949991790802589208440393254897447789510025225887931216590793221 : Int) * ((1 * 2 ^ 494 : Nat) : Int) * (13 : Int) := rfl
  have hBridge28 : ((q11EdgeS002G001082F00AtanDown * q11EdgeS002G001082F00AtanP6) / (13 : Rat)) = N3.frac (518890809155180620568655735640032020901432114972947095720241863647999949991790802589208440393254897447789510025225887931216590793221) (((13 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge21 hBridge22).trans (N3.div hInt23 hInt26 hInt24 hInt25 hInt27)
  have hInt29 : (((3465 * 2 ^ 418 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 418 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt30 : (((13 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt31 : (((45045 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt32 : ((115525837798693479249697487872047369683626112389329475983533698836858447848710207314500437883287351691276205216825897916255783393 : Int) * ((13 * 2 ^ 494 : Nat) : Int) - (518890809155180620568655735640032020901432114972947095720241863647999949991790802589208440393254897447789510025225887931216590793221 : Int) * ((3465 * 2 ^ 418 : Nat) : Int)) * (((45045 * 2 ^ 494 : Nat) : Int) : Int) = (113475511619804928475765681551817836443572335307313375982669236686813346718472104046264385790134586970649313404605981116246851950520971578030798475199059 : Int) * ((3465 * 2 ^ 418 : Nat) : Int) * ((13 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge33 : ((q11EdgeS002G001082F00AtanDown * q11EdgeS002G001082F00AtanH0) - ((q11EdgeS002G001082F00AtanDown * q11EdgeS002G001082F00AtanP6) / (13 : Rat))) = N3.frac (113475511619804928475765681551817836443572335307313375982669236686813346718472104046264385790134586970649313404605981116246851950520971578030798475199059) (((45045 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge28).trans (N3.sub hInt29 hInt30 hInt31 hInt32)
  have hInt34 : (((3465 * 2 ^ 418 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 418 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt35 : (((13 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt36 : (((45045 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt37 : ((115525837798693479249697487872047369683626112389329475983533698836858447848710207314500437883287351691276205216825897916255783393 : Int) * ((13 * 2 ^ 494 : Nat) : Int) + (518890809155180620568655735640032020901432114972947095720241863647999949991790802589208440393254897447789510025225887931216590793221 : Int) * ((3465 * 2 ^ 418 : Nat) : Int)) * (((45045 * 2 ^ 494 : Nat) : Int) : Int) = (113475511619804932071678988997219536984356583292735280829593793449336720059748219126904039233244848913863805329862420429428156425336374941361772672220589 : Int) * ((3465 * 2 ^ 418 : Nat) : Int) * ((13 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge38 : ((q11EdgeS002G001082F00AtanDown * q11EdgeS002G001082F00AtanH0) + ((q11EdgeS002G001082F00AtanDown * q11EdgeS002G001082F00AtanP6) / (13 : Rat))) = N3.frac (113475511619804932071678988997219536984356583292735280829593793449336720059748219126904039233244848913863805329862420429428156425336374941361772672220589) (((45045 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge28).trans (N3.add hInt34 hInt35 hInt36 hInt37)
  have hInt39 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((54198705365 : Int) * 274877906944 - (13549676341 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 274877906944 := rfl
  have hBridge43 : (q11EdgeS002G001082F00AtanUp - q11EdgeS002G001082F00AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (((45045 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt45 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (((45045 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt47 : ((113475511619804932071678988997219536984356583292735280829593793449336720059748219126904039233244848913863805329862420429428156425336374941361772672220589 : Int) * 1099511627776 + (1 : Int) * ((45045 * 2 ^ 494 : Nat) : Int)) * (((45045 * 2 ^ 494 : Nat) : Int) : Int) = (113475511621900320893176308189846371603640753804732706435492048938961022525162100517820391838443458570145500037746231487716429064377403173704873291709869 : Int) * ((45045 * 2 ^ 494 : Nat) : Int) * 1099511627776 := rfl
  have hBridge48 : (((q11EdgeS002G001082F00AtanDown * q11EdgeS002G001082F00AtanH0) + ((q11EdgeS002G001082F00AtanDown * q11EdgeS002G001082F00AtanP6) / (13 : Rat))) + (q11EdgeS002G001082F00AtanUp - q11EdgeS002G001082F00AtanDown)) = N3.frac (113475511621900320893176308189846371603640753804732706435492048938961022525162100517820391838443458570145500037746231487716429064377403173704873291709869) (((45045 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge38 hBridge43).trans (N3.add hInt44 hInt45 hInt46 hInt47)
  have hInt49 : (2 : Nat) * 6 + 1 = 13 := rfl
  have hBridge50 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt49
  have hBridge51 : q11EdgeS002G001082F00AtanSeries.lo = N3.frac (113475511619804928475765681551817836443572335307313375982669236686813346718472104046264385790134586970649313404605981116246851950520971578030798475199059) (((45045 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_bbad284c458a4441
  have hBridge52 : q11EdgeS002G001082F00AtanSeries.hi = N3.frac (113475511621900320893176308189846371603640753804732706435492048938961022525162100517820391838443458570145500037746231487716429064377403173704873291709869) (((45045 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_781339d64816cecf
  have hInt53 : (((45045 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt54 : (((45045 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt55 : (113475511619804928475765681551817836443572335307313375982669236686813346718472104046264385790134586970649313404605981116246851950520971578030798475199059 : Int) * ((45045 * 2 ^ 494 : Nat) : Int) = (113475511619804928475765681551817836443572335307313375982669236686813346718472104046264385790134586970649313404605981116246851950520971578030798475199059 : Int) * ((45045 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge56 : ((q11EdgeS002G001082F00AtanDown * q11EdgeS002G001082F00AtanH0) - ((q11EdgeS002G001082F00AtanDown * q11EdgeS002G001082F00AtanP6) / (13 : Rat))) = q11EdgeS002G001082F00AtanSeries.lo := by simpa only [hBridge33, hBridge51] using N3.eq hInt53 hInt54 hInt55
  have hInt57 : (((45045 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt58 : (((45045 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt59 : (113475511621900320893176308189846371603640753804732706435492048938961022525162100517820391838443458570145500037746231487716429064377403173704873291709869 : Int) * ((45045 * 2 ^ 494 : Nat) : Int) = (113475511621900320893176308189846371603640753804732706435492048938961022525162100517820391838443458570145500037746231487716429064377403173704873291709869 : Int) * ((45045 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge60 : (((q11EdgeS002G001082F00AtanDown * q11EdgeS002G001082F00AtanH0) + ((q11EdgeS002G001082F00AtanDown * q11EdgeS002G001082F00AtanP6) / (13 : Rat))) + (q11EdgeS002G001082F00AtanUp - q11EdgeS002G001082F00AtanDown)) = q11EdgeS002G001082F00AtanSeries.hi := by simpa only [hBridge48, hBridge52] using N3.eq hInt57 hInt58 hInt59
  simp only [q11QIFields082, q11AtserFinish082, abs_of_nonneg hBridge11, nAtan, hBridge50]
  exact ⟨hBridge56, hBridge60⟩
private theorem root158SharedFracBridge_acf46b3555720f46 : q11EdgeS002G001082F00AtanShifted.lo = N3.frac (113475511619804928475765681551817836443572335307313375982669236686813346718472104046264385790134586970649313404605981116246851950520971578030798475199059) (((45045 * 2 ^ 494 : Nat) : Int)) := by simp only [q11EdgeS002G001082F00AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_c91d15c10436a91e : q11EdgeS002G001082F00AtanShifted.hi = N3.frac (113475511621900320893176308189846371603640753804732706435492048938961022525162100517820391838443458570145500037746231487716429064377403173704873291709869) (((45045 * 2 ^ 494 : Nat) : Int)) := by simp only [q11EdgeS002G001082F00AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G001082F00AtanShifted_exact : atanS q11EdgeS002G001082F00AtanReduced = q11EdgeS002G001082F00AtanShifted := by
  refine q11AtanS082_exact q11EdgeS002G001082F00AtanReduced q11EdgeS002G001082F00AtanRatio q11EdgeS002G001082F00AtanIndex q11EdgeS002G001082F00AtanSeries q11EdgeS002G001082F00AtanShifted
    q11EdgeS002G001082F00AtanIndex_exact q11EdgeS002G001082F00AtanRatio_exact q11EdgeS002G001082F00AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G001082F00AtanSeries.lo = N3.frac (113475511619804928475765681551817836443572335307313375982669236686813346718472104046264385790134586970649313404605981116246851950520971578030798475199059) (((45045 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_bbad284c458a4441
  have hBridge5 : q11EdgeS002G001082F00AtanSeries.hi = N3.frac (113475511621900320893176308189846371603640753804732706435492048938961022525162100517820391838443458570145500037746231487716429064377403173704873291709869) (((45045 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_781339d64816cecf
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (((45045 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt8 : (((45045 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt9 : ((0 : Int) * ((45045 * 2 ^ 494 : Nat) : Int) + (113475511619804928475765681551817836443572335307313375982669236686813346718472104046264385790134586970649313404605981116246851950520971578030798475199059 : Int) * 1) * (((45045 * 2 ^ 494 : Nat) : Int) : Int) = (113475511619804928475765681551817836443572335307313375982669236686813346718472104046264385790134586970649313404605981116246851950520971578030798475199059 : Int) * 1 * ((45045 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge10 : ((0 : Rat) + q11EdgeS002G001082F00AtanSeries.lo) = N3.frac (113475511619804928475765681551817836443572335307313375982669236686813346718472104046264385790134586970649313404605981116246851950520971578030798475199059) (((45045 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge4).trans (N3.add hInt6 hInt7 hInt8 hInt9)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((45045 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt13 : (((45045 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt14 : ((0 : Int) * ((45045 * 2 ^ 494 : Nat) : Int) + (113475511621900320893176308189846371603640753804732706435492048938961022525162100517820391838443458570145500037746231487716429064377403173704873291709869 : Int) * 1) * (((45045 * 2 ^ 494 : Nat) : Int) : Int) = (113475511621900320893176308189846371603640753804732706435492048938961022525162100517820391838443458570145500037746231487716429064377403173704873291709869 : Int) * 1 * ((45045 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge15 : ((0 : Rat) + q11EdgeS002G001082F00AtanSeries.hi) = N3.frac (113475511621900320893176308189846371603640753804732706435492048938961022525162100517820391838443458570145500037746231487716429064377403173704873291709869) (((45045 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge5).trans (N3.add hInt11 hInt12 hInt13 hInt14)
  have hBridge16 : q11EdgeS002G001082F00AtanShifted.lo = N3.frac (113475511619804928475765681551817836443572335307313375982669236686813346718472104046264385790134586970649313404605981116246851950520971578030798475199059) (((45045 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_acf46b3555720f46
  have hBridge17 : q11EdgeS002G001082F00AtanShifted.hi = N3.frac (113475511621900320893176308189846371603640753804732706435492048938961022525162100517820391838443458570145500037746231487716429064377403173704873291709869) (((45045 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_c91d15c10436a91e
  have hInt18 : (((45045 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt19 : (((45045 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt20 : (113475511619804928475765681551817836443572335307313375982669236686813346718472104046264385790134586970649313404605981116246851950520971578030798475199059 : Int) * ((45045 * 2 ^ 494 : Nat) : Int) = (113475511619804928475765681551817836443572335307313375982669236686813346718472104046264385790134586970649313404605981116246851950520971578030798475199059 : Int) * ((45045 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge21 : ((0 : Rat) + q11EdgeS002G001082F00AtanSeries.lo) = q11EdgeS002G001082F00AtanShifted.lo := by simpa only [hBridge10, hBridge16] using N3.eq hInt18 hInt19 hInt20
  have hInt22 : (((45045 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt23 : (((45045 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt24 : (113475511621900320893176308189846371603640753804732706435492048938961022525162100517820391838443458570145500037746231487716429064377403173704873291709869 : Int) * ((45045 * 2 ^ 494 : Nat) : Int) = (113475511621900320893176308189846371603640753804732706435492048938961022525162100517820391838443458570145500037746231487716429064377403173704873291709869 : Int) * ((45045 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge25 : ((0 : Rat) + q11EdgeS002G001082F00AtanSeries.hi) = q11EdgeS002G001082F00AtanShifted.hi := by simpa only [hBridge15, hBridge17] using N3.eq hInt22 hInt23 hInt24
  simp only [q11QIFields082, q11EdgeS002G001082F00AtanIndex, atTab, add, pt]
  exact ⟨hBridge21, hBridge25⟩
private theorem root158SharedFracBridge_30868cf062775838 : q11EdgeS002G001082F00AtanPositive.lo = N3.frac (66861896825076147545148850248606150384742414920275322308244208137581546932529402402921186208527830888741450386513105669286382405304064497635938474272703476379766821063) (((859165191650390625 * 2 ^ 494 : Nat) : Int)) := by simp only [q11EdgeS002G001082F00AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_354bf5fc54736d54 : q11EdgeS002G001082F00AtanPositive.hi = N3.frac (66861896825116113983994106071889713880294388332700492601110036767599036282025628139228996789671630494406460734792903040783644343375148919245635740154670686449195478841) (((859165191650390625 * 2 ^ 494 : Nat) : Int)) := by simp only [q11EdgeS002G001082F00AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G001082F00AtanPositive_exact : atanP q11EdgeS002G001082F00AtanMagnitude = q11EdgeS002G001082F00AtanPositive := by
  refine q11AtanP082_exact q11EdgeS002G001082F00AtanMagnitude q11EdgeS002G001082F00AtanReduced q11EdgeS002G001082F00AtanShifted q11EdgeS002G001082F00AtanPositive
    q11EdgeS002G001082F00AtanReduced_exact q11EdgeS002G001082F00AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G001082F00AtanMagnitude = N3.frac (2076978856884383230083) (102381423050000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (102381423050000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 102381423049999999999 rfl
  have hInt7 : (1 : Int) * 102381423050000000000 < (2076978856884383230083 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1974597433834383230082 rfl
  have hBridge8 : (1 : Rat) < q11EdgeS002G001082F00AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS002G001082F00AtanShifted.lo = N3.frac (113475511619804928475765681551817836443572335307313375982669236686813346718472104046264385790134586970649313404605981116246851950520971578030798475199059) (((45045 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_acf46b3555720f46
  have hBridge24 : q11EdgeS002G001082F00AtanShifted.hi = N3.frac (113475511621900320893176308189846371603640753804732706435492048938961022525162100517820391838443458570145500037746231487716429064377403173704873291709869) (((45045 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_c91d15c10436a91e
  have hInt25 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (((45045 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt32 : (((859165191650390625 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt33 : ((157079632679489661923 : Int) * ((45045 * 2 ^ 494 : Nat) : Int) - (113475511621900320893176308189846371603640753804732706435492048938961022525162100517820391838443458570145500037746231487716429064377403173704873291709869 : Int) * 100000000000000000000) * (((859165191650390625 * 2 ^ 494 : Nat) : Int) : Int) = (66861896825076147545148850248606150384742414920275322308244208137581546932529402402921186208527830888741450386513105669286382405304064497635938474272703476379766821063 : Int) * 100000000000000000000 * ((45045 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS002G001082F00AtanShifted.hi) = N3.frac (66861896825076147545148850248606150384742414920275322308244208137581546932529402402921186208527830888741450386513105669286382405304064497635938474272703476379766821063) (((859165191650390625 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (((45045 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt42 : (((859165191650390625 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt43 : ((314159265358979323847 : Int) * ((45045 * 2 ^ 494 : Nat) : Int) - (113475511619804928475765681551817836443572335307313375982669236686813346718472104046264385790134586970649313404605981116246851950520971578030798475199059 : Int) * 200000000000000000000) * (((859165191650390625 * 2 ^ 494 : Nat) : Int) : Int) = (66861896825116113983994106071889713880294388332700492601110036767599036282025628139228996789671630494406460734792903040783644343375148919245635740154670686449195478841 : Int) * 200000000000000000000 * ((45045 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS002G001082F00AtanShifted.lo) = N3.frac (66861896825116113983994106071889713880294388332700492601110036767599036282025628139228996789671630494406460734792903040783644343375148919245635740154670686449195478841) (((859165191650390625 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS002G001082F00AtanPositive.lo = N3.frac (66861896825076147545148850248606150384742414920275322308244208137581546932529402402921186208527830888741450386513105669286382405304064497635938474272703476379766821063) (((859165191650390625 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_30868cf062775838
  have hBridge46 : q11EdgeS002G001082F00AtanPositive.hi = N3.frac (66861896825116113983994106071889713880294388332700492601110036767599036282025628139228996789671630494406460734792903040783644343375148919245635740154670686449195478841) (((859165191650390625 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_354bf5fc54736d54
  have hInt47 : (((859165191650390625 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt48 : (((859165191650390625 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt49 : (66861896825076147545148850248606150384742414920275322308244208137581546932529402402921186208527830888741450386513105669286382405304064497635938474272703476379766821063 : Int) * ((859165191650390625 * 2 ^ 494 : Nat) : Int) = (66861896825076147545148850248606150384742414920275322308244208137581546932529402402921186208527830888741450386513105669286382405304064497635938474272703476379766821063 : Int) * ((859165191650390625 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS002G001082F00AtanShifted.hi) = q11EdgeS002G001082F00AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((859165191650390625 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt52 : (((859165191650390625 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt53 : (66861896825116113983994106071889713880294388332700492601110036767599036282025628139228996789671630494406460734792903040783644343375148919245635740154670686449195478841 : Int) * ((859165191650390625 * 2 ^ 494 : Nat) : Int) = (66861896825116113983994106071889713880294388332700492601110036767599036282025628139228996789671630494406460734792903040783644343375148919245635740154670686449195478841 : Int) * ((859165191650390625 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS002G001082F00AtanShifted.lo) = q11EdgeS002G001082F00AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS002G001082F00AtanValue_exact : atanI q11EdgeS002G001082F00AtanArgument = q11EdgeS002G001082F00AtanValue := by
  refine q11AtanI082_exact q11EdgeS002G001082F00AtanArgument q11EdgeS002G001082F00AtanMagnitude q11EdgeS002G001082F00AtanPositive q11EdgeS002G001082F00AtanValue
    q11EdgeS002G001082F00AtanMagnitude_exact q11EdgeS002G001082F00AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G001082F00AtanArgument = N3.frac (2076978856884383230083) (102381423050000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (102381423050000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 102381423049999999999 rfl
  have hInt7 : (0 : Int) * 102381423050000000000 ≤ (2076978856884383230083 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2076978856884383230083 rfl
  have hBridge8 : (0 : Rat) ≤ q11EdgeS002G001082F00AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS002G001082F00AtanPositive.lo = N3.frac (66861896825076147545148850248606150384742414920275322308244208137581546932529402402921186208527830888741450386513105669286382405304064497635938474272703476379766821063) (((859165191650390625 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_30868cf062775838
  have hBridge10 : q11EdgeS002G001082F00AtanPositive.hi = N3.frac (66861896825116113983994106071889713880294388332700492601110036767599036282025628139228996789671630494406460734792903040783644343375148919245635740154670686449195478841) (((859165191650390625 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_354bf5fc54736d54
  have hInt11 : 0 < ((859165191650390625 * 2 ^ 494) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 859165191650390625 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt12 : (1672953955036 : Int) * ((859165191650390625 * 2 ^ 494 : Nat) : Int) ≤ (66861896825076147545148850248606150384742414920275322308244208137581546932529402402921186208527830888741450386513105669286382405304064497635938474272703476379766821063 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 8161311089790466490289651594242141390701014909158022903379981277795714863579974333622896646482382909601214649408836718918307031546072681616738036891384978296052645888 rfl
  have hInt13 : (66861896825076147545148850248606150384742414920275322308244208137581546932529402402921186208527830888741450386513105669286382405304064497635938474272703476379766821063 : Int) * 1099511627776 < ((1672953955036 : Int)+1) * ((859165191650390625 * 2 ^ 494 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 35782177488016992904267863160768226185063236133449360062385870361680807003650132653351849732422303290678286635704838696183397363601908822015087268708615021703947354111 rfl
  have hBridge14 : (rdn q11EdgeS002G001082F00AtanPositive.lo) = N3.frac (1672953955036) 1099511627776 := root129_rdn_cert (1672953955036 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((859165191650390625 * 2 ^ 494) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 859165191650390625 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt16 : ((1672953955038 : Int)-1) * ((859165191650390625 * 2 ^ 494 : Nat) : Int) < (66861896825116113983994106071889713880294388332700492601110036767599036282025628139228996789671630494406460734792903040783644343375148919245635740154670686449195478841 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 8161386743140195129386037059434596119609136369456516895207899651657717892494823602743786621860135714326402794695821159403140637991802134443348159786226466087675887615 rfl
  have hInt17 : (66861896825116113983994106071889713880294388332700492601110036767599036282025628139228996789671630494406460734792903040783644343375148919245635740154670686449195478841 : Int) * 1099511627776 ≤ (1672953955038 : Int) * ((859165191650390625 * 2 ^ 494 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 35782101834667264265171477695575771456155114673150866070557951987818803974735283384230959757044550485953098490417854255698563757156179369188477145813773533912324112384 rfl
  have hBridge18 : (rup q11EdgeS002G001082F00AtanPositive.hi) = N3.frac (1672953955038) 1099511627776 := root129_rup_cert (1672953955038 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS002G001082F00AtanValue.lo = N3.frac (418238488759) (274877906944) := rfl
  have hBridge20 : q11EdgeS002G001082F00AtanValue.hi = N3.frac (836476977519) (549755813888) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1672953955036 : Int) * 274877906944 = (418238488759 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn q11EdgeS002G001082F00AtanPositive.lo) = q11EdgeS002G001082F00AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1672953955038 : Int) * 549755813888 = (836476977519 : Int) * 1099511627776 := rfl
  have hBridge28 : (rup q11EdgeS002G001082F00AtanPositive.hi) = q11EdgeS002G001082F00AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS002G001082F00 : EV := ⟨⟨((444870603645 : Rat) / 1099511627776), ((444870603649 : Rat) / 1099511627776)⟩, ⟨((2341278152253 : Rat) / 2199023255552), ((2341278152255 : Rat) / 2199023255552)⟩, ⟨((418238488759 : Rat) / 274877906944), ((836476977519 : Rat) / 549755813888)⟩⟩
theorem q11EdgeS002G001082F00AtU_exact : edge q11EdgeS002G001082F00U q11EdgeS002G001082Y = q11EdgeS002G001082F00 := by
  refine q11Edge082_exact q11EdgeS002G001082F00U q11EdgeS002G001082Y q11EdgeS002G001082F00LogArgument q11EdgeS002G001082F00AtanArgument q11EdgeS002G001082F00LogValue q11EdgeS002G001082F00AtanValue q11EdgeS002G001082F00
    q11EdgeS002G001082F00LogArgument_exact q11EdgeS002G001082F00AtanArgument_exact q11EdgeS002G001082F00LogValue_exact q11EdgeS002G001082F00AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G001082F00U = N3.frac (14538851998190682610581) (5019588331019675845000) := rfl
  have hBridge5 : q11EdgeS002G001082Y = N3.frac (143333992270000000) (1003917666203935169) := rfl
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
  have hInt17 : 0 < (5019588331019675845000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 5019588331019675844999 rfl
  have hInt18 : (0 : Int) * 5019588331019675845000 ≤ (14538851998190682610581 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 14538851998190682610581 rfl
  have hBridge19 : (0 : Rat) ≤ q11EdgeS002G001082F00U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt21 : 0 < (1003917666203935169 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1003917666203935168 rfl
  have hInt22 : (0 : Int) * 1003917666203935169 ≤ (143333992270000000 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 143333992270000000 rfl
  have hBridge23 : (0 : Rat) ≤ q11EdgeS002G001082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS002G001082F00LogValue.lo = N3.frac (2341278152253) (1099511627776) := rfl
  have hBridge25 : q11EdgeS002G001082F00LogValue.hi = N3.frac (2341278152255) (1099511627776) := rfl
  have hInt26 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) * (2341278152253 : Int) * (2199023255552 : Int) = (2341278152253 : Int) * 2 * 1099511627776 := rfl
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS002G001082F00LogValue.lo) = N3.frac (2341278152253) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1 : Int) * (2341278152255 : Int) * (2199023255552 : Int) = (2341278152255 : Int) * 2 * 1099511627776 := rfl
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS002G001082F00LogValue.hi) = N3.frac (2341278152255) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS002G001082F00AtanValue.lo = N3.frac (418238488759) (274877906944) := rfl
  have hBridge37 : q11EdgeS002G001082F00AtanValue.hi = N3.frac (836476977519) (549755813888) := rfl
  have hInt38 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : ((2341278152253 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (142254896701 : Int) * 2199023255552 * 1 := rfl
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G001082F00LogValue.lo) - (1 : Rat)) = N3.frac (142254896701) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (5019588331019675845000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt44 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (11038191473209717804439636541440000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (14538851998190682610581 : Int) * (142254896701 : Int) * (11038191473209717804439636541440000 : Int) = (2068222889153742993668877164593281 : Int) * 5019588331019675845000 * 2199023255552 := rfl
  have hBridge47 : (q11EdgeS002G001082F00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G001082F00LogValue.lo) - (1 : Rat))) = N3.frac (2068222889153742993668877164593281) (11038191473209717804439636541440000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (1003917666203935169 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt50 : (2155896772111273008679616512 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (143333992270000000 : Int) * (418238488759 : Int) * (2155896772111273008679616512 : Int) = (468342127459367092913515625 : Int) * 1003917666203935169 * 274877906944 := rfl
  have hBridge52 : (q11EdgeS002G001082Y * q11EdgeS002G001082F00AtanValue.lo) = N3.frac (468342127459367092913515625) (2155896772111273008679616512) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (11038191473209717804439636541440000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (2155896772111273008679616512 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt55 : (11038191473209717804439636541440000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt56 : ((2068222889153742993668877164593281 : Int) * 2155896772111273008679616512 + (468342127459367092913515625 : Int) * 11038191473209717804439636541440000) * (11038191473209717804439636541440000 : Int) = (4466134581745702509386077164593281 : Int) * 11038191473209717804439636541440000 * 2155896772111273008679616512 := rfl
  have hBridge57 : ((q11EdgeS002G001082F00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G001082F00LogValue.lo) - (1 : Rat))) + (q11EdgeS002G001082Y * q11EdgeS002G001082F00AtanValue.lo)) = N3.frac (4466134581745702509386077164593281) (11038191473209717804439636541440000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt59 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt60 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt61 : ((2341278152255 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (142254896703 : Int) * 2199023255552 * 1 := rfl
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G001082F00LogValue.hi) - (1 : Rat)) = N3.frac (142254896703) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (5019588331019675845000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt64 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt65 : (11038191473209717804439636541440000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt66 : (14538851998190682610581 : Int) * (142254896703 : Int) * (11038191473209717804439636541440000 : Int) = (2068222889182820697665258529814443 : Int) * 5019588331019675845000 * 2199023255552 := rfl
  have hBridge67 : (q11EdgeS002G001082F00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G001082F00LogValue.hi) - (1 : Rat))) = N3.frac (2068222889182820697665258529814443) (11038191473209717804439636541440000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (1003917666203935169 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : (4311793544222546017359233024 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt71 : (143333992270000000 : Int) * (836476977519 : Int) * (4311793544222546017359233024 : Int) = (936684254919853982641640625 : Int) * 1003917666203935169 * 549755813888 := rfl
  have hBridge72 : (q11EdgeS002G001082Y * q11EdgeS002G001082F00AtanValue.hi) = N3.frac (936684254919853982641640625) (4311793544222546017359233024) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (11038191473209717804439636541440000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (4311793544222546017359233024 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (11038191473209717804439636541440000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : ((2068222889182820697665258529814443 : Int) * 4311793544222546017359233024 + (936684254919853982641640625 : Int) * 11038191473209717804439636541440000) * (11038191473209717804439636541440000 : Int) = (4466134581777646893227858529814443 : Int) * 11038191473209717804439636541440000 * 4311793544222546017359233024 := rfl
  have hBridge77 : ((q11EdgeS002G001082F00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G001082F00LogValue.hi) - (1 : Rat))) + (q11EdgeS002G001082Y * q11EdgeS002G001082F00AtanValue.hi)) = N3.frac (4466134581777646893227858529814443) (11038191473209717804439636541440000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (11038191473209717804439636541440000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt79 : (444870603645 : Int) * 11038191473209717804439636541440000 ≤ (4466134581745702509386077164593281 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 6003296446568452518288207753773056 rfl
  have hInt80 : (4466134581745702509386077164593281 : Int) * 1099511627776 < ((444870603645 : Int)+1) * 11038191473209717804439636541440000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 5034895026641265286151428787666943 rfl
  have hBridge81 : (rdn ((q11EdgeS002G001082F00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G001082F00LogValue.lo) - (1 : Rat))) + (q11EdgeS002G001082Y * q11EdgeS002G001082F00AtanValue.lo))) = N3.frac (444870603645) 1099511627776 := root129_rdn_cert (444870603645 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (11038191473209717804439636541440000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt83 : ((444870603649 : Int)-1) * 11038191473209717804439636541440000 < (4466134581777646893227858529814443 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 8011943503117680418792682991648767 rfl
  have hInt84 : (4466134581777646893227858529814443 : Int) * 1099511627776 ≤ (444870603649 : Int) * 11038191473209717804439636541440000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3026247970092037385646953549791232 rfl
  have hBridge85 : (rup ((q11EdgeS002G001082F00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G001082F00LogValue.hi) - (1 : Rat))) + (q11EdgeS002G001082Y * q11EdgeS002G001082F00AtanValue.hi))) = N3.frac (444870603649) 1099511627776 := root129_rup_cert (444870603649 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS002G001082F00.g.lo = N3.frac (444870603645) (1099511627776) := rfl
  have hInt87 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (444870603645 : Int) * 1099511627776 = (444870603645 : Int) * 1099511627776 := rfl
  have hBridge90 : (rdn ((q11EdgeS002G001082F00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G001082F00LogValue.lo) - (1 : Rat))) + (q11EdgeS002G001082Y * q11EdgeS002G001082F00AtanValue.lo))) = q11EdgeS002G001082F00.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS002G001082F00.g.hi = N3.frac (444870603649) (1099511627776) := rfl
  have hInt92 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (444870603649 : Int) * 1099511627776 = (444870603649 : Int) * 1099511627776 := rfl
  have hBridge95 : (rup ((q11EdgeS002G001082F00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G001082F00LogValue.hi) - (1 : Rat))) + (q11EdgeS002G001082Y * q11EdgeS002G001082F00AtanValue.hi))) = q11EdgeS002G001082F00.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS002G001082F00.l.lo = N3.frac (2341278152253) (2199023255552) := rfl
  have hInt97 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (2341278152253 : Int) * 2199023255552 = (2341278152253 : Int) * 2199023255552 := rfl
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS002G001082F00LogValue.lo) = q11EdgeS002G001082F00.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS002G001082F00.l.hi = N3.frac (2341278152255) (2199023255552) := rfl
  have hInt102 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (2341278152255 : Int) * 2199023255552 = (2341278152255 : Int) * 2199023255552 := rfl
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS002G001082F00LogValue.hi) = q11EdgeS002G001082F00.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS002G001082F00.a.lo = N3.frac (418238488759) (274877906944) := rfl
  have hInt107 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (418238488759 : Int) * 274877906944 = (418238488759 : Int) * 274877906944 := rfl
  have hBridge110 : q11EdgeS002G001082F00AtanValue.lo = q11EdgeS002G001082F00.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS002G001082F00.a.hi = N3.frac (836476977519) (549755813888) := rfl
  have hInt112 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt113 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt114 : (836476977519 : Int) * 549755813888 = (836476977519 : Int) * 549755813888 := rfl
  have hBridge115 : q11EdgeS002G001082F00AtanValue.hi = q11EdgeS002G001082F00.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS002G001082F00_exact : edge (q11EdgeS002G001082X + frequencyEdge 0) q11EdgeS002G001082Y = q11EdgeS002G001082F00 := by
  rw [q11EdgeS002G001082F00U_exact]
  exact q11EdgeS002G001082F00AtU_exact

end Li2Lean.P0.Q11Data
end
