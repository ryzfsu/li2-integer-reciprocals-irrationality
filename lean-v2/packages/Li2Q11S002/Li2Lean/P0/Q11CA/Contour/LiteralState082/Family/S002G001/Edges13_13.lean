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
def q11EdgeS002G001082F04U : Rat := ((34617205322269385990581 : Rat) / 5019588331019675845000)
def q11EdgeS002G001082F04LogArgument : Rat := ((1198864520157657314471520738956085306620717561 : Rat) / 25196267012908894844929516528876464025000000)
def q11EdgeS002G001082F04AtanArgument : Rat := ((34617205322269385990581 : Rat) / 716669961350000000000)
theorem q11EdgeS002G001082F04U_exact : q11EdgeS002G001082X + frequencyEdge 4 = q11EdgeS002G001082F04U := by
  have hBridge1 : q11EdgeS002G001082X = N3.frac (12029057832680844688081) (5019588331019675845000) := rfl
  have hBridge2 : frequencyEdge 4 = N3.frac (9) (2) := by simp only [frequencyEdge, frequencyEdge2Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (5019588331019675845000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (5019588331019675845000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((12029057832680844688081 : Int) * 2 + (9 : Int) * 5019588331019675845000) * (5019588331019675845000 : Int) = (34617205322269385990581 : Int) * 5019588331019675845000 * 2 := rfl
  have hBridge7 : (q11EdgeS002G001082X + frequencyEdge 4) = N3.frac (34617205322269385990581) (5019588331019675845000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge2).trans (N3.add hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS002G001082F04U = N3.frac (34617205322269385990581) (5019588331019675845000) := rfl
  have hInt9 : (5019588331019675845000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (5019588331019675845000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (34617205322269385990581 : Int) * 5019588331019675845000 = (34617205322269385990581 : Int) * 5019588331019675845000 := rfl
  have hBridge12 : (q11EdgeS002G001082X + frequencyEdge 4) = q11EdgeS002G001082F04U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS002G001082F04LogArgument_exact : q11EdgeS002G001082F04U ^ 2 + q11EdgeS002G001082Y ^ 2 = q11EdgeS002G001082F04LogArgument := by
  have hBridge1 : q11EdgeS002G001082F04U = N3.frac (34617205322269385990581) (5019588331019675845000) := rfl
  have hInt2 : (5019588331019675845000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (5019588331019675845000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (25196267012908894844929516528876464025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (34617205322269385990581 : Int) * (34617205322269385990581 : Int) * (25196267012908894844929516528876464025000000 : Int) = (1198350904324155903977698238956085306620717561 : Int) * 5019588331019675845000 * 5019588331019675845000 := rfl
  have hBridge6 : (q11EdgeS002G001082F04U * q11EdgeS002G001082F04U) = N3.frac (1198350904324155903977698238956085306620717561) (25196267012908894844929516528876464025000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G001082F04U ^ 2) = (q11EdgeS002G001082F04U * q11EdgeS002G001082F04U) := pow_two q11EdgeS002G001082F04U
  have hBridge8 : (q11EdgeS002G001082F04U ^ 2) = N3.frac (1198350904324155903977698238956085306620717561) (25196267012908894844929516528876464025000000) := hBridge7.trans hBridge6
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
  have hInt20 : ((1198350904324155903977698238956085306620717561 : Int) * 1007850680516355793797180661155058561 + (20544633340056419752900000000000000 : Int) * 25196267012908894844929516528876464025000000) * (25196267012908894844929516528876464025000000 : Int) = (1198864520157657314471520738956085306620717561 : Int) * 25196267012908894844929516528876464025000000 * 1007850680516355793797180661155058561 := rfl
  have hBridge21 : ((q11EdgeS002G001082F04U ^ 2) + (q11EdgeS002G001082Y ^ 2)) = N3.frac (1198864520157657314471520738956085306620717561) (25196267012908894844929516528876464025000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS002G001082F04LogArgument = N3.frac (1198864520157657314471520738956085306620717561) (25196267012908894844929516528876464025000000) := rfl
  have hInt23 : (25196267012908894844929516528876464025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (25196267012908894844929516528876464025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1198864520157657314471520738956085306620717561 : Int) * 25196267012908894844929516528876464025000000 = (1198864520157657314471520738956085306620717561 : Int) * 25196267012908894844929516528876464025000000 := rfl
  have hBridge26 : ((q11EdgeS002G001082F04U ^ 2) + (q11EdgeS002G001082Y ^ 2)) = q11EdgeS002G001082F04LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS002G001082F04AtanArgument_exact : q11EdgeS002G001082F04U / q11EdgeS002G001082Y = q11EdgeS002G001082F04AtanArgument := by
  have hBridge1 : q11EdgeS002G001082F04U = N3.frac (34617205322269385990581) (5019588331019675845000) := rfl
  have hBridge2 : q11EdgeS002G001082Y = N3.frac (143333992270000000) (1003917666203935169) := rfl
  have hInt3 : (5019588331019675845000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1003917666203935169 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (716669961350000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (143333992270000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (34617205322269385990581 : Int) * 1003917666203935169 * (716669961350000000000 : Int) = (34617205322269385990581 : Int) * 5019588331019675845000 * (143333992270000000 : Int) := rfl
  have hBridge8 : (q11EdgeS002G001082F04U / q11EdgeS002G001082Y) = N3.frac (34617205322269385990581) (716669961350000000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS002G001082F04AtanArgument = N3.frac (34617205322269385990581) (716669961350000000000) := rfl
  have hInt10 : (716669961350000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (716669961350000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (34617205322269385990581 : Int) * 716669961350000000000 = (34617205322269385990581 : Int) * 716669961350000000000 := rfl
  have hBridge13 : (q11EdgeS002G001082F04U / q11EdgeS002G001082Y) = q11EdgeS002G001082F04AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS002G001082F04LogK : Int := 6
def q11EdgeS002G001082F04LogDown : Rat := ((817435996177 : Rat) / 1099511627776)
def q11EdgeS002G001082F04LogUp : Rat := ((408717998089 : Rat) / 549755813888)
def q11EdgeS002G001082F04LogY : Rat := ((-282075631599 : Rat) / 1916947623953)
theorem q11EdgeS002G001082F04LogK_exact : logRed q11EdgeS002G001082F04LogArgument = q11EdgeS002G001082F04LogK := by
  have hBridge1 : q11EdgeS002G001082F04LogArgument = N3.frac (1198864520157657314471520738956085306620717561) (25196267012908894844929516528876464025000000) := rfl
  have hInt2 : (25196267012908894844929516528876464025000000 : Nat) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.natNe0 _ rfl
  have hInt3 : (-11505171184518402307879547146917514751219959 : Int) * 1198864520157657314471520738956085306620717561 + (547427979088833674776472793412238800482506109 : Int) * 25196267012908894844929516528876464025000000 = 1 := rfl
  have hBridge4 : q11EdgeS002G001082F04LogArgument.num = (1198864520157657314471520738956085306620717561 : Int) ∧ q11EdgeS002G001082F04LogArgument.den = (25196267012908894844929516528876464025000000 : Nat) := N3.canonical hInt2 (-11505171184518402307879547146917514751219959) (547427979088833674776472793412238800482506109) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 149 ≤ 1198864520157657314471520738956085306620717561 := Nat.le_of_ble_eq_true rfl
  have hInt6 : (1198864520157657314471520738956085306620717561 : Nat) < 2 ^ (149 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge7 : Nat.log2 1198864520157657314471520738956085306620717561 = 149 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 144 ≤ 25196267012908894844929516528876464025000000 := Nat.le_of_ble_eq_true rfl
  have hInt9 : (25196267012908894844929516528876464025000000 : Nat) < 2 ^ (144 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge10 : Nat.log2 25196267012908894844929516528876464025000000 = 144 := N3.log2 hInt8 hInt9
  have hBridge11 : (32 : Rat) = N3.frac (32) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (32 : Int)
  have hInt12 : 0 ≤ (5 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 5 rfl
  have hInt13 : ((2 : Int) ^ 5) = 32 := rfl
  have hBridge14 : pow2z (5 : Int) = (32 : Rat) := by rw [root129_pow2z_nonneg _ hInt12]; exact_mod_cast hInt13
  have hBridge15 : pow2z (5 : Int) = (32 : Rat) := hBridge14
  have hBridge16 : pow2z (5 : Int) = N3.frac (32) (1) := hBridge15.trans hBridge11
  have hInt17 : (25196267012908894844929516528876464025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (806280544413084635037744528924046848800000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (32 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1198864520157657314471520738956085306620717561 : Int) * 1 * (806280544413084635037744528924046848800000000 : Int) = (1198864520157657314471520738956085306620717561 : Int) * 25196267012908894844929516528876464025000000 * (32 : Int) := rfl
  have hBridge22 : (q11EdgeS002G001082F04LogArgument / pow2z (5 : Int)) = N3.frac (1198864520157657314471520738956085306620717561) (806280544413084635037744528924046848800000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt40 : 0 < (806280544413084635037744528924046848800000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 806280544413084635037744528924046848799999999 rfl
  have hInt41 : (4 : Int) * 806280544413084635037744528924046848800000000 < (1198864520157657314471520738956085306620717561 : Int) * 3 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 371471382820633403263584101172068524662152682 rfl
  have hBridge42 : ((4 : Rat) / (3 : Rat)) < (q11EdgeS002G001082F04LogArgument / pow2z (5 : Int)) := by simpa only [hBridge30, hBridge22] using N3.lt hInt39 hInt40 hInt41
  have hInt43 : (149 : Int) - 144 = 5 := rfl
  have he : (Nat.log2 q11EdgeS002G001082F04LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS002G001082F04LogArgument.den : Int) = 5 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 1198864520157657314471520738956085306620717561 : Int) - (Nat.log2 25196267012908894844929516528876464025000000 : Int)) = 5
    rw [hBridge7, hBridge10]
    exact hInt43
  exact root129_logRed_upper q11EdgeS002G001082F04LogArgument (5) he hBridge42
theorem q11EdgeS002G001082F04LogDown_exact : rdn (q11EdgeS002G001082F04LogArgument / pow2z q11EdgeS002G001082F04LogK) = q11EdgeS002G001082F04LogDown := by
  have hBridge1 : (64 : Rat) = N3.frac (64) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (64 : Int)
  have hInt2 : 0 ≤ (6 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 6 rfl
  have hInt3 : ((2 : Int) ^ 6) = 64 := rfl
  have hBridge4 : pow2z (6 : Int) = (64 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (6 : Int) = (64 : Rat) := hBridge4
  have hBridge6 : pow2z (6 : Int) = N3.frac (64) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS002G001082F04LogK = pow2z (6 : Int) := by simp only [q11EdgeS002G001082F04LogK]
  have hBridge8 : pow2z q11EdgeS002G001082F04LogK = N3.frac (64) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G001082F04LogArgument = N3.frac (1198864520157657314471520738956085306620717561) (25196267012908894844929516528876464025000000) := rfl
  have hInt10 : (25196267012908894844929516528876464025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1612561088826169270075489057848093697600000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (64 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1198864520157657314471520738956085306620717561 : Int) * 1 * (1612561088826169270075489057848093697600000000 : Int) = (1198864520157657314471520738956085306620717561 : Int) * 25196267012908894844929516528876464025000000 * (64 : Int) := rfl
  have hBridge15 : (q11EdgeS002G001082F04LogArgument / pow2z q11EdgeS002G001082F04LogK) = N3.frac (1198864520157657314471520738956085306620717561) (1612561088826169270075489057848093697600000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (1612561088826169270075489057848093697600000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : (817435996177 : Int) * 1612561088826169270075489057848093697600000000 ≤ (1198864520157657314471520738956085306620717561 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 551497114392134891228078825169841265058574336 rfl
  have hInt18 : (1198864520157657314471520738956085306620717561 : Int) * 1099511627776 < ((817435996177 : Int)+1) * 1612561088826169270075489057848093697600000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1061063974434034378847410232678252432541425663 rfl
  have hBridge19 : (rdn (q11EdgeS002G001082F04LogArgument / pow2z q11EdgeS002G001082F04LogK)) = N3.frac (817435996177) 1099511627776 := root129_rdn_cert (817435996177 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS002G001082F04LogDown = N3.frac (817435996177) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (817435996177 : Int) * 1099511627776 = (817435996177 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn (q11EdgeS002G001082F04LogArgument / pow2z q11EdgeS002G001082F04LogK)) = q11EdgeS002G001082F04LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS002G001082F04LogUp_exact : rup (q11EdgeS002G001082F04LogArgument / pow2z q11EdgeS002G001082F04LogK) = q11EdgeS002G001082F04LogUp := by
  have hBridge1 : (64 : Rat) = N3.frac (64) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (64 : Int)
  have hInt2 : 0 ≤ (6 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 6 rfl
  have hInt3 : ((2 : Int) ^ 6) = 64 := rfl
  have hBridge4 : pow2z (6 : Int) = (64 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (6 : Int) = (64 : Rat) := hBridge4
  have hBridge6 : pow2z (6 : Int) = N3.frac (64) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS002G001082F04LogK = pow2z (6 : Int) := by simp only [q11EdgeS002G001082F04LogK]
  have hBridge8 : pow2z q11EdgeS002G001082F04LogK = N3.frac (64) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G001082F04LogArgument = N3.frac (1198864520157657314471520738956085306620717561) (25196267012908894844929516528876464025000000) := rfl
  have hInt10 : (25196267012908894844929516528876464025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1612561088826169270075489057848093697600000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (64 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1198864520157657314471520738956085306620717561 : Int) * 1 * (1612561088826169270075489057848093697600000000 : Int) = (1198864520157657314471520738956085306620717561 : Int) * 25196267012908894844929516528876464025000000 * (64 : Int) := rfl
  have hBridge15 : (q11EdgeS002G001082F04LogArgument / pow2z q11EdgeS002G001082F04LogK) = N3.frac (1198864520157657314471520738956085306620717561) (1612561088826169270075489057848093697600000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (1612561088826169270075489057848093697600000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : ((817435996178 : Int)-1) * 1612561088826169270075489057848093697600000000 < (1198864520157657314471520738956085306620717561 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 551497114392134891228078825169841265058574335 rfl
  have hInt18 : (1198864520157657314471520738956085306620717561 : Int) * 1099511627776 ≤ (817435996178 : Int) * 1612561088826169270075489057848093697600000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1061063974434034378847410232678252432541425664 rfl
  have hBridge19 : (rup (q11EdgeS002G001082F04LogArgument / pow2z q11EdgeS002G001082F04LogK)) = N3.frac (817435996178) 1099511627776 := root129_rup_cert (817435996178 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS002G001082F04LogUp = N3.frac (408717998089) (549755813888) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (817435996178 : Int) * 549755813888 = (408717998089 : Int) * 1099511627776 := rfl
  have hBridge24 : (rup (q11EdgeS002G001082F04LogArgument / pow2z q11EdgeS002G001082F04LogK)) = q11EdgeS002G001082F04LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS002G001082F04LogY_exact : logCoordinate q11EdgeS002G001082F04LogDown = q11EdgeS002G001082F04LogY := by
  have hBridge1 : q11EdgeS002G001082F04LogDown = N3.frac (817435996177) (1099511627776) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((817435996177 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (-282075631599 : Int) * 1099511627776 * 1 := rfl
  have hBridge7 : (q11EdgeS002G001082F04LogDown - (1 : Rat)) = N3.frac (-282075631599) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : ((817435996177 : Int) * 1 + (1 : Int) * 1099511627776) * (1099511627776 : Int) = (1916947623953 : Int) * 1099511627776 * 1 := rfl
  have hBridge13 : (q11EdgeS002G001082F04LogDown + (1 : Rat)) = N3.frac (1916947623953) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1916947623953 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1916947623953 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (-282075631599 : Int) * 1099511627776 * (1916947623953 : Int) = (-282075631599 : Int) * 1099511627776 * (1916947623953 : Int) := rfl
  have hBridge19 : ((q11EdgeS002G001082F04LogDown - (1 : Rat)) / (q11EdgeS002G001082F04LogDown + (1 : Rat))) = N3.frac (-282075631599) (1916947623953) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS002G001082F04LogDown = ((q11EdgeS002G001082F04LogDown - (1 : Rat)) / (q11EdgeS002G001082F04LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS002G001082F04LogDown = N3.frac (-282075631599) (1916947623953) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS002G001082F04LogY = N3.frac (-282075631599) (1916947623953) := rfl
  have hInt23 : (1916947623953 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1916947623953 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (-282075631599 : Int) * 1916947623953 = (-282075631599 : Int) * 1916947623953 := rfl
  have hBridge26 : logCoordinate q11EdgeS002G001082F04LogDown = q11EdgeS002G001082F04LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS002G001082F04LogH0 : Rat := ((259852886606173576538772685129142231723323029117186358220692989498876243234099203867121961501044464269356539789887685916873868 : Rat) / 257966433409201604812911304654090122125330449425767973926084748433138538260396337223380585901871171106444586682067010903768865)
def q11EdgeS002G001082F04LogH1 : Rat := ((71127271809430583827558799045329477554052480618635024533625330891045136016376553892608700086965803809 : Rat) / 210602712280795808193478607391149246940925824985313307911742575684306882803532946518563025743067453955)
def q11EdgeS002G001082F04LogH2 : Rat := ((3880887184080309255873316904029422385068514068307461899519902114228866394208 : Rat) / 19103907707795763359109062789903724987212254571506808036846197847198517821665)
def q11EdgeS002G001082F04LogH3 : Rat := ((151082478651648259310398801749128703024401810185975 : Rat) / 1039756665302713258860534226142518322363440885719437)
def q11EdgeS002G001082F04LogH4 : Rat := ((41137670080247348198479508 : Rat) / 363794131104926177635274691)
def q11EdgeS002G001082F04LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS002G001082F04LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS002G001082F04LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS002G001082F04LogP1 : Rat := ((79566661941974767296801 : Rat) / 3674688192979052299346209)
def q11EdgeS002G001082F04LogP2 : Rat := ((6330853692588495847433365326784394728824833601 : Rat) / 13503333315619652712474470469383354835888842671681)
def q11EdgeS002G001082F04LogP3 : Rat := ((503724895562291495458780008625878163216271809787912216025685404610401 : Rat) / 49620539500768216517166396856892792174577284601316384511288825577139007329)
def q11EdgeS002G001082F04LogP4 : Rat := ((40079708476961393081246706568561858513212707079456166544664096405394422092883661525338627201 : Rat) / 182340010632723643457557235836492854494308073580357842347829069856542755674054499150271017959365761)
def q11EdgeS002G001082F04LogP5 : Rat := ((3189008615119287539292632830280631571196289439409623209008847159072163545315181580286570755735027439143867058884001 : Rat) / 670042684179744428085483908192441875650208959547449282924895450475684514962068408372417106238626418458297627745628599750049)
def q11EdgeS002G001082F04LogP6 : Rat := ((253738770409241474334905599211610363161013711833975916924009429676824593009299228396045181240308223149209073102353077127232008946597380801 : Rat) / 2462197940347298886069805403237496551644517637132223854685291948407001874163364805128404312046678591852017728625973936897631842911030630703515714241)
theorem q11EdgeS002G001082F04LogH6_exact : hsum (q11EdgeS002G001082F04LogY ^ 2) 6 0 = q11EdgeS002G001082F04LogH6 := by
  have hBridge1 : q11EdgeS002G001082F04LogY = N3.frac (-282075631599) (1916947623953) := rfl
  have hInt2 : (1916947623953 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1916947623953 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3674688192979052299346209 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-282075631599 : Int) * (-282075631599 : Int) * (3674688192979052299346209 : Int) = (79566661941974767296801 : Int) * 1916947623953 * 1916947623953 := rfl
  have hBridge6 : (q11EdgeS002G001082F04LogY * q11EdgeS002G001082F04LogY) = N3.frac (79566661941974767296801) (3674688192979052299346209) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G001082F04LogY ^ 2) = (q11EdgeS002G001082F04LogY * q11EdgeS002G001082F04LogY) := pow_two q11EdgeS002G001082F04LogY
  have hBridge8 : (q11EdgeS002G001082F04LogY ^ 2) = N3.frac (79566661941974767296801) (3674688192979052299346209) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G001082F04LogH6 = N3.frac (0) (1) := rfl
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge14 : (0 : Rat) = q11EdgeS002G001082F04LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS002G001082F04LogH5_exact : hsum (q11EdgeS002G001082F04LogY ^ 2) 5 1 = q11EdgeS002G001082F04LogH5 := by
  have hBridge1 : q11EdgeS002G001082F04LogY = N3.frac (-282075631599) (1916947623953) := rfl
  have hInt2 : (1916947623953 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1916947623953 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3674688192979052299346209 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-282075631599 : Int) * (-282075631599 : Int) * (3674688192979052299346209 : Int) = (79566661941974767296801 : Int) * 1916947623953 * 1916947623953 := rfl
  have hBridge6 : (q11EdgeS002G001082F04LogY * q11EdgeS002G001082F04LogY) = N3.frac (79566661941974767296801) (3674688192979052299346209) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G001082F04LogY ^ 2) = (q11EdgeS002G001082F04LogY * q11EdgeS002G001082F04LogY) := pow_two q11EdgeS002G001082F04LogY
  have hBridge8 : (q11EdgeS002G001082F04LogY ^ 2) = N3.frac (79566661941974767296801) (3674688192979052299346209) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G001082F04LogH5 = N3.frac (1) (11) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G001082F04LogH6 = N3.frac (0) (1) := rfl
  have hInt19 : (3674688192979052299346209 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (79566661941974767296801 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 3674688192979052299346209 * 1 := rfl
  have hBridge23 : ((q11EdgeS002G001082F04LogY ^ 2) * q11EdgeS002G001082F04LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS002G001082F04LogY ^ 2) * q11EdgeS002G001082F04LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS002G001082F04LogY ^ 2) * q11EdgeS002G001082F04LogH6)) = q11EdgeS002G001082F04LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G001082F04LogY ^ 2) 5 0 q11EdgeS002G001082F04LogH6 q11EdgeS002G001082F04LogH5 q11EdgeS002G001082F04LogH6_exact hBridge32
theorem q11EdgeS002G001082F04LogH4_exact : hsum (q11EdgeS002G001082F04LogY ^ 2) 4 2 = q11EdgeS002G001082F04LogH4 := by
  have hBridge1 : q11EdgeS002G001082F04LogY = N3.frac (-282075631599) (1916947623953) := rfl
  have hInt2 : (1916947623953 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1916947623953 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3674688192979052299346209 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-282075631599 : Int) * (-282075631599 : Int) * (3674688192979052299346209 : Int) = (79566661941974767296801 : Int) * 1916947623953 * 1916947623953 := rfl
  have hBridge6 : (q11EdgeS002G001082F04LogY * q11EdgeS002G001082F04LogY) = N3.frac (79566661941974767296801) (3674688192979052299346209) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G001082F04LogY ^ 2) = (q11EdgeS002G001082F04LogY * q11EdgeS002G001082F04LogY) := pow_two q11EdgeS002G001082F04LogY
  have hBridge8 : (q11EdgeS002G001082F04LogY ^ 2) = N3.frac (79566661941974767296801) (3674688192979052299346209) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G001082F04LogH4 = N3.frac (41137670080247348198479508) (363794131104926177635274691) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G001082F04LogH5 = N3.frac (1) (11) := rfl
  have hInt19 : (3674688192979052299346209 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (40421570122769575292808299 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (79566661941974767296801 : Int) * (1 : Int) * (40421570122769575292808299 : Int) = (79566661941974767296801 : Int) * 3674688192979052299346209 * 11 := rfl
  have hBridge23 : ((q11EdgeS002G001082F04LogY ^ 2) * q11EdgeS002G001082F04LogH5) = N3.frac (79566661941974767296801) (40421570122769575292808299) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (40421570122769575292808299 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (363794131104926177635274691 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 40421570122769575292808299 + (79566661941974767296801 : Int) * 9) * (363794131104926177635274691 : Int) = (41137670080247348198479508 : Int) * 9 * 40421570122769575292808299 := rfl
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS002G001082F04LogY ^ 2) * q11EdgeS002G001082F04LogH5)) = N3.frac (41137670080247348198479508) (363794131104926177635274691) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (363794131104926177635274691 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (363794131104926177635274691 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (41137670080247348198479508 : Int) * 363794131104926177635274691 = (41137670080247348198479508 : Int) * 363794131104926177635274691 := rfl
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS002G001082F04LogY ^ 2) * q11EdgeS002G001082F04LogH5)) = q11EdgeS002G001082F04LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G001082F04LogY ^ 2) 4 1 q11EdgeS002G001082F04LogH5 q11EdgeS002G001082F04LogH4 q11EdgeS002G001082F04LogH5_exact hBridge32
theorem q11EdgeS002G001082F04LogH3_exact : hsum (q11EdgeS002G001082F04LogY ^ 2) 3 3 = q11EdgeS002G001082F04LogH3 := by
  have hBridge1 : q11EdgeS002G001082F04LogY = N3.frac (-282075631599) (1916947623953) := rfl
  have hInt2 : (1916947623953 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1916947623953 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3674688192979052299346209 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-282075631599 : Int) * (-282075631599 : Int) * (3674688192979052299346209 : Int) = (79566661941974767296801 : Int) * 1916947623953 * 1916947623953 := rfl
  have hBridge6 : (q11EdgeS002G001082F04LogY * q11EdgeS002G001082F04LogY) = N3.frac (79566661941974767296801) (3674688192979052299346209) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G001082F04LogY ^ 2) = (q11EdgeS002G001082F04LogY * q11EdgeS002G001082F04LogY) := pow_two q11EdgeS002G001082F04LogY
  have hBridge8 : (q11EdgeS002G001082F04LogY ^ 2) = N3.frac (79566661941974767296801) (3674688192979052299346209) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G001082F04LogH3 = N3.frac (151082478651648259310398801749128703024401810185975) (1039756665302713258860534226142518322363440885719437) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G001082F04LogH4 = N3.frac (41137670080247348198479508) (363794131104926177635274691) := rfl
  have hInt19 : (3674688192979052299346209 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (363794131104926177635274691 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (148536666471816179837219175163216903194777269388491 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (79566661941974767296801 : Int) * (41137670080247348198479508 : Int) * (148536666471816179837219175163216903194777269388491 : Int) = (363687454261725639025660940844542832803505828212 : Int) * 3674688192979052299346209 * 363794131104926177635274691 := rfl
  have hBridge23 : ((q11EdgeS002G001082F04LogY ^ 2) * q11EdgeS002G001082F04LogH4) = N3.frac (363687454261725639025660940844542832803505828212) (148536666471816179837219175163216903194777269388491) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (148536666471816179837219175163216903194777269388491 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1039756665302713258860534226142518322363440885719437 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 148536666471816179837219175163216903194777269388491 + (363687454261725639025660940844542832803505828212 : Int) * 7) * (1039756665302713258860534226142518322363440885719437 : Int) = (151082478651648259310398801749128703024401810185975 : Int) * 7 * 148536666471816179837219175163216903194777269388491 := rfl
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS002G001082F04LogY ^ 2) * q11EdgeS002G001082F04LogH4)) = N3.frac (151082478651648259310398801749128703024401810185975) (1039756665302713258860534226142518322363440885719437) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (1039756665302713258860534226142518322363440885719437 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (1039756665302713258860534226142518322363440885719437 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (151082478651648259310398801749128703024401810185975 : Int) * 1039756665302713258860534226142518322363440885719437 = (151082478651648259310398801749128703024401810185975 : Int) * 1039756665302713258860534226142518322363440885719437 := rfl
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS002G001082F04LogY ^ 2) * q11EdgeS002G001082F04LogH4)) = q11EdgeS002G001082F04LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G001082F04LogY ^ 2) 3 2 q11EdgeS002G001082F04LogH4 q11EdgeS002G001082F04LogH3 q11EdgeS002G001082F04LogH4_exact hBridge32
theorem q11EdgeS002G001082F04LogH2_exact : hsum (q11EdgeS002G001082F04LogY ^ 2) 2 4 = q11EdgeS002G001082F04LogH2 := by
  have hBridge1 : q11EdgeS002G001082F04LogY = N3.frac (-282075631599) (1916947623953) := rfl
  have hInt2 : (1916947623953 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1916947623953 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3674688192979052299346209 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-282075631599 : Int) * (-282075631599 : Int) * (3674688192979052299346209 : Int) = (79566661941974767296801 : Int) * 1916947623953 * 1916947623953 := rfl
  have hBridge6 : (q11EdgeS002G001082F04LogY * q11EdgeS002G001082F04LogY) = N3.frac (79566661941974767296801) (3674688192979052299346209) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G001082F04LogY ^ 2) = (q11EdgeS002G001082F04LogY * q11EdgeS002G001082F04LogY) := pow_two q11EdgeS002G001082F04LogY
  have hBridge8 : (q11EdgeS002G001082F04LogY ^ 2) = N3.frac (79566661941974767296801) (3674688192979052299346209) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G001082F04LogH2 = N3.frac (3880887184080309255873316904029422385068514068307461899519902114228866394208) (19103907707795763359109062789903724987212254571506808036846197847198517821665) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G001082F04LogH3 = N3.frac (151082478651648259310398801749128703024401810185975) (1039756665302713258860534226142518322363440885719437) := rfl
  have hInt19 : (3674688192979052299346209 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1039756665302713258860534226142518322363440885719437 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (3820781541559152671821812557980744997442450914301361607369239569439703564333 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (79566661941974767296801 : Int) * (151082478651648259310398801749128703024401810185975 : Int) * (3820781541559152671821812557980744997442450914301361607369239569439703564333 : Int) = (12021128504231316810300869209735477525212630801220058430132508957832565975 : Int) * 3674688192979052299346209 * 1039756665302713258860534226142518322363440885719437 := rfl
  have hBridge23 : ((q11EdgeS002G001082F04LogY ^ 2) * q11EdgeS002G001082F04LogH3) = N3.frac (12021128504231316810300869209735477525212630801220058430132508957832565975) (3820781541559152671821812557980744997442450914301361607369239569439703564333) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (3820781541559152671821812557980744997442450914301361607369239569439703564333 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (19103907707795763359109062789903724987212254571506808036846197847198517821665 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 3820781541559152671821812557980744997442450914301361607369239569439703564333 + (12021128504231316810300869209735477525212630801220058430132508957832565975 : Int) * 5) * (19103907707795763359109062789903724987212254571506808036846197847198517821665 : Int) = (3880887184080309255873316904029422385068514068307461899519902114228866394208 : Int) * 5 * 3820781541559152671821812557980744997442450914301361607369239569439703564333 := rfl
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS002G001082F04LogY ^ 2) * q11EdgeS002G001082F04LogH3)) = N3.frac (3880887184080309255873316904029422385068514068307461899519902114228866394208) (19103907707795763359109062789903724987212254571506808036846197847198517821665) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (19103907707795763359109062789903724987212254571506808036846197847198517821665 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (19103907707795763359109062789903724987212254571506808036846197847198517821665 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (3880887184080309255873316904029422385068514068307461899519902114228866394208 : Int) * 19103907707795763359109062789903724987212254571506808036846197847198517821665 = (3880887184080309255873316904029422385068514068307461899519902114228866394208 : Int) * 19103907707795763359109062789903724987212254571506808036846197847198517821665 := rfl
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS002G001082F04LogY ^ 2) * q11EdgeS002G001082F04LogH3)) = q11EdgeS002G001082F04LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G001082F04LogY ^ 2) 2 3 q11EdgeS002G001082F04LogH3 q11EdgeS002G001082F04LogH2 q11EdgeS002G001082F04LogH3_exact hBridge32
theorem q11EdgeS002G001082F04LogH1_exact : hsum (q11EdgeS002G001082F04LogY ^ 2) 1 5 = q11EdgeS002G001082F04LogH1 := by
  have hBridge1 : q11EdgeS002G001082F04LogY = N3.frac (-282075631599) (1916947623953) := rfl
  have hInt2 : (1916947623953 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1916947623953 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3674688192979052299346209 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-282075631599 : Int) * (-282075631599 : Int) * (3674688192979052299346209 : Int) = (79566661941974767296801 : Int) * 1916947623953 * 1916947623953 := rfl
  have hBridge6 : (q11EdgeS002G001082F04LogY * q11EdgeS002G001082F04LogY) = N3.frac (79566661941974767296801) (3674688192979052299346209) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G001082F04LogY ^ 2) = (q11EdgeS002G001082F04LogY * q11EdgeS002G001082F04LogY) := pow_two q11EdgeS002G001082F04LogY
  have hBridge8 : (q11EdgeS002G001082F04LogY ^ 2) = N3.frac (79566661941974767296801) (3674688192979052299346209) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G001082F04LogH1 = N3.frac (71127271809430583827558799045329477554052480618635024533625330891045136016376553892608700086965803809) (210602712280795808193478607391149246940925824985313307911742575684306882803532946518563025743067453955) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G001082F04LogH2 = N3.frac (3880887184080309255873316904029422385068514068307461899519902114228866394208) (19103907707795763359109062789903724987212254571506808036846197847198517821665) := rfl
  have hInt19 : (3674688192979052299346209 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (19103907707795763359109062789903724987212254571506808036846197847198517821665 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (70200904093598602731159535797049748980308608328437769303914191894768960934510982172854341914355817985 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (79566661941974767296801 : Int) * (3880887184080309255873316904029422385068514068307461899519902114228866394208 : Int) * (70200904093598602731159535797049748980308608328437769303914191894768960934510982172854341914355817985 : Int) = (308789238610660365466421082759909524581290763399085076570379665425391693955190573251452724203328608 : Int) * 3674688192979052299346209 * 19103907707795763359109062789903724987212254571506808036846197847198517821665 := rfl
  have hBridge23 : ((q11EdgeS002G001082F04LogY ^ 2) * q11EdgeS002G001082F04LogH2) = N3.frac (308789238610660365466421082759909524581290763399085076570379665425391693955190573251452724203328608) (70200904093598602731159535797049748980308608328437769303914191894768960934510982172854341914355817985) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (70200904093598602731159535797049748980308608328437769303914191894768960934510982172854341914355817985 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (210602712280795808193478607391149246940925824985313307911742575684306882803532946518563025743067453955 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 70200904093598602731159535797049748980308608328437769303914191894768960934510982172854341914355817985 + (308789238610660365466421082759909524581290763399085076570379665425391693955190573251452724203328608 : Int) * 3) * (210602712280795808193478607391149246940925824985313307911742575684306882803532946518563025743067453955 : Int) = (71127271809430583827558799045329477554052480618635024533625330891045136016376553892608700086965803809 : Int) * 3 * 70200904093598602731159535797049748980308608328437769303914191894768960934510982172854341914355817985 := rfl
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS002G001082F04LogY ^ 2) * q11EdgeS002G001082F04LogH2)) = N3.frac (71127271809430583827558799045329477554052480618635024533625330891045136016376553892608700086965803809) (210602712280795808193478607391149246940925824985313307911742575684306882803532946518563025743067453955) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (210602712280795808193478607391149246940925824985313307911742575684306882803532946518563025743067453955 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (210602712280795808193478607391149246940925824985313307911742575684306882803532946518563025743067453955 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (71127271809430583827558799045329477554052480618635024533625330891045136016376553892608700086965803809 : Int) * 210602712280795808193478607391149246940925824985313307911742575684306882803532946518563025743067453955 = (71127271809430583827558799045329477554052480618635024533625330891045136016376553892608700086965803809 : Int) * 210602712280795808193478607391149246940925824985313307911742575684306882803532946518563025743067453955 := rfl
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS002G001082F04LogY ^ 2) * q11EdgeS002G001082F04LogH2)) = q11EdgeS002G001082F04LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G001082F04LogY ^ 2) 1 4 q11EdgeS002G001082F04LogH2 q11EdgeS002G001082F04LogH1 q11EdgeS002G001082F04LogH2_exact hBridge32
theorem q11EdgeS002G001082F04LogH0_exact : hsum (q11EdgeS002G001082F04LogY ^ 2) 0 6 = q11EdgeS002G001082F04LogH0 := by
  have hBridge1 : q11EdgeS002G001082F04LogY = N3.frac (-282075631599) (1916947623953) := rfl
  have hInt2 : (1916947623953 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1916947623953 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3674688192979052299346209 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-282075631599 : Int) * (-282075631599 : Int) * (3674688192979052299346209 : Int) = (79566661941974767296801 : Int) * 1916947623953 * 1916947623953 := rfl
  have hBridge6 : (q11EdgeS002G001082F04LogY * q11EdgeS002G001082F04LogY) = N3.frac (79566661941974767296801) (3674688192979052299346209) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G001082F04LogY ^ 2) = (q11EdgeS002G001082F04LogY * q11EdgeS002G001082F04LogY) := pow_two q11EdgeS002G001082F04LogY
  have hBridge8 : (q11EdgeS002G001082F04LogY ^ 2) = N3.frac (79566661941974767296801) (3674688192979052299346209) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G001082F04LogH0 = N3.frac (259852886606173576538772685129142231723323029117186358220692989498876243234099203867121961501044464269356539789887685916873868) (257966433409201604812911304654090122125330449425767973926084748433138538260396337223380585901871171106444586682067010903768865) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G001082F04LogH1 = N3.frac (71127271809430583827558799045329477554052480618635024533625330891045136016376553892608700086965803809) (210602712280795808193478607391149246940925824985313307911742575684306882803532946518563025743067453955) := rfl
  have hInt19 : (3674688192979052299346209 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (210602712280795808193478607391149246940925824985313307911742575684306882803532946518563025743067453955 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (257966433409201604812911304654090122125330449425767973926084748433138538260396337223380585901871171106444586682067010903768865 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (79566661941974767296801 : Int) * (71127271809430583827558799045329477554052480618635024533625330891045136016376553892608700086965803809 : Int) * (257966433409201604812911304654090122125330449425767973926084748433138538260396337223380585901871171106444586682067010903768865 : Int) = (1886453196971971725861380475052109597992579691418384294608241065737704973702866643741375599173293162911953107820675013105003 : Int) * 3674688192979052299346209 * 210602712280795808193478607391149246940925824985313307911742575684306882803532946518563025743067453955 := rfl
  have hBridge23 : ((q11EdgeS002G001082F04LogY ^ 2) * q11EdgeS002G001082F04LogH1) = N3.frac (1886453196971971725861380475052109597992579691418384294608241065737704973702866643741375599173293162911953107820675013105003) (257966433409201604812911304654090122125330449425767973926084748433138538260396337223380585901871171106444586682067010903768865) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (257966433409201604812911304654090122125330449425767973926084748433138538260396337223380585901871171106444586682067010903768865 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (257966433409201604812911304654090122125330449425767973926084748433138538260396337223380585901871171106444586682067010903768865 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 257966433409201604812911304654090122125330449425767973926084748433138538260396337223380585901871171106444586682067010903768865 + (1886453196971971725861380475052109597992579691418384294608241065737704973702866643741375599173293162911953107820675013105003 : Int) * 1) * (257966433409201604812911304654090122125330449425767973926084748433138538260396337223380585901871171106444586682067010903768865 : Int) = (259852886606173576538772685129142231723323029117186358220692989498876243234099203867121961501044464269356539789887685916873868 : Int) * 1 * 257966433409201604812911304654090122125330449425767973926084748433138538260396337223380585901871171106444586682067010903768865 := rfl
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS002G001082F04LogY ^ 2) * q11EdgeS002G001082F04LogH1)) = N3.frac (259852886606173576538772685129142231723323029117186358220692989498876243234099203867121961501044464269356539789887685916873868) (257966433409201604812911304654090122125330449425767973926084748433138538260396337223380585901871171106444586682067010903768865) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (257966433409201604812911304654090122125330449425767973926084748433138538260396337223380585901871171106444586682067010903768865 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (257966433409201604812911304654090122125330449425767973926084748433138538260396337223380585901871171106444586682067010903768865 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (259852886606173576538772685129142231723323029117186358220692989498876243234099203867121961501044464269356539789887685916873868 : Int) * 257966433409201604812911304654090122125330449425767973926084748433138538260396337223380585901871171106444586682067010903768865 = (259852886606173576538772685129142231723323029117186358220692989498876243234099203867121961501044464269356539789887685916873868 : Int) * 257966433409201604812911304654090122125330449425767973926084748433138538260396337223380585901871171106444586682067010903768865 := rfl
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS002G001082F04LogY ^ 2) * q11EdgeS002G001082F04LogH1)) = q11EdgeS002G001082F04LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G001082F04LogY ^ 2) 0 5 q11EdgeS002G001082F04LogH1 q11EdgeS002G001082F04LogH0 q11EdgeS002G001082F04LogH1_exact hBridge32
theorem q11EdgeS002G001082F04LogP0_exact : (q11EdgeS002G001082F04LogY ^ 2) ^ (0 : Nat) = q11EdgeS002G001082F04LogP0 := by
  have hBridge1 : q11EdgeS002G001082F04LogP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS002G001082F04LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS002G001082F04LogP1_exact : (q11EdgeS002G001082F04LogY ^ 2) ^ (1 : Nat) = q11EdgeS002G001082F04LogP1 := by
  have hBridge1 : q11EdgeS002G001082F04LogP1 = N3.frac (79566661941974767296801) (3674688192979052299346209) := rfl
  have hBridge2 : q11EdgeS002G001082F04LogP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS002G001082F04LogY = N3.frac (-282075631599) (1916947623953) := rfl
  have hInt4 : (1916947623953 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1916947623953 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3674688192979052299346209 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-282075631599 : Int) * (-282075631599 : Int) * (3674688192979052299346209 : Int) = (79566661941974767296801 : Int) * 1916947623953 * 1916947623953 := rfl
  have hBridge8 : (q11EdgeS002G001082F04LogY * q11EdgeS002G001082F04LogY) = N3.frac (79566661941974767296801) (3674688192979052299346209) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G001082F04LogY ^ 2) = (q11EdgeS002G001082F04LogY * q11EdgeS002G001082F04LogY) := pow_two q11EdgeS002G001082F04LogY
  have hBridge10 : (q11EdgeS002G001082F04LogY ^ 2) = N3.frac (79566661941974767296801) (3674688192979052299346209) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3674688192979052299346209 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (3674688192979052299346209 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) * (79566661941974767296801 : Int) * (3674688192979052299346209 : Int) = (79566661941974767296801 : Int) * 1 * 3674688192979052299346209 := rfl
  have hBridge15 : (q11EdgeS002G001082F04LogP0 * (q11EdgeS002G001082F04LogY ^ 2)) = N3.frac (79566661941974767296801) (3674688192979052299346209) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (3674688192979052299346209 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (3674688192979052299346209 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (79566661941974767296801 : Int) * 3674688192979052299346209 = (79566661941974767296801 : Int) * 3674688192979052299346209 := rfl
  have hBridge19 : (q11EdgeS002G001082F04LogP0 * (q11EdgeS002G001082F04LogY ^ 2)) = q11EdgeS002G001082F04LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G001082F04LogY ^ 2) 0 q11EdgeS002G001082F04LogP0 q11EdgeS002G001082F04LogP1 q11EdgeS002G001082F04LogP0_exact hBridge19
theorem q11EdgeS002G001082F04LogP2_exact : (q11EdgeS002G001082F04LogY ^ 2) ^ (2 : Nat) = q11EdgeS002G001082F04LogP2 := by
  have hBridge1 : q11EdgeS002G001082F04LogP2 = N3.frac (6330853692588495847433365326784394728824833601) (13503333315619652712474470469383354835888842671681) := rfl
  have hBridge2 : q11EdgeS002G001082F04LogP1 = N3.frac (79566661941974767296801) (3674688192979052299346209) := rfl
  have hBridge3 : q11EdgeS002G001082F04LogY = N3.frac (-282075631599) (1916947623953) := rfl
  have hInt4 : (1916947623953 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1916947623953 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3674688192979052299346209 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-282075631599 : Int) * (-282075631599 : Int) * (3674688192979052299346209 : Int) = (79566661941974767296801 : Int) * 1916947623953 * 1916947623953 := rfl
  have hBridge8 : (q11EdgeS002G001082F04LogY * q11EdgeS002G001082F04LogY) = N3.frac (79566661941974767296801) (3674688192979052299346209) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G001082F04LogY ^ 2) = (q11EdgeS002G001082F04LogY * q11EdgeS002G001082F04LogY) := pow_two q11EdgeS002G001082F04LogY
  have hBridge10 : (q11EdgeS002G001082F04LogY ^ 2) = N3.frac (79566661941974767296801) (3674688192979052299346209) := hBridge9.trans hBridge8
  have hInt11 : (3674688192979052299346209 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3674688192979052299346209 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (13503333315619652712474470469383354835888842671681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (79566661941974767296801 : Int) * (79566661941974767296801 : Int) * (13503333315619652712474470469383354835888842671681 : Int) = (6330853692588495847433365326784394728824833601 : Int) * 3674688192979052299346209 * 3674688192979052299346209 := rfl
  have hBridge15 : (q11EdgeS002G001082F04LogP1 * (q11EdgeS002G001082F04LogY ^ 2)) = N3.frac (6330853692588495847433365326784394728824833601) (13503333315619652712474470469383354835888842671681) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (13503333315619652712474470469383354835888842671681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (13503333315619652712474470469383354835888842671681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (6330853692588495847433365326784394728824833601 : Int) * 13503333315619652712474470469383354835888842671681 = (6330853692588495847433365326784394728824833601 : Int) * 13503333315619652712474470469383354835888842671681 := rfl
  have hBridge19 : (q11EdgeS002G001082F04LogP1 * (q11EdgeS002G001082F04LogY ^ 2)) = q11EdgeS002G001082F04LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G001082F04LogY ^ 2) 1 q11EdgeS002G001082F04LogP1 q11EdgeS002G001082F04LogP2 q11EdgeS002G001082F04LogP1_exact hBridge19
theorem q11EdgeS002G001082F04LogP3_exact : (q11EdgeS002G001082F04LogY ^ 2) ^ (3 : Nat) = q11EdgeS002G001082F04LogP3 := by
  have hBridge1 : q11EdgeS002G001082F04LogP3 = N3.frac (503724895562291495458780008625878163216271809787912216025685404610401) (49620539500768216517166396856892792174577284601316384511288825577139007329) := rfl
  have hBridge2 : q11EdgeS002G001082F04LogP2 = N3.frac (6330853692588495847433365326784394728824833601) (13503333315619652712474470469383354835888842671681) := rfl
  have hBridge3 : q11EdgeS002G001082F04LogY = N3.frac (-282075631599) (1916947623953) := rfl
  have hInt4 : (1916947623953 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1916947623953 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3674688192979052299346209 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-282075631599 : Int) * (-282075631599 : Int) * (3674688192979052299346209 : Int) = (79566661941974767296801 : Int) * 1916947623953 * 1916947623953 := rfl
  have hBridge8 : (q11EdgeS002G001082F04LogY * q11EdgeS002G001082F04LogY) = N3.frac (79566661941974767296801) (3674688192979052299346209) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G001082F04LogY ^ 2) = (q11EdgeS002G001082F04LogY * q11EdgeS002G001082F04LogY) := pow_two q11EdgeS002G001082F04LogY
  have hBridge10 : (q11EdgeS002G001082F04LogY ^ 2) = N3.frac (79566661941974767296801) (3674688192979052299346209) := hBridge9.trans hBridge8
  have hInt11 : (13503333315619652712474470469383354835888842671681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3674688192979052299346209 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (49620539500768216517166396856892792174577284601316384511288825577139007329 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (6330853692588495847433365326784394728824833601 : Int) * (79566661941974767296801 : Int) * (49620539500768216517166396856892792174577284601316384511288825577139007329 : Int) = (503724895562291495458780008625878163216271809787912216025685404610401 : Int) * 13503333315619652712474470469383354835888842671681 * 3674688192979052299346209 := rfl
  have hBridge15 : (q11EdgeS002G001082F04LogP2 * (q11EdgeS002G001082F04LogY ^ 2)) = N3.frac (503724895562291495458780008625878163216271809787912216025685404610401) (49620539500768216517166396856892792174577284601316384511288825577139007329) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (49620539500768216517166396856892792174577284601316384511288825577139007329 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (49620539500768216517166396856892792174577284601316384511288825577139007329 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (503724895562291495458780008625878163216271809787912216025685404610401 : Int) * 49620539500768216517166396856892792174577284601316384511288825577139007329 = (503724895562291495458780008625878163216271809787912216025685404610401 : Int) * 49620539500768216517166396856892792174577284601316384511288825577139007329 := rfl
  have hBridge19 : (q11EdgeS002G001082F04LogP2 * (q11EdgeS002G001082F04LogY ^ 2)) = q11EdgeS002G001082F04LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G001082F04LogY ^ 2) 2 q11EdgeS002G001082F04LogP2 q11EdgeS002G001082F04LogP3 q11EdgeS002G001082F04LogP2_exact hBridge19
theorem q11EdgeS002G001082F04LogP4_exact : (q11EdgeS002G001082F04LogY ^ 2) ^ (4 : Nat) = q11EdgeS002G001082F04LogP4 := by
  have hBridge1 : q11EdgeS002G001082F04LogP4 = N3.frac (40079708476961393081246706568561858513212707079456166544664096405394422092883661525338627201) (182340010632723643457557235836492854494308073580357842347829069856542755674054499150271017959365761) := rfl
  have hBridge2 : q11EdgeS002G001082F04LogP3 = N3.frac (503724895562291495458780008625878163216271809787912216025685404610401) (49620539500768216517166396856892792174577284601316384511288825577139007329) := rfl
  have hBridge3 : q11EdgeS002G001082F04LogY = N3.frac (-282075631599) (1916947623953) := rfl
  have hInt4 : (1916947623953 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1916947623953 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3674688192979052299346209 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-282075631599 : Int) * (-282075631599 : Int) * (3674688192979052299346209 : Int) = (79566661941974767296801 : Int) * 1916947623953 * 1916947623953 := rfl
  have hBridge8 : (q11EdgeS002G001082F04LogY * q11EdgeS002G001082F04LogY) = N3.frac (79566661941974767296801) (3674688192979052299346209) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G001082F04LogY ^ 2) = (q11EdgeS002G001082F04LogY * q11EdgeS002G001082F04LogY) := pow_two q11EdgeS002G001082F04LogY
  have hBridge10 : (q11EdgeS002G001082F04LogY ^ 2) = N3.frac (79566661941974767296801) (3674688192979052299346209) := hBridge9.trans hBridge8
  have hInt11 : (49620539500768216517166396856892792174577284601316384511288825577139007329 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3674688192979052299346209 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (182340010632723643457557235836492854494308073580357842347829069856542755674054499150271017959365761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (503724895562291495458780008625878163216271809787912216025685404610401 : Int) * (79566661941974767296801 : Int) * (182340010632723643457557235836492854494308073580357842347829069856542755674054499150271017959365761 : Int) = (40079708476961393081246706568561858513212707079456166544664096405394422092883661525338627201 : Int) * 49620539500768216517166396856892792174577284601316384511288825577139007329 * 3674688192979052299346209 := rfl
  have hBridge15 : (q11EdgeS002G001082F04LogP3 * (q11EdgeS002G001082F04LogY ^ 2)) = N3.frac (40079708476961393081246706568561858513212707079456166544664096405394422092883661525338627201) (182340010632723643457557235836492854494308073580357842347829069856542755674054499150271017959365761) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (182340010632723643457557235836492854494308073580357842347829069856542755674054499150271017959365761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (182340010632723643457557235836492854494308073580357842347829069856542755674054499150271017959365761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (40079708476961393081246706568561858513212707079456166544664096405394422092883661525338627201 : Int) * 182340010632723643457557235836492854494308073580357842347829069856542755674054499150271017959365761 = (40079708476961393081246706568561858513212707079456166544664096405394422092883661525338627201 : Int) * 182340010632723643457557235836492854494308073580357842347829069856542755674054499150271017959365761 := rfl
  have hBridge19 : (q11EdgeS002G001082F04LogP3 * (q11EdgeS002G001082F04LogY ^ 2)) = q11EdgeS002G001082F04LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G001082F04LogY ^ 2) 3 q11EdgeS002G001082F04LogP3 q11EdgeS002G001082F04LogP4 q11EdgeS002G001082F04LogP3_exact hBridge19
theorem q11EdgeS002G001082F04LogP5_exact : (q11EdgeS002G001082F04LogY ^ 2) ^ (5 : Nat) = q11EdgeS002G001082F04LogP5 := by
  have hBridge1 : q11EdgeS002G001082F04LogP5 = N3.frac (3189008615119287539292632830280631571196289439409623209008847159072163545315181580286570755735027439143867058884001) (670042684179744428085483908192441875650208959547449282924895450475684514962068408372417106238626418458297627745628599750049) := rfl
  have hBridge2 : q11EdgeS002G001082F04LogP4 = N3.frac (40079708476961393081246706568561858513212707079456166544664096405394422092883661525338627201) (182340010632723643457557235836492854494308073580357842347829069856542755674054499150271017959365761) := rfl
  have hBridge3 : q11EdgeS002G001082F04LogY = N3.frac (-282075631599) (1916947623953) := rfl
  have hInt4 : (1916947623953 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1916947623953 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3674688192979052299346209 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-282075631599 : Int) * (-282075631599 : Int) * (3674688192979052299346209 : Int) = (79566661941974767296801 : Int) * 1916947623953 * 1916947623953 := rfl
  have hBridge8 : (q11EdgeS002G001082F04LogY * q11EdgeS002G001082F04LogY) = N3.frac (79566661941974767296801) (3674688192979052299346209) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G001082F04LogY ^ 2) = (q11EdgeS002G001082F04LogY * q11EdgeS002G001082F04LogY) := pow_two q11EdgeS002G001082F04LogY
  have hBridge10 : (q11EdgeS002G001082F04LogY ^ 2) = N3.frac (79566661941974767296801) (3674688192979052299346209) := hBridge9.trans hBridge8
  have hInt11 : (182340010632723643457557235836492854494308073580357842347829069856542755674054499150271017959365761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3674688192979052299346209 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (670042684179744428085483908192441875650208959547449282924895450475684514962068408372417106238626418458297627745628599750049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (40079708476961393081246706568561858513212707079456166544664096405394422092883661525338627201 : Int) * (79566661941974767296801 : Int) * (670042684179744428085483908192441875650208959547449282924895450475684514962068408372417106238626418458297627745628599750049 : Int) = (3189008615119287539292632830280631571196289439409623209008847159072163545315181580286570755735027439143867058884001 : Int) * 182340010632723643457557235836492854494308073580357842347829069856542755674054499150271017959365761 * 3674688192979052299346209 := rfl
  have hBridge15 : (q11EdgeS002G001082F04LogP4 * (q11EdgeS002G001082F04LogY ^ 2)) = N3.frac (3189008615119287539292632830280631571196289439409623209008847159072163545315181580286570755735027439143867058884001) (670042684179744428085483908192441875650208959547449282924895450475684514962068408372417106238626418458297627745628599750049) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (670042684179744428085483908192441875650208959547449282924895450475684514962068408372417106238626418458297627745628599750049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (670042684179744428085483908192441875650208959547449282924895450475684514962068408372417106238626418458297627745628599750049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (3189008615119287539292632830280631571196289439409623209008847159072163545315181580286570755735027439143867058884001 : Int) * 670042684179744428085483908192441875650208959547449282924895450475684514962068408372417106238626418458297627745628599750049 = (3189008615119287539292632830280631571196289439409623209008847159072163545315181580286570755735027439143867058884001 : Int) * 670042684179744428085483908192441875650208959547449282924895450475684514962068408372417106238626418458297627745628599750049 := rfl
  have hBridge19 : (q11EdgeS002G001082F04LogP4 * (q11EdgeS002G001082F04LogY ^ 2)) = q11EdgeS002G001082F04LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G001082F04LogY ^ 2) 4 q11EdgeS002G001082F04LogP4 q11EdgeS002G001082F04LogP5 q11EdgeS002G001082F04LogP4_exact hBridge19
theorem q11EdgeS002G001082F04LogP6_exact : (q11EdgeS002G001082F04LogY ^ 2) ^ (6 : Nat) = q11EdgeS002G001082F04LogP6 := by
  have hBridge1 : q11EdgeS002G001082F04LogP6 = N3.frac (253738770409241474334905599211610363161013711833975916924009429676824593009299228396045181240308223149209073102353077127232008946597380801) (2462197940347298886069805403237496551644517637132223854685291948407001874163364805128404312046678591852017728625973936897631842911030630703515714241) := rfl
  have hBridge2 : q11EdgeS002G001082F04LogP5 = N3.frac (3189008615119287539292632830280631571196289439409623209008847159072163545315181580286570755735027439143867058884001) (670042684179744428085483908192441875650208959547449282924895450475684514962068408372417106238626418458297627745628599750049) := rfl
  have hBridge3 : q11EdgeS002G001082F04LogY = N3.frac (-282075631599) (1916947623953) := rfl
  have hInt4 : (1916947623953 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1916947623953 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3674688192979052299346209 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-282075631599 : Int) * (-282075631599 : Int) * (3674688192979052299346209 : Int) = (79566661941974767296801 : Int) * 1916947623953 * 1916947623953 := rfl
  have hBridge8 : (q11EdgeS002G001082F04LogY * q11EdgeS002G001082F04LogY) = N3.frac (79566661941974767296801) (3674688192979052299346209) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G001082F04LogY ^ 2) = (q11EdgeS002G001082F04LogY * q11EdgeS002G001082F04LogY) := pow_two q11EdgeS002G001082F04LogY
  have hBridge10 : (q11EdgeS002G001082F04LogY ^ 2) = N3.frac (79566661941974767296801) (3674688192979052299346209) := hBridge9.trans hBridge8
  have hInt11 : (670042684179744428085483908192441875650208959547449282924895450475684514962068408372417106238626418458297627745628599750049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3674688192979052299346209 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2462197940347298886069805403237496551644517637132223854685291948407001874163364805128404312046678591852017728625973936897631842911030630703515714241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3189008615119287539292632830280631571196289439409623209008847159072163545315181580286570755735027439143867058884001 : Int) * (79566661941974767296801 : Int) * (2462197940347298886069805403237496551644517637132223854685291948407001874163364805128404312046678591852017728625973936897631842911030630703515714241 : Int) = (253738770409241474334905599211610363161013711833975916924009429676824593009299228396045181240308223149209073102353077127232008946597380801 : Int) * 670042684179744428085483908192441875650208959547449282924895450475684514962068408372417106238626418458297627745628599750049 * 3674688192979052299346209 := rfl
  have hBridge15 : (q11EdgeS002G001082F04LogP5 * (q11EdgeS002G001082F04LogY ^ 2)) = N3.frac (253738770409241474334905599211610363161013711833975916924009429676824593009299228396045181240308223149209073102353077127232008946597380801) (2462197940347298886069805403237496551644517637132223854685291948407001874163364805128404312046678591852017728625973936897631842911030630703515714241) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (2462197940347298886069805403237496551644517637132223854685291948407001874163364805128404312046678591852017728625973936897631842911030630703515714241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (2462197940347298886069805403237496551644517637132223854685291948407001874163364805128404312046678591852017728625973936897631842911030630703515714241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (253738770409241474334905599211610363161013711833975916924009429676824593009299228396045181240308223149209073102353077127232008946597380801 : Int) * 2462197940347298886069805403237496551644517637132223854685291948407001874163364805128404312046678591852017728625973936897631842911030630703515714241 = (253738770409241474334905599211610363161013711833975916924009429676824593009299228396045181240308223149209073102353077127232008946597380801 : Int) * 2462197940347298886069805403237496551644517637132223854685291948407001874163364805128404312046678591852017728625973936897631842911030630703515714241 := rfl
  have hBridge19 : (q11EdgeS002G001082F04LogP5 * (q11EdgeS002G001082F04LogY ^ 2)) = q11EdgeS002G001082F04LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G001082F04LogY ^ 2) 5 q11EdgeS002G001082F04LogP5 q11EdgeS002G001082F04LogP6 q11EdgeS002G001082F04LogP5_exact hBridge19
def q11EdgeS002G001082F04LogPositive : QI := ⟨((530848928795 : Rat) / 137438953472), ((4246791430431 : Rat) / 1099511627776)⟩
theorem q11EdgeS002G001082F04LogPositive_exact : logPos q11EdgeS002G001082F04LogArgument q11EdgeS002G001082F04LogK = q11EdgeS002G001082F04LogPositive := by
  refine q11LogPos082_exact q11EdgeS002G001082F04LogArgument q11EdgeS002G001082F04LogK q11EdgeS002G001082F04LogDown q11EdgeS002G001082F04LogUp q11EdgeS002G001082F04LogY q11EdgeS002G001082F04LogH0 q11EdgeS002G001082F04LogP6 q11EdgeS002G001082F04LogPositive
    q11EdgeS002G001082F04LogDown_exact q11EdgeS002G001082F04LogUp_exact q11EdgeS002G001082F04LogY_exact q11EdgeS002G001082F04LogH0_exact q11EdgeS002G001082F04LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G001082F04LogDown = N3.frac (817435996177) (1099511627776) := rfl
  have hBridge5 : q11EdgeS002G001082F04LogUp = N3.frac (408717998089) (549755813888) := rfl
  have hBridge6 : q11EdgeS002G001082F04LogY = N3.frac (-282075631599) (1916947623953) := rfl
  have hBridge7 : q11EdgeS002G001082F04LogH0 = N3.frac (259852886606173576538772685129142231723323029117186358220692989498876243234099203867121961501044464269356539789887685916873868) (257966433409201604812911304654090122125330449425767973926084748433138538260396337223380585901871171106444586682067010903768865) := rfl
  have hBridge8 : q11EdgeS002G001082F04LogP6 = N3.frac (253738770409241474334905599211610363161013711833975916924009429676824593009299228396045181240308223149209073102353077127232008946597380801) (2462197940347298886069805403237496551644517637132223854685291948407001874163364805128404312046678591852017728625973936897631842911030630703515714241) := rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt11 : (0 : Int) * 1099511627776 < (817435996177 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 817435996176 rfl
  have hBridge12 : (0 : Rat) < q11EdgeS002G001082F04LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (1916947623953 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1916947623952 rfl
  have hInt14 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt15 : (-282075631599 : Int) * 1 < (0 : Int) * 1916947623953 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 282075631598 rfl
  have hBridge16 : q11EdgeS002G001082F04LogY < (0 : Rat) := by simpa only [hBridge6, hBridge1] using N3.lt hInt13 hInt14 hInt15
  have hBridge17 : (-q11EdgeS002G001082F04LogY) = N3.frac (282075631599) (1916947623953) := (congrArg (fun a : Rat => -a) hBridge6).trans (N3.neg (-282075631599) (1916947623953))
  have hInt18 : (1916947623953 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (257966433409201604812911304654090122125330449425767973926084748433138538260396337223380585901871171106444586682067010903768865 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (494508141583398813712864814553191370171279799501687550869891015357016660604742340640423543542820951069208456485847504386704668894449623345 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (-282075631599 : Int) * (259852886606173576538772685129142231723323029117186358220692989498876243234099203867121961501044464269356539789887685916873868 : Int) * (494508141583398813712864814553191370171279799501687550869891015357016660604742340640423543542820951069208456485847504386704668894449623345 : Int) = (-73298167112259739174799073470091949894460757657332209380888640844366990810994883344641490560770879356961334022553743758274733727718154932 : Int) * 1916947623953 * 257966433409201604812911304654090122125330449425767973926084748433138538260396337223380585901871171106444586682067010903768865 := rfl
  have hBridge22 : (q11EdgeS002G001082F04LogY * q11EdgeS002G001082F04LogH0) = N3.frac (-73298167112259739174799073470091949894460757657332209380888640844366990810994883344641490560770879356961334022553743758274733727718154932) (494508141583398813712864814553191370171279799501687550869891015357016660604742340640423543542820951069208456485847504386704668894449623345) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (494508141583398813712864814553191370171279799501687550869891015357016660604742340640423543542820951069208456485847504386704668894449623345 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (494508141583398813712864814553191370171279799501687550869891015357016660604742340640423543542820951069208456485847504386704668894449623345 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (2 : Int) * (-73298167112259739174799073470091949894460757657332209380888640844366990810994883344641490560770879356961334022553743758274733727718154932 : Int) * (494508141583398813712864814553191370171279799501687550869891015357016660604742340640423543542820951069208456485847504386704668894449623345 : Int) = (-146596334224519478349598146940183899788921515314664418761777281688733981621989766689282981121541758713922668045107487516549467455436309864 : Int) * 1 * 494508141583398813712864814553191370171279799501687550869891015357016660604742340640423543542820951069208456485847504386704668894449623345 := rfl
  have hBridge27 : ((2 : Rat) * (q11EdgeS002G001082F04LogY * q11EdgeS002G001082F04LogH0)) = N3.frac (-146596334224519478349598146940183899788921515314664418761777281688733981621989766689282981121541758713922668045107487516549467455436309864) (494508141583398813712864814553191370171279799501687550869891015357016660604742340640423543542820951069208456485847504386704668894449623345) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge22).trans (N3.mul hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (1916947623953 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (2462197940347298886069805403237496551644517637132223854685291948407001874163364805128404312046678591852017728625973936897631842911030630703515714241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (4719904491450725031273037118233200068430989039199418363129877147074924106065880062950439515048200101076197250678392689776420517460852714301507457217882674814673 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (282075631599 : Int) * (253738770409241474334905599211610363161013711833975916924009429676824593009299228396045181240308223149209073102353077127232008946597380801 : Int) * (4719904491450725031273037118233200068430989039199418363129877147074924106065880062950439515048200101076197250678392689776420517460852714301507457217882674814673 : Int) = (71573523924340440579524445349656549642536704898668137393695113163522071525834199930197800212100368242246582112647606603765129406221074851401191530799 : Int) * 1916947623953 * 2462197940347298886069805403237496551644517637132223854685291948407001874163364805128404312046678591852017728625973936897631842911030630703515714241 := rfl
  have hBridge32 : ((-q11EdgeS002G001082F04LogY) * q11EdgeS002G001082F04LogP6) = N3.frac (71573523924340440579524445349656549642536704898668137393695113163522071525834199930197800212100368242246582112647606603765129406221074851401191530799) (4719904491450725031273037118233200068430989039199418363129877147074924106065880062950439515048200101076197250678392689776420517460852714301507457217882674814673) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge8).trans (N3.mul hInt28 hInt29 hInt30 hInt31)
  have hInt33 : (1916947623953 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1916947623953 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (3674688192979052299346209 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (-282075631599 : Int) * (-282075631599 : Int) * (3674688192979052299346209 : Int) = (79566661941974767296801 : Int) * 1916947623953 * 1916947623953 := rfl
  have hBridge37 : (q11EdgeS002G001082F04LogY * q11EdgeS002G001082F04LogY) = N3.frac (79566661941974767296801) (3674688192979052299346209) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt33 hInt34 hInt35 hInt36)
  have hBridge38 : (q11EdgeS002G001082F04LogY ^ 2) = (q11EdgeS002G001082F04LogY * q11EdgeS002G001082F04LogY) := pow_two q11EdgeS002G001082F04LogY
  have hBridge39 : (q11EdgeS002G001082F04LogY ^ 2) = N3.frac (79566661941974767296801) (3674688192979052299346209) := hBridge38.trans hBridge37
  have hInt40 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (3674688192979052299346209 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : (3674688192979052299346209 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt43 : ((1 : Int) * 3674688192979052299346209 - (79566661941974767296801 : Int) * 1) * (3674688192979052299346209 : Int) = (3595121531037077532049408 : Int) * 1 * 3674688192979052299346209 := rfl
  have hBridge44 : ((1 : Rat) - (q11EdgeS002G001082F04LogY ^ 2)) = N3.frac (3595121531037077532049408) (3674688192979052299346209) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge39).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (4719904491450725031273037118233200068430989039199418363129877147074924106065880062950439515048200101076197250678392689776420517460852714301507457217882674814673 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (3674688192979052299346209 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (4617706148258723763135662350483256603187933528573957237484163546723692568669144211658670033776937495227099160162206930165483052181124009129016638981036757221376 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt48 : (3595121531037077532049408 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (71573523924340440579524445349656549642536704898668137393695113163522071525834199930197800212100368242246582112647606603765129406221074851401191530799 : Int) * 3674688192979052299346209 * (4617706148258723763135662350483256603187933528573957237484163546723692568669144211658670033776937495227099160162206930165483052181124009129016638981036757221376 : Int) = (71573523924340440579524445349656549642536704898668137393695113163522071525834199930197800212100368242246582112647606603765129406221074851401191530799 : Int) * 4719904491450725031273037118233200068430989039199418363129877147074924106065880062950439515048200101076197250678392689776420517460852714301507457217882674814673 * (3595121531037077532049408 : Int) := rfl
  have hBridge50 : (((-q11EdgeS002G001082F04LogY) * q11EdgeS002G001082F04LogP6) / ((1 : Rat) - (q11EdgeS002G001082F04LogY ^ 2))) = N3.frac (71573523924340440579524445349656549642536704898668137393695113163522071525834199930197800212100368242246582112647606603765129406221074851401191530799) (4617706148258723763135662350483256603187933528573957237484163546723692568669144211658670033776937495227099160162206930165483052181124009129016638981036757221376) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge32 hBridge44).trans (N3.div hInt45 hInt48 hInt46 hInt47 hInt49)
  have hInt51 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt52 : (4617706148258723763135662350483256603187933528573957237484163546723692568669144211658670033776937495227099160162206930165483052181124009129016638981036757221376 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt53 : (2308853074129361881567831175241628301593966764286978618742081773361846284334572105829335016888468747613549580081103465082741526090562004564508319490518378610688 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (2 : Int) * (71573523924340440579524445349656549642536704898668137393695113163522071525834199930197800212100368242246582112647606603765129406221074851401191530799 : Int) * (2308853074129361881567831175241628301593966764286978618742081773361846284334572105829335016888468747613549580081103465082741526090562004564508319490518378610688 : Int) = (71573523924340440579524445349656549642536704898668137393695113163522071525834199930197800212100368242246582112647606603765129406221074851401191530799 : Int) * 1 * 4617706148258723763135662350483256603187933528573957237484163546723692568669144211658670033776937495227099160162206930165483052181124009129016638981036757221376 := rfl
  have hBridge55 : ((2 : Rat) * (((-q11EdgeS002G001082F04LogY) * q11EdgeS002G001082F04LogP6) / ((1 : Rat) - (q11EdgeS002G001082F04LogY ^ 2)))) = N3.frac (71573523924340440579524445349656549642536704898668137393695113163522071525834199930197800212100368242246582112647606603765129406221074851401191530799) (2308853074129361881567831175241628301593966764286978618742081773361846284334572105829335016888468747613549580081103465082741526090562004564508319490518378610688) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge50).trans (N3.mul hInt51 hInt52 hInt53 hInt54)
  have hInt56 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge57 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt56
  have hBridge58 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge60 : (6 : Rat) = N3.frac (6) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (6 : Int)
  have hBridge61 : (q11EdgeS002G001082F04LogK : Rat) = (6 : Rat) := by simp only [q11EdgeS002G001082F04LogK, Int.cast_ofNat]
  have hBridge62 : (q11EdgeS002G001082F04LogK : Rat) = N3.frac (6) (1) := hBridge61.trans hBridge60
  have hInt63 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt64 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt65 : (0 : Int) * 1 ≤ (6 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 6 rfl
  have hBridge66 : (0 : Rat) ≤ (q11EdgeS002G001082F04LogK : Rat) := by simpa only [hBridge1, hBridge62] using N3.le hInt63 hInt64 hInt65
  have hInt67 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt68 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : ((408717998089 : Int) * 1099511627776 - (817435996177 : Int) * 549755813888) * (1099511627776 : Int) = (1 : Int) * 549755813888 * 1099511627776 := rfl
  have hBridge71 : (q11EdgeS002G001082F04LogUp - q11EdgeS002G001082F04LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt67 hInt68 hInt69 hInt70)
  have hInt72 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt73 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (817435996177 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (817435996177 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : (1 : Int) * 1099511627776 * (817435996177 : Int) = (1 : Int) * 1099511627776 * (817435996177 : Int) := rfl
  have hBridge77 : ((q11EdgeS002G001082F04LogUp - q11EdgeS002G001082F04LogDown) / q11EdgeS002G001082F04LogDown) = N3.frac (1) (817435996177) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge71 hBridge4).trans (N3.div hInt72 hInt75 hInt73 hInt74 hInt76)
  have hInt78 : (494508141583398813712864814553191370171279799501687550869891015357016660604742340640423543542820951069208456485847504386704668894449623345 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt79 : (2308853074129361881567831175241628301593966764286978618742081773361846284334572105829335016888468747613549580081103465082741526090562004564508319490518378610688 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt80 : (888908433539804324403615002468026896113677204250486768215701482744310819468810260744293981502060467831216588331224834056855487544866371757335703003849575765114880 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt81 : ((-146596334224519478349598146940183899788921515314664418761777281688733981621989766689282981121541758713922668045107487516549467455436309864 : Int) * 2308853074129361881567831175241628301593966764286978618742081773361846284334572105829335016888468747613549580081103465082741526090562004564508319490518378610688 - (71573523924340440579524445349656549642536704898668137393695113163522071525834199930197800212100368242246582112647606603765129406221074851401191530799 : Int) * 494508141583398813712864814553191370171279799501687550869891015357016660604742340640423543542820951069208456485847504386704668894449623345) * (888908433539804324403615002468026896113677204250486768215701482744310819468810260744293981502060467831216588331224834056855487544866371757335703003849575765114880 : Int) = (-263515818798394604222903065166543160508272977037989345776189662651766475868677324268976936185123652506760495441883178795652353927564572193211941930280745162237871 : Int) * 494508141583398813712864814553191370171279799501687550869891015357016660604742340640423543542820951069208456485847504386704668894449623345 * 2308853074129361881567831175241628301593966764286978618742081773361846284334572105829335016888468747613549580081103465082741526090562004564508319490518378610688 := rfl
  have hBridge82 : (((2 : Rat) * (q11EdgeS002G001082F04LogY * q11EdgeS002G001082F04LogH0)) - ((2 : Rat) * (((-q11EdgeS002G001082F04LogY) * q11EdgeS002G001082F04LogP6) / ((1 : Rat) - (q11EdgeS002G001082F04LogY ^ 2))))) = N3.frac (-263515818798394604222903065166543160508272977037989345776189662651766475868677324268976936185123652506760495441883178795652353927564572193211941930280745162237871) (888908433539804324403615002468026896113677204250486768215701482744310819468810260744293981502060467831216588331224834056855487544866371757335703003849575765114880) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge27 hBridge55).trans (N3.sub hInt78 hInt79 hInt80 hInt81)
  have hInt83 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt84 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt85 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt86 : (6 : Int) * (693147180559945309417 : Int) * (500000000000000000000 : Int) = (2079441541679835928251 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge87 : ((q11EdgeS002G001082F04LogK : Rat) * L2.lo) = N3.frac (2079441541679835928251) (500000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge58).trans (N3.mul hInt83 hInt84 hInt85 hInt86)
  have hInt88 : (888908433539804324403615002468026896113677204250486768215701482744310819468810260744293981502060467831216588331224834056855487544866371757335703003849575765114880 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt90 : (84772914270382339897500515219500245677345009255455662557191990160399515101319337915830038213926359923478754838106616407094525103079449821218080807099301888000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt91 : ((-263515818798394604222903065166543160508272977037989345776189662651766475868677324268976936185123652506760495441883178795652353927564572193211941930280745162237871 : Int) * 500000000000000000000 + (2079441541679835928251 : Int) * 888908433539804324403615002468026896113677204250486768215701482744310819468810260744293981502060467831216588331224834056855487544866371757335703003849575765114880) * (84772914270382339897500515219500245677345009255455662557191990160399515101319337915830038213926359923478754838106616407094525103079449821218080807099301888000000000000000000000 : Int) = (327429812250713611051662591697196313669741834474961351199928565051354572677507887410560440466842409651724167640775614180301332431725833342509166755086075964037614817787076566401 : Int) * 888908433539804324403615002468026896113677204250486768215701482744310819468810260744293981502060467831216588331224834056855487544866371757335703003849575765114880 * 500000000000000000000 := rfl
  have hBridge92 : ((((2 : Rat) * (q11EdgeS002G001082F04LogY * q11EdgeS002G001082F04LogH0)) - ((2 : Rat) * (((-q11EdgeS002G001082F04LogY) * q11EdgeS002G001082F04LogP6) / ((1 : Rat) - (q11EdgeS002G001082F04LogY ^ 2))))) + ((q11EdgeS002G001082F04LogK : Rat) * L2.lo)) = N3.frac (327429812250713611051662591697196313669741834474961351199928565051354572677507887410560440466842409651724167640775614180301332431725833342509166755086075964037614817787076566401) (84772914270382339897500515219500245677345009255455662557191990160399515101319337915830038213926359923478754838106616407094525103079449821218080807099301888000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge82 hBridge87).trans (N3.add hInt88 hInt89 hInt90 hInt91)
  have hInt93 : (494508141583398813712864814553191370171279799501687550869891015357016660604742340640423543542820951069208456485847504386704668894449623345 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (2308853074129361881567831175241628301593966764286978618742081773361846284334572105829335016888468747613549580081103465082741526090562004564508319490518378610688 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt95 : (888908433539804324403615002468026896113677204250486768215701482744310819468810260744293981502060467831216588331224834056855487544866371757335703003849575765114880 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt96 : ((-146596334224519478349598146940183899788921515314664418761777281688733981621989766689282981121541758713922668045107487516549467455436309864 : Int) * 2308853074129361881567831175241628301593966764286978618742081773361846284334572105829335016888468747613549580081103465082741526090562004564508319490518378610688 + (71573523924340440579524445349656549642536704898668137393695113163522071525834199930197800212100368242246582112647606603765129406221074851401191530799 : Int) * 494508141583398813712864814553191370171279799501687550869891015357016660604742340640423543542820951069208456485847504386704668894449623345) * (888908433539804324403615002468026896113677204250486768215701482744310819468810260744293981502060467831216588331224834056855487544866371757335703003849575765114880 : Int) = (-263515818743282990801160925920309337589037433813236083004215196858621238732765329194084602238871346343443211895353310568913696842665422550421714294701827683522641 : Int) * 494508141583398813712864814553191370171279799501687550869891015357016660604742340640423543542820951069208456485847504386704668894449623345 * 2308853074129361881567831175241628301593966764286978618742081773361846284334572105829335016888468747613549580081103465082741526090562004564508319490518378610688 := rfl
  have hBridge97 : (((2 : Rat) * (q11EdgeS002G001082F04LogY * q11EdgeS002G001082F04LogH0)) + ((2 : Rat) * (((-q11EdgeS002G001082F04LogY) * q11EdgeS002G001082F04LogP6) / ((1 : Rat) - (q11EdgeS002G001082F04LogY ^ 2))))) = N3.frac (-263515818743282990801160925920309337589037433813236083004215196858621238732765329194084602238871346343443211895353310568913696842665422550421714294701827683522641) (888908433539804324403615002468026896113677204250486768215701482744310819468810260744293981502060467831216588331224834056855487544866371757335703003849575765114880) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge27 hBridge55).trans (N3.add hInt93 hInt94 hInt95 hInt96)
  have hInt98 : (888908433539804324403615002468026896113677204250486768215701482744310819468810260744293981502060467831216588331224834056855487544866371757335703003849575765114880 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (817435996177 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt100 : (888908433539804324403615002468026896113677204250486768215701482744310819468810260744293981502060467831216588331224834056855487544866371757335703003849575765114880 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt101 : ((-263515818743282990801160925920309337589037433813236083004215196858621238732765329194084602238871346343443211895353310568913696842665422550421714294701827683522641 : Int) * 817435996177 + (1 : Int) * 888908433539804324403615002468026896113677204250486768215701482744310819468810260744293981502060467831216588331224834056855487544866371757335703003849575765114880) * (888908433539804324403615002468026896113677204250486768215701482744310819468810260744293981502060467831216588331224834056855487544866371757335703003849575765114880 : Int) = (-263515818742195555897759230912861298823994202178130763755664702073189421382599507589515258271866105606109529739615266893668459534155156648284283455310445603461201 : Int) * 888908433539804324403615002468026896113677204250486768215701482744310819468810260744293981502060467831216588331224834056855487544866371757335703003849575765114880 * 817435996177 := rfl
  have hBridge102 : ((((2 : Rat) * (q11EdgeS002G001082F04LogY * q11EdgeS002G001082F04LogH0)) + ((2 : Rat) * (((-q11EdgeS002G001082F04LogY) * q11EdgeS002G001082F04LogP6) / ((1 : Rat) - (q11EdgeS002G001082F04LogY ^ 2))))) + ((q11EdgeS002G001082F04LogUp - q11EdgeS002G001082F04LogDown) / q11EdgeS002G001082F04LogDown)) = N3.frac (-263515818742195555897759230912861298823994202178130763755664702073189421382599507589515258271866105606109529739615266893668459534155156648284283455310445603461201) (888908433539804324403615002468026896113677204250486768215701482744310819468810260744293981502060467831216588331224834056855487544866371757335703003849575765114880) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge97 hBridge77).trans (N3.add hInt98 hInt99 hInt100 hInt101)
  have hInt103 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt105 : (250000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt106 : (6 : Int) * (693147180559945309418 : Int) * (250000000000000000000 : Int) = (1039720770839917964127 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge107 : ((q11EdgeS002G001082F04LogK : Rat) * L2.hi) = N3.frac (1039720770839917964127) (250000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge59).trans (N3.mul hInt103 hInt104 hInt105 hInt106)
  have hInt108 : (888908433539804324403615002468026896113677204250486768215701482744310819468810260744293981502060467831216588331224834056855487544866371757335703003849575765114880 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (250000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt110 : (84772914270382339897500515219500245677345009255455662557191990160399515101319337915830038213926359923478754838106616407094525103079449821218080807099301888000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt111 : ((-263515818742195555897759230912861298823994202178130763755664702073189421382599507589515258271866105606109529739615266893668459534155156648284283455310445603461201 : Int) * 250000000000000000000 + (1039720770839917964127 : Int) * 888908433539804324403615002468026896113677204250486768215701482744310819468810260744293981502060467831216588331224834056855487544866371757335703003849575765114880) * (84772914270382339897500515219500245677345009255455662557191990160399515101319337915830038213926359923478754838106616407094525103079449821218080807099301888000000000000000000000 : Int) = (327429812256073169951587564694377317968018780053981540809189793975541276845386231524475649553267276181676858679983098874684113834637664678460856608777129143713735978105746596479 : Int) * 888908433539804324403615002468026896113677204250486768215701482744310819468810260744293981502060467831216588331224834056855487544866371757335703003849575765114880 * 250000000000000000000 := rfl
  have hBridge112 : (((((2 : Rat) * (q11EdgeS002G001082F04LogY * q11EdgeS002G001082F04LogH0)) + ((2 : Rat) * (((-q11EdgeS002G001082F04LogY) * q11EdgeS002G001082F04LogP6) / ((1 : Rat) - (q11EdgeS002G001082F04LogY ^ 2))))) + ((q11EdgeS002G001082F04LogUp - q11EdgeS002G001082F04LogDown) / q11EdgeS002G001082F04LogDown)) + ((q11EdgeS002G001082F04LogK : Rat) * L2.hi)) = N3.frac (327429812256073169951587564694377317968018780053981540809189793975541276845386231524475649553267276181676858679983098874684113834637664678460856608777129143713735978105746596479) (84772914270382339897500515219500245677345009255455662557191990160399515101319337915830038213926359923478754838106616407094525103079449821218080807099301888000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge102 hBridge107).trans (N3.add hInt108 hInt109 hInt110 hInt111)
  have hInt113 : 0 < (84772914270382339897500515219500245677345009255455662557191990160399515101319337915830038213926359923478754838106616407094525103079449821218080807099301888000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt114 : (4246791430360 : Int) * 84772914270382339897500515219500245677345009255455662557191990160399515101319337915830038213926359923478754838106616407094525103079449821218080807099301888000000000000000000000 ≤ (327429812250713611051662591697196313669741834474961351199928565051354572677507887410560440466842409651724167640775614180301332431725833342509166755086075964037614817787076566401 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 69515667622570610252783633981105598065117747703000176116668672205220599168218236955653459898931401673333452884463661956868256399769206810807802714417785917566193699908459954176 rfl
  have hInt115 : (327429812250713611051662591697196313669741834474961351199928565051354572677507887410560440466842409651724167640775614180301332431725833342509166755086075964037614817787076566401 : Int) * 1099511627776 < ((4246791430360 : Int)+1) * 84772914270382339897500515219500245677345009255455662557191990160399515101319337915830038213926359923478754838106616407094525103079449821218080807099301888000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 15257246647811729644716881238394647612227261552455486440523317955178915933101100960176578314994958250145301953642954450226268703310243010410278092681515970433806300091540045823 rfl
  have hBridge116 : (rdn ((((2 : Rat) * (q11EdgeS002G001082F04LogY * q11EdgeS002G001082F04LogH0)) - ((2 : Rat) * (((-q11EdgeS002G001082F04LogY) * q11EdgeS002G001082F04LogP6) / ((1 : Rat) - (q11EdgeS002G001082F04LogY ^ 2))))) + ((q11EdgeS002G001082F04LogK : Rat) * L2.lo))) = N3.frac (4246791430360) 1099511627776 := root129_rdn_cert (4246791430360 : Int) hInt113 hBridge92 hInt114 hInt115
  have hInt117 : 0 < (84772914270382339897500515219500245677345009255455662557191990160399515101319337915830038213926359923478754838106616407094525103079449821218080807099301888000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt118 : ((4246791430431 : Int)-1) * 84772914270382339897500515219500245677345009255455662557191990160399515101319337915830038213926359923478754838106616407094525103079449821218080807099301888000000000000000000000 < (327429812256073169951587564694377317968018780053981540809189793975541276845386231524475649553267276181676858679983098874684113834637664678460856608777129143713735978105746596479 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 28308998913661761831079063921025466292822612268079016351925757537736251106244497905941647595910191820451147540418377402220077585614940455295309610939231217344937354397120200703 rfl
  have hInt119 : (327429812256073169951587564694377317968018780053981540809189793975541276845386231524475649553267276181676858679983098874684113834637664678460856608777129143713735978105746596479 : Int) * 1099511627776 ≤ (4246791430431 : Int) * 84772914270382339897500515219500245677345009255455662557191990160399515101319337915830038213926359923478754838106616407094525103079449821218080807099301888000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 56463915356720578066421451298474779384522396987376646205266232622663263995074840009888390618016168103027607297688239004874447517464509365922771196160070670655062645602879799296 rfl
  have hBridge120 : (rup (((((2 : Rat) * (q11EdgeS002G001082F04LogY * q11EdgeS002G001082F04LogH0)) + ((2 : Rat) * (((-q11EdgeS002G001082F04LogY) * q11EdgeS002G001082F04LogP6) / ((1 : Rat) - (q11EdgeS002G001082F04LogY ^ 2))))) + ((q11EdgeS002G001082F04LogUp - q11EdgeS002G001082F04LogDown) / q11EdgeS002G001082F04LogDown)) + ((q11EdgeS002G001082F04LogK : Rat) * L2.hi))) = N3.frac (4246791430431) 1099511627776 := root129_rup_cert (4246791430431 : Int) hInt117 hBridge112 hInt118 hInt119
  have hBridge121 : q11EdgeS002G001082F04LogPositive.lo = N3.frac (530848928795) (137438953472) := rfl
  have hBridge122 : q11EdgeS002G001082F04LogPositive.hi = N3.frac (4246791430431) (1099511627776) := rfl
  have hInt123 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt124 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt125 : (4246791430360 : Int) * 137438953472 = (530848928795 : Int) * 1099511627776 := rfl
  have hBridge126 : (rdn ((((2 : Rat) * (q11EdgeS002G001082F04LogY * q11EdgeS002G001082F04LogH0)) - ((2 : Rat) * (((-q11EdgeS002G001082F04LogY) * q11EdgeS002G001082F04LogP6) / ((1 : Rat) - (q11EdgeS002G001082F04LogY ^ 2))))) + ((q11EdgeS002G001082F04LogK : Rat) * L2.lo))) = q11EdgeS002G001082F04LogPositive.lo := by simpa only [hBridge116, hBridge121] using N3.eq hInt123 hInt124 hInt125
  have hInt127 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt128 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt129 : (4246791430431 : Int) * 1099511627776 = (4246791430431 : Int) * 1099511627776 := rfl
  have hBridge130 : (rup (((((2 : Rat) * (q11EdgeS002G001082F04LogY * q11EdgeS002G001082F04LogH0)) + ((2 : Rat) * (((-q11EdgeS002G001082F04LogY) * q11EdgeS002G001082F04LogP6) / ((1 : Rat) - (q11EdgeS002G001082F04LogY ^ 2))))) + ((q11EdgeS002G001082F04LogUp - q11EdgeS002G001082F04LogDown) / q11EdgeS002G001082F04LogDown)) + ((q11EdgeS002G001082F04LogK : Rat) * L2.hi))) = q11EdgeS002G001082F04LogPositive.hi := by simpa only [hBridge120, hBridge122] using N3.eq hInt127 hInt128 hInt129
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge66, abs_of_neg hBridge16]
  exact ⟨hBridge126, hBridge130⟩
def q11EdgeS002G001082F04LogValue : QI := ⟨((530848928795 : Rat) / 137438953472), ((4246791430431 : Rat) / 1099511627776)⟩
theorem q11EdgeS002G001082F04LogValue_exact : logI q11EdgeS002G001082F04LogArgument = q11EdgeS002G001082F04LogValue := by
  refine q11LogI082_exact q11EdgeS002G001082F04LogArgument q11EdgeS002G001082F04LogK q11EdgeS002G001082F04LogPositive q11EdgeS002G001082F04LogValue q11EdgeS002G001082F04LogK_exact q11EdgeS002G001082F04LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G001082F04LogArgument = N3.frac (1198864520157657314471520738956085306620717561) (25196267012908894844929516528876464025000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (25196267012908894844929516528876464025000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 25196267012908894844929516528876464024999999 rfl
  have hInt7 : (0 : Int) * 25196267012908894844929516528876464025000000 < (1198864520157657314471520738956085306620717561 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1198864520157657314471520738956085306620717560 rfl
  have hBridge8 : (0 : Rat) < q11EdgeS002G001082F04LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS002G001082F04LogPositive.lo = N3.frac (530848928795) (137438953472) := rfl
  have hBridge10 : q11EdgeS002G001082F04LogPositive.hi = N3.frac (4246791430431) (1099511627776) := rfl
  have hBridge11 : q11EdgeS002G001082F04LogValue.lo = N3.frac (530848928795) (137438953472) := rfl
  have hBridge12 : q11EdgeS002G001082F04LogValue.hi = N3.frac (4246791430431) (1099511627776) := rfl
  have hInt13 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (530848928795 : Int) * 137438953472 = (530848928795 : Int) * 137438953472 := rfl
  have hBridge16 : q11EdgeS002G001082F04LogPositive.lo = q11EdgeS002G001082F04LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (4246791430431 : Int) * 1099511627776 = (4246791430431 : Int) * 1099511627776 := rfl
  have hBridge20 : q11EdgeS002G001082F04LogPositive.hi = q11EdgeS002G001082F04LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS002G001082F04AtanMagnitude : Rat := ((34617205322269385990581 : Rat) / 716669961350000000000)
def q11EdgeS002G001082F04AtanReduced : Rat := ((716669961350000000000 : Rat) / 34617205322269385990581)
def q11EdgeS002G001082F04AtanRatio : Rat := ((716669961350000000000 : Rat) / 34617205322269385990581)
def q11EdgeS002G001082F04AtanDown : Rat := ((22762870325 : Rat) / 1099511627776)
def q11EdgeS002G001082F04AtanUp : Rat := ((11381435163 : Rat) / 549755813888)
def q11EdgeS002G001082F04AtanIndex : Nat := 0
theorem q11EdgeS002G001082F04AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS002G001082F04AtanArgument = q11EdgeS002G001082F04AtanMagnitude := by
  have hBridge1 : q11EdgeS002G001082F04AtanArgument = N3.frac (34617205322269385990581) (716669961350000000000) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (716669961350000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 716669961349999999999 rfl
  have hInt5 : (0 : Int) * 716669961350000000000 ≤ (34617205322269385990581 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 34617205322269385990581 rfl
  have hBridge6 : (0 : Rat) ≤ q11EdgeS002G001082F04AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS002G001082F04AtanMagnitude = N3.frac (34617205322269385990581) (716669961350000000000) := rfl
  have hInt8 : (716669961350000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (716669961350000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (34617205322269385990581 : Int) * 716669961350000000000 = (34617205322269385990581 : Int) * 716669961350000000000 := rfl
  have hBridge11 : q11EdgeS002G001082F04AtanArgument = q11EdgeS002G001082F04AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS002G001082F04AtanReduced_exact : q11AtanPArg082 q11EdgeS002G001082F04AtanMagnitude = q11EdgeS002G001082F04AtanReduced := by
  have hBridge1 : q11EdgeS002G001082F04AtanMagnitude = N3.frac (34617205322269385990581) (716669961350000000000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (716669961350000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 716669961349999999999 rfl
  have hInt5 : (1 : Int) * 716669961350000000000 < (34617205322269385990581 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 33900535360919385990580 rfl
  have hBridge6 : (1 : Rat) < q11EdgeS002G001082F04AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (716669961350000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (34617205322269385990581 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (34617205322269385990581 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) * 716669961350000000000 * (34617205322269385990581 : Int) = (716669961350000000000 : Int) * 1 * (34617205322269385990581 : Int) := rfl
  have hBridge12 : ((1 : Rat) / q11EdgeS002G001082F04AtanMagnitude) = N3.frac (716669961350000000000) (34617205322269385990581) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS002G001082F04AtanReduced = N3.frac (716669961350000000000) (34617205322269385990581) := rfl
  have hInt14 : (34617205322269385990581 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (34617205322269385990581 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (716669961350000000000 : Int) * 34617205322269385990581 = (716669961350000000000 : Int) * 34617205322269385990581 := rfl
  have hBridge17 : ((1 : Rat) / q11EdgeS002G001082F04AtanMagnitude) = q11EdgeS002G001082F04AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS002G001082F04AtanIndex_exact : atIdx q11EdgeS002G001082F04AtanReduced = q11EdgeS002G001082F04AtanIndex := by
  have hBridge1 : q11EdgeS002G001082F04AtanReduced = N3.frac (716669961350000000000) (34617205322269385990581) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (34617205322269385990581 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 34617205322269385990580 rfl
  have hInt11 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt12 : (716669961350000000000 : Int) * 8 < (1 : Int) * 34617205322269385990581 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 28883845631469385990580 rfl
  have hBridge13 : q11EdgeS002G001082F04AtanReduced < ((1 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge9] using N3.lt hInt10 hInt11 hInt12
  simp only [atIdx, if_pos hBridge13, q11EdgeS002G001082F04AtanIndex]
theorem q11EdgeS002G001082F04AtanRatio_exact : (q11EdgeS002G001082F04AtanReduced - (q11EdgeS002G001082F04AtanIndex : Rat) / 4) / (1 + q11EdgeS002G001082F04AtanReduced * ((q11EdgeS002G001082F04AtanIndex : Rat) / 4)) = q11EdgeS002G001082F04AtanRatio := by
  have hBridge1 : q11EdgeS002G001082F04AtanReduced = N3.frac (716669961350000000000) (34617205322269385990581) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge3 : (q11EdgeS002G001082F04AtanIndex : Rat) = (0 : Rat) := by simp only [q11EdgeS002G001082F04AtanIndex, Nat.cast_zero]
  have hBridge4 : (q11EdgeS002G001082F04AtanIndex : Rat) = N3.frac (0) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (0 : Int) * 1 * (1 : Int) = (0 : Int) * 1 * (4 : Int) := rfl
  have hBridge11 : ((q11EdgeS002G001082F04AtanIndex : Rat) / (4 : Rat)) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (34617205322269385990581 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (34617205322269385990581 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : ((716669961350000000000 : Int) * 1 - (0 : Int) * 34617205322269385990581) * (34617205322269385990581 : Int) = (716669961350000000000 : Int) * 34617205322269385990581 * 1 := rfl
  have hBridge16 : (q11EdgeS002G001082F04AtanReduced - ((q11EdgeS002G001082F04AtanIndex : Rat) / (4 : Rat))) = N3.frac (716669961350000000000) (34617205322269385990581) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (34617205322269385990581 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (716669961350000000000 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 34617205322269385990581 * 1 := rfl
  have hBridge22 : (q11EdgeS002G001082F04AtanReduced * ((q11EdgeS002G001082F04AtanIndex : Rat) / (4 : Rat))) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : ((1 : Int) * 1 + (0 : Int) * 1) * (1 : Int) = (1 : Int) * 1 * 1 := rfl
  have hBridge27 : ((1 : Rat) + (q11EdgeS002G001082F04AtanReduced * ((q11EdgeS002G001082F04AtanIndex : Rat) / (4 : Rat)))) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (34617205322269385990581 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (34617205322269385990581 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (716669961350000000000 : Int) * 1 * (34617205322269385990581 : Int) = (716669961350000000000 : Int) * 34617205322269385990581 * (1 : Int) := rfl
  have hBridge33 : ((q11EdgeS002G001082F04AtanReduced - ((q11EdgeS002G001082F04AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS002G001082F04AtanReduced * ((q11EdgeS002G001082F04AtanIndex : Rat) / (4 : Rat))))) = N3.frac (716669961350000000000) (34617205322269385990581) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS002G001082F04AtanRatio = N3.frac (716669961350000000000) (34617205322269385990581) := rfl
  have hInt35 : (34617205322269385990581 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (34617205322269385990581 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (716669961350000000000 : Int) * 34617205322269385990581 = (716669961350000000000 : Int) * 34617205322269385990581 := rfl
  have hBridge38 : ((q11EdgeS002G001082F04AtanReduced - ((q11EdgeS002G001082F04AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS002G001082F04AtanReduced * ((q11EdgeS002G001082F04AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS002G001082F04AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS002G001082F04AtanDown_exact : rdn q11EdgeS002G001082F04AtanRatio = q11EdgeS002G001082F04AtanDown := by
  have hBridge1 : q11EdgeS002G001082F04AtanRatio = N3.frac (716669961350000000000) (34617205322269385990581) := rfl
  have hInt2 : 0 < (34617205322269385990581 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : (22762870325 : Int) * 34617205322269385990581 ≤ (716669961350000000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 17383638436633025591175 rfl
  have hInt4 : (716669961350000000000 : Int) * 1099511627776 < ((22762870325 : Int)+1) * 34617205322269385990581 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 17233566885636360399405 rfl
  have hBridge5 : (rdn q11EdgeS002G001082F04AtanRatio) = N3.frac (22762870325) 1099511627776 := root129_rdn_cert (22762870325 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS002G001082F04AtanDown = N3.frac (22762870325) (1099511627776) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (22762870325 : Int) * 1099511627776 = (22762870325 : Int) * 1099511627776 := rfl
  have hBridge10 : (rdn q11EdgeS002G001082F04AtanRatio) = q11EdgeS002G001082F04AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS002G001082F04AtanUp_exact : rup q11EdgeS002G001082F04AtanRatio = q11EdgeS002G001082F04AtanUp := by
  have hBridge1 : q11EdgeS002G001082F04AtanRatio = N3.frac (716669961350000000000) (34617205322269385990581) := rfl
  have hInt2 : 0 < (34617205322269385990581 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : ((22762870326 : Int)-1) * 34617205322269385990581 < (716669961350000000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 17383638436633025591174 rfl
  have hInt4 : (716669961350000000000 : Int) * 1099511627776 ≤ (22762870326 : Int) * 34617205322269385990581 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 17233566885636360399406 rfl
  have hBridge5 : (rup q11EdgeS002G001082F04AtanRatio) = N3.frac (22762870326) 1099511627776 := root129_rup_cert (22762870326 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS002G001082F04AtanUp = N3.frac (11381435163) (549755813888) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (22762870326 : Int) * 549755813888 = (11381435163 : Int) * 1099511627776 := rfl
  have hBridge10 : (rup q11EdgeS002G001082F04AtanRatio) = q11EdgeS002G001082F04AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS002G001082F04AtanH0 : Rat := ((1789243570147413601764904673682302009153475006387105499012777760454880467402150025257897783088944426920812333643514508135193 : Rat) / (693 * 2 ^ 400))
def q11EdgeS002G001082F04AtanH1 : Rat := ((493286157390826318790515479415246151709167301454781408542684607789566182504741994878170218987934431 : Rat) / (693 * 2 ^ 320))
def q11EdgeS002G001082F04AtanH2 : Rat := ((1224050289910406915372262172644095718079101658309972116949115307111032282893 : Rat) / (3465 * 2 ^ 240))
def q11EdgeS002G001082F04AtanH3 : Rat := ((144640445992981556320711228143888576931757091433999 : Rat) / (693 * 2 ^ 160))
def q11EdgeS002G001082F04AtanH4 : Rat := ((13293520681372026031317311 : Rat) / (99 * 2 ^ 80))
def q11EdgeS002G001082F04AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS002G001082F04AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS002G001082F04AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS002G001082F04AtanP1 : Rat := ((518148265432765605625 : Rat) / (1 * 2 ^ 80))
def q11EdgeS002G001082F04AtanP2 : Rat := ((268477624970983720599822050661973031640625 : Rat) / (1 * 2 ^ 160))
def q11EdgeS002G001082F04AtanP3 : Rat := ((139111215686223772139371947756641205843338138460997365478515625 : Rat) / (1 * 2 ^ 240))
def q11EdgeS002G001082F04AtanP4 : Rat := ((72080235110060181441449543638941585913272209814518073454997396181979907379150390625 : Rat) / (1 * 2 ^ 320))
def q11EdgeS002G001082F04AtanP5 : Rat := ((37348248794263613660469863073265666408096857749863728177711439387470697614860069404935440921783447265625 : Rat) / (1 * 2 ^ 400))
def q11EdgeS002G001082F04AtanP6 : Rat := ((19351930329699070879285427427874436348386808664662949789492045075318273400488618670183042086288513360944609701633453369140625 : Rat) / (1 * 2 ^ 480))
theorem q11EdgeS002G001082F04AtanH6_exact : hsum (-q11EdgeS002G001082F04AtanDown ^ 2) 6 0 = q11EdgeS002G001082F04AtanH6 := by
  have hBridge1 : q11EdgeS002G001082F04AtanDown = N3.frac (22762870325) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (22762870325 : Int) * (22762870325 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (518148265432765605625 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS002G001082F04AtanDown * q11EdgeS002G001082F04AtanDown) = N3.frac (518148265432765605625) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G001082F04AtanDown ^ 2) = (q11EdgeS002G001082F04AtanDown * q11EdgeS002G001082F04AtanDown) := pow_two q11EdgeS002G001082F04AtanDown
  have hBridge8 : (q11EdgeS002G001082F04AtanDown ^ 2) = N3.frac (518148265432765605625) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G001082F04AtanDown ^ 2)) = N3.frac (-518148265432765605625) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (518148265432765605625) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G001082F04AtanH6 = N3.frac (0) (1) := rfl
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge15 : (0 : Rat) = q11EdgeS002G001082F04AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS002G001082F04AtanH5_exact : hsum (-q11EdgeS002G001082F04AtanDown ^ 2) 5 1 = q11EdgeS002G001082F04AtanH5 := by
  have hBridge1 : q11EdgeS002G001082F04AtanDown = N3.frac (22762870325) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (22762870325 : Int) * (22762870325 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (518148265432765605625 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS002G001082F04AtanDown * q11EdgeS002G001082F04AtanDown) = N3.frac (518148265432765605625) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G001082F04AtanDown ^ 2) = (q11EdgeS002G001082F04AtanDown * q11EdgeS002G001082F04AtanDown) := pow_two q11EdgeS002G001082F04AtanDown
  have hBridge8 : (q11EdgeS002G001082F04AtanDown ^ 2) = N3.frac (518148265432765605625) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G001082F04AtanDown ^ 2)) = N3.frac (-518148265432765605625) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (518148265432765605625) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G001082F04AtanH5 = N3.frac (1) (11) := rfl
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G001082F04AtanH6 = N3.frac (0) (1) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (-518148265432765605625 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS002G001082F04AtanDown ^ 2)) * q11EdgeS002G001082F04AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS002G001082F04AtanDown ^ 2)) * q11EdgeS002G001082F04AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS002G001082F04AtanDown ^ 2)) * q11EdgeS002G001082F04AtanH6)) = q11EdgeS002G001082F04AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G001082F04AtanDown ^ 2) 5 0 q11EdgeS002G001082F04AtanH6 q11EdgeS002G001082F04AtanH5 q11EdgeS002G001082F04AtanH6_exact hBridge33
private theorem root158SharedFracBridge_424719551508ce71 : q11EdgeS002G001082F04AtanH4 = N3.frac (13293520681372026031317311) (((99 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS002G001082F04AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G001082F04AtanH4_exact : hsum (-q11EdgeS002G001082F04AtanDown ^ 2) 4 2 = q11EdgeS002G001082F04AtanH4 := by
  have hBridge1 : q11EdgeS002G001082F04AtanDown = N3.frac (22762870325) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (22762870325 : Int) * (22762870325 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (518148265432765605625 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS002G001082F04AtanDown * q11EdgeS002G001082F04AtanDown) = N3.frac (518148265432765605625) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G001082F04AtanDown ^ 2) = (q11EdgeS002G001082F04AtanDown * q11EdgeS002G001082F04AtanDown) := pow_two q11EdgeS002G001082F04AtanDown
  have hBridge8 : (q11EdgeS002G001082F04AtanDown ^ 2) = N3.frac (518148265432765605625) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G001082F04AtanDown ^ 2)) = N3.frac (-518148265432765605625) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (518148265432765605625) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G001082F04AtanH4 = N3.frac (13293520681372026031317311) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_424719551508ce71
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G001082F04AtanH5 = N3.frac (1) (11) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-518148265432765605625 : Int) * (1 : Int) * (((11 * 2 ^ 80 : Nat) : Int) : Int) = (-518148265432765605625 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS002G001082F04AtanDown ^ 2)) * q11EdgeS002G001082F04AtanH5) = N3.frac (-518148265432765605625) (((11 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 80 : Nat) : Int) + (-518148265432765605625 : Int) * 9) * (((99 * 2 ^ 80 : Nat) : Int) : Int) = (13293520681372026031317311 : Int) * 9 * ((11 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS002G001082F04AtanDown ^ 2)) * q11EdgeS002G001082F04AtanH5)) = N3.frac (13293520681372026031317311) (((99 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (13293520681372026031317311 : Int) * ((99 * 2 ^ 80 : Nat) : Int) = (13293520681372026031317311 : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS002G001082F04AtanDown ^ 2)) * q11EdgeS002G001082F04AtanH5)) = q11EdgeS002G001082F04AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G001082F04AtanDown ^ 2) 4 1 q11EdgeS002G001082F04AtanH5 q11EdgeS002G001082F04AtanH4 q11EdgeS002G001082F04AtanH5_exact hBridge33
private theorem root158SharedFracBridge_7ed6c95a08ea7d0a : q11EdgeS002G001082F04AtanH3 = N3.frac (144640445992981556320711228143888576931757091433999) (((693 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS002G001082F04AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G001082F04AtanH3_exact : hsum (-q11EdgeS002G001082F04AtanDown ^ 2) 3 3 = q11EdgeS002G001082F04AtanH3 := by
  have hBridge1 : q11EdgeS002G001082F04AtanDown = N3.frac (22762870325) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (22762870325 : Int) * (22762870325 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (518148265432765605625 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS002G001082F04AtanDown * q11EdgeS002G001082F04AtanDown) = N3.frac (518148265432765605625) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G001082F04AtanDown ^ 2) = (q11EdgeS002G001082F04AtanDown * q11EdgeS002G001082F04AtanDown) := pow_two q11EdgeS002G001082F04AtanDown
  have hBridge8 : (q11EdgeS002G001082F04AtanDown ^ 2) = N3.frac (518148265432765605625) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G001082F04AtanDown ^ 2)) = N3.frac (-518148265432765605625) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (518148265432765605625) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G001082F04AtanH3 = N3.frac (144640445992981556320711228143888576931757091433999) (((693 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_7ed6c95a08ea7d0a
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G001082F04AtanH4 = N3.frac (13293520681372026031317311) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_424719551508ce71
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((99 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt23 : (-518148265432765605625 : Int) * (13293520681372026031317311 : Int) * (((99 * 2 ^ 160 : Nat) : Int) : Int) = (-6888014682547511636224327860491716311461474375 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS002G001082F04AtanDown ^ 2)) * q11EdgeS002G001082F04AtanH4) = N3.frac (-6888014682547511636224327860491716311461474375) (((99 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((99 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt27 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt28 : ((1 : Int) * ((99 * 2 ^ 160 : Nat) : Int) + (-6888014682547511636224327860491716311461474375 : Int) * 7) * (((693 * 2 ^ 160 : Nat) : Int) : Int) = (144640445992981556320711228143888576931757091433999 : Int) * 7 * ((99 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS002G001082F04AtanDown ^ 2)) * q11EdgeS002G001082F04AtanH4)) = N3.frac (144640445992981556320711228143888576931757091433999) (((693 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt31 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt32 : (144640445992981556320711228143888576931757091433999 : Int) * ((693 * 2 ^ 160 : Nat) : Int) = (144640445992981556320711228143888576931757091433999 : Int) * ((693 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS002G001082F04AtanDown ^ 2)) * q11EdgeS002G001082F04AtanH4)) = q11EdgeS002G001082F04AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G001082F04AtanDown ^ 2) 3 2 q11EdgeS002G001082F04AtanH4 q11EdgeS002G001082F04AtanH3 q11EdgeS002G001082F04AtanH4_exact hBridge33
private theorem root158SharedFracBridge_291bba8bacd8c733 : q11EdgeS002G001082F04AtanH2 = N3.frac (1224050289910406915372262172644095718079101658309972116949115307111032282893) (((3465 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS002G001082F04AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G001082F04AtanH2_exact : hsum (-q11EdgeS002G001082F04AtanDown ^ 2) 2 4 = q11EdgeS002G001082F04AtanH2 := by
  have hBridge1 : q11EdgeS002G001082F04AtanDown = N3.frac (22762870325) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (22762870325 : Int) * (22762870325 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (518148265432765605625 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS002G001082F04AtanDown * q11EdgeS002G001082F04AtanDown) = N3.frac (518148265432765605625) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G001082F04AtanDown ^ 2) = (q11EdgeS002G001082F04AtanDown * q11EdgeS002G001082F04AtanDown) := pow_two q11EdgeS002G001082F04AtanDown
  have hBridge8 : (q11EdgeS002G001082F04AtanDown ^ 2) = N3.frac (518148265432765605625) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G001082F04AtanDown ^ 2)) = N3.frac (-518148265432765605625) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (518148265432765605625) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G001082F04AtanH2 = N3.frac (1224050289910406915372262172644095718079101658309972116949115307111032282893) (((3465 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_291bba8bacd8c733
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G001082F04AtanH3 = N3.frac (144640445992981556320711228143888576931757091433999) (((693 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_7ed6c95a08ea7d0a
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt22 : (((693 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt23 : (-518148265432765605625 : Int) * (144640445992981556320711228143888576931757091433999 : Int) * (((693 * 2 ^ 240 : Nat) : Int) : Int) = (-74945196202685005792599074149362677868936444966364205831558076950644375 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((693 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS002G001082F04AtanDown ^ 2)) * q11EdgeS002G001082F04AtanH3) = N3.frac (-74945196202685005792599074149362677868936444966364205831558076950644375) (((693 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((693 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt27 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((693 * 2 ^ 240 : Nat) : Int) + (-74945196202685005792599074149362677868936444966364205831558076950644375 : Int) * 5) * (((3465 * 2 ^ 240 : Nat) : Int) : Int) = (1224050289910406915372262172644095718079101658309972116949115307111032282893 : Int) * 5 * ((693 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS002G001082F04AtanDown ^ 2)) * q11EdgeS002G001082F04AtanH3)) = N3.frac (1224050289910406915372262172644095718079101658309972116949115307111032282893) (((3465 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (1224050289910406915372262172644095718079101658309972116949115307111032282893 : Int) * ((3465 * 2 ^ 240 : Nat) : Int) = (1224050289910406915372262172644095718079101658309972116949115307111032282893 : Int) * ((3465 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS002G001082F04AtanDown ^ 2)) * q11EdgeS002G001082F04AtanH3)) = q11EdgeS002G001082F04AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G001082F04AtanDown ^ 2) 2 3 q11EdgeS002G001082F04AtanH3 q11EdgeS002G001082F04AtanH2 q11EdgeS002G001082F04AtanH3_exact hBridge33
private theorem root158SharedFracBridge_74863a1adf68f0b9 : q11EdgeS002G001082F04AtanH1 = N3.frac (493286157390826318790515479415246151709167301454781408542684607789566182504741994878170218987934431) (((693 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS002G001082F04AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G001082F04AtanH1_exact : hsum (-q11EdgeS002G001082F04AtanDown ^ 2) 1 5 = q11EdgeS002G001082F04AtanH1 := by
  have hBridge1 : q11EdgeS002G001082F04AtanDown = N3.frac (22762870325) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (22762870325 : Int) * (22762870325 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (518148265432765605625 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS002G001082F04AtanDown * q11EdgeS002G001082F04AtanDown) = N3.frac (518148265432765605625) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G001082F04AtanDown ^ 2) = (q11EdgeS002G001082F04AtanDown * q11EdgeS002G001082F04AtanDown) := pow_two q11EdgeS002G001082F04AtanDown
  have hBridge8 : (q11EdgeS002G001082F04AtanDown ^ 2) = N3.frac (518148265432765605625) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G001082F04AtanDown ^ 2)) = N3.frac (-518148265432765605625) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (518148265432765605625) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G001082F04AtanH1 = N3.frac (493286157390826318790515479415246151709167301454781408542684607789566182504741994878170218987934431) (((693 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_74863a1adf68f0b9
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G001082F04AtanH2 = N3.frac (1224050289910406915372262172644095718079101658309972116949115307111032282893) (((3465 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_291bba8bacd8c733
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((693 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt23 : (-518148265432765605625 : Int) * (1224050289910406915372262172644095718079101658309972116949115307111032282893 : Int) * (((693 * 2 ^ 320 : Nat) : Int) : Int) = (-126847906903910242734534709920386764057443209605381315082003617366574150585972177134023094414625 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((3465 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS002G001082F04AtanDown ^ 2)) * q11EdgeS002G001082F04AtanH2) = N3.frac (-126847906903910242734534709920386764057443209605381315082003617366574150585972177134023094414625) (((693 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((693 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt27 : (((693 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt28 : ((1 : Int) * ((693 * 2 ^ 320 : Nat) : Int) + (-126847906903910242734534709920386764057443209605381315082003617366574150585972177134023094414625 : Int) * 3) * (((693 * 2 ^ 320 : Nat) : Int) : Int) = (493286157390826318790515479415246151709167301454781408542684607789566182504741994878170218987934431 : Int) * 3 * ((693 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS002G001082F04AtanDown ^ 2)) * q11EdgeS002G001082F04AtanH2)) = N3.frac (493286157390826318790515479415246151709167301454781408542684607789566182504741994878170218987934431) (((693 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((693 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt31 : (((693 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt32 : (493286157390826318790515479415246151709167301454781408542684607789566182504741994878170218987934431 : Int) * ((693 * 2 ^ 320 : Nat) : Int) = (493286157390826318790515479415246151709167301454781408542684607789566182504741994878170218987934431 : Int) * ((693 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS002G001082F04AtanDown ^ 2)) * q11EdgeS002G001082F04AtanH2)) = q11EdgeS002G001082F04AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G001082F04AtanDown ^ 2) 1 4 q11EdgeS002G001082F04AtanH2 q11EdgeS002G001082F04AtanH1 q11EdgeS002G001082F04AtanH2_exact hBridge33
private theorem root158SharedFracBridge_cb1e326ccc0ca00c : q11EdgeS002G001082F04AtanH0 = N3.frac (1789243570147413601764904673682302009153475006387105499012777760454880467402150025257897783088944426920812333643514508135193) (((693 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS002G001082F04AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G001082F04AtanH0_exact : hsum (-q11EdgeS002G001082F04AtanDown ^ 2) 0 6 = q11EdgeS002G001082F04AtanH0 := by
  have hBridge1 : q11EdgeS002G001082F04AtanDown = N3.frac (22762870325) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (22762870325 : Int) * (22762870325 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (518148265432765605625 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS002G001082F04AtanDown * q11EdgeS002G001082F04AtanDown) = N3.frac (518148265432765605625) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G001082F04AtanDown ^ 2) = (q11EdgeS002G001082F04AtanDown * q11EdgeS002G001082F04AtanDown) := pow_two q11EdgeS002G001082F04AtanDown
  have hBridge8 : (q11EdgeS002G001082F04AtanDown ^ 2) = N3.frac (518148265432765605625) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G001082F04AtanDown ^ 2)) = N3.frac (-518148265432765605625) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (518148265432765605625) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G001082F04AtanH0 = N3.frac (1789243570147413601764904673682302009153475006387105499012777760454880467402150025257897783088944426920812333643514508135193) (((693 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_cb1e326ccc0ca00c
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G001082F04AtanH1 = N3.frac (493286157390826318790515479415246151709167301454781408542684607789566182504741994878170218987934431) (((693 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_74863a1adf68f0b9
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((693 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt22 : (((693 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt23 : (-518148265432765605625 : Int) * (493286157390826318790515479415246151709167301454781408542684607789566182504741994878170218987934431 : Int) * (((693 * 2 ^ 400 : Nat) : Int) : Int) = (-255595366814050866647312515785219757011108043546395378869173627788334655520922620446446734191090264268564533599504774375 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((693 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS002G001082F04AtanDown ^ 2)) * q11EdgeS002G001082F04AtanH1) = N3.frac (-255595366814050866647312515785219757011108043546395378869173627788334655520922620446446734191090264268564533599504774375) (((693 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((693 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt27 : (((693 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt28 : ((1 : Int) * ((693 * 2 ^ 400 : Nat) : Int) + (-255595366814050866647312515785219757011108043546395378869173627788334655520922620446446734191090264268564533599504774375 : Int) * 1) * (((693 * 2 ^ 400 : Nat) : Int) : Int) = (1789243570147413601764904673682302009153475006387105499012777760454880467402150025257897783088944426920812333643514508135193 : Int) * 1 * ((693 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS002G001082F04AtanDown ^ 2)) * q11EdgeS002G001082F04AtanH1)) = N3.frac (1789243570147413601764904673682302009153475006387105499012777760454880467402150025257897783088944426920812333643514508135193) (((693 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((693 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt31 : (((693 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt32 : (1789243570147413601764904673682302009153475006387105499012777760454880467402150025257897783088944426920812333643514508135193 : Int) * ((693 * 2 ^ 400 : Nat) : Int) = (1789243570147413601764904673682302009153475006387105499012777760454880467402150025257897783088944426920812333643514508135193 : Int) * ((693 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS002G001082F04AtanDown ^ 2)) * q11EdgeS002G001082F04AtanH1)) = q11EdgeS002G001082F04AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G001082F04AtanDown ^ 2) 0 5 q11EdgeS002G001082F04AtanH1 q11EdgeS002G001082F04AtanH0 q11EdgeS002G001082F04AtanH1_exact hBridge33
theorem q11EdgeS002G001082F04AtanP0_exact : (q11EdgeS002G001082F04AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS002G001082F04AtanP0 := by
  have hBridge1 : q11EdgeS002G001082F04AtanP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS002G001082F04AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_e631812c8a849c09 : q11EdgeS002G001082F04AtanP1 = N3.frac (518148265432765605625) (((1 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS002G001082F04AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G001082F04AtanP1_exact : (q11EdgeS002G001082F04AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS002G001082F04AtanP1 := by
  have hBridge1 : q11EdgeS002G001082F04AtanP1 = N3.frac (518148265432765605625) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_e631812c8a849c09
  have hBridge2 : q11EdgeS002G001082F04AtanP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS002G001082F04AtanDown = N3.frac (22762870325) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (22762870325 : Int) * (22762870325 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (518148265432765605625 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS002G001082F04AtanDown * q11EdgeS002G001082F04AtanDown) = N3.frac (518148265432765605625) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G001082F04AtanDown ^ 2) = (q11EdgeS002G001082F04AtanDown * q11EdgeS002G001082F04AtanDown) := pow_two q11EdgeS002G001082F04AtanDown
  have hBridge10 : (q11EdgeS002G001082F04AtanDown ^ 2) = N3.frac (518148265432765605625) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (518148265432765605625 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (518148265432765605625 : Int) * 1 * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G001082F04AtanP0 * (q11EdgeS002G001082F04AtanDown ^ 2)) = N3.frac (518148265432765605625) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (518148265432765605625 : Int) * ((1 * 2 ^ 80 : Nat) : Int) = (518148265432765605625 : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G001082F04AtanP0 * (q11EdgeS002G001082F04AtanDown ^ 2)) = q11EdgeS002G001082F04AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G001082F04AtanDown ^ 2) 0 q11EdgeS002G001082F04AtanP0 q11EdgeS002G001082F04AtanP1 q11EdgeS002G001082F04AtanP0_exact hBridge19
private theorem root158SharedFracBridge_0eca262f6d951232 : q11EdgeS002G001082F04AtanP2 = N3.frac (268477624970983720599822050661973031640625) (((1 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS002G001082F04AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G001082F04AtanP2_exact : (q11EdgeS002G001082F04AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS002G001082F04AtanP2 := by
  have hBridge1 : q11EdgeS002G001082F04AtanP2 = N3.frac (268477624970983720599822050661973031640625) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_0eca262f6d951232
  have hBridge2 : q11EdgeS002G001082F04AtanP1 = N3.frac (518148265432765605625) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_e631812c8a849c09
  have hBridge3 : q11EdgeS002G001082F04AtanDown = N3.frac (22762870325) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (22762870325 : Int) * (22762870325 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (518148265432765605625 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS002G001082F04AtanDown * q11EdgeS002G001082F04AtanDown) = N3.frac (518148265432765605625) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G001082F04AtanDown ^ 2) = (q11EdgeS002G001082F04AtanDown * q11EdgeS002G001082F04AtanDown) := pow_two q11EdgeS002G001082F04AtanDown
  have hBridge10 : (q11EdgeS002G001082F04AtanDown ^ 2) = N3.frac (518148265432765605625) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (518148265432765605625 : Int) * (518148265432765605625 : Int) * (((1 * 2 ^ 160 : Nat) : Int) : Int) = (268477624970983720599822050661973031640625 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G001082F04AtanP1 * (q11EdgeS002G001082F04AtanDown ^ 2)) = N3.frac (268477624970983720599822050661973031640625) (((1 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (268477624970983720599822050661973031640625 : Int) * ((1 * 2 ^ 160 : Nat) : Int) = (268477624970983720599822050661973031640625 : Int) * ((1 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G001082F04AtanP1 * (q11EdgeS002G001082F04AtanDown ^ 2)) = q11EdgeS002G001082F04AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G001082F04AtanDown ^ 2) 1 q11EdgeS002G001082F04AtanP1 q11EdgeS002G001082F04AtanP2 q11EdgeS002G001082F04AtanP1_exact hBridge19
private theorem root158SharedFracBridge_58e862db1cb8df93 : q11EdgeS002G001082F04AtanP3 = N3.frac (139111215686223772139371947756641205843338138460997365478515625) (((1 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS002G001082F04AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G001082F04AtanP3_exact : (q11EdgeS002G001082F04AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS002G001082F04AtanP3 := by
  have hBridge1 : q11EdgeS002G001082F04AtanP3 = N3.frac (139111215686223772139371947756641205843338138460997365478515625) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_58e862db1cb8df93
  have hBridge2 : q11EdgeS002G001082F04AtanP2 = N3.frac (268477624970983720599822050661973031640625) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_0eca262f6d951232
  have hBridge3 : q11EdgeS002G001082F04AtanDown = N3.frac (22762870325) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (22762870325 : Int) * (22762870325 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (518148265432765605625 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS002G001082F04AtanDown * q11EdgeS002G001082F04AtanDown) = N3.frac (518148265432765605625) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G001082F04AtanDown ^ 2) = (q11EdgeS002G001082F04AtanDown * q11EdgeS002G001082F04AtanDown) := pow_two q11EdgeS002G001082F04AtanDown
  have hBridge10 : (q11EdgeS002G001082F04AtanDown ^ 2) = N3.frac (518148265432765605625) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (268477624970983720599822050661973031640625 : Int) * (518148265432765605625 : Int) * (((1 * 2 ^ 240 : Nat) : Int) : Int) = (139111215686223772139371947756641205843338138460997365478515625 : Int) * ((1 * 2 ^ 160 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G001082F04AtanP2 * (q11EdgeS002G001082F04AtanDown ^ 2)) = N3.frac (139111215686223772139371947756641205843338138460997365478515625) (((1 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (139111215686223772139371947756641205843338138460997365478515625 : Int) * ((1 * 2 ^ 240 : Nat) : Int) = (139111215686223772139371947756641205843338138460997365478515625 : Int) * ((1 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G001082F04AtanP2 * (q11EdgeS002G001082F04AtanDown ^ 2)) = q11EdgeS002G001082F04AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G001082F04AtanDown ^ 2) 2 q11EdgeS002G001082F04AtanP2 q11EdgeS002G001082F04AtanP3 q11EdgeS002G001082F04AtanP2_exact hBridge19
private theorem root158SharedFracBridge_dd4fa6d7a1a125b1 : q11EdgeS002G001082F04AtanP4 = N3.frac (72080235110060181441449543638941585913272209814518073454997396181979907379150390625) (((1 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS002G001082F04AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G001082F04AtanP4_exact : (q11EdgeS002G001082F04AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS002G001082F04AtanP4 := by
  have hBridge1 : q11EdgeS002G001082F04AtanP4 = N3.frac (72080235110060181441449543638941585913272209814518073454997396181979907379150390625) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_dd4fa6d7a1a125b1
  have hBridge2 : q11EdgeS002G001082F04AtanP3 = N3.frac (139111215686223772139371947756641205843338138460997365478515625) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_58e862db1cb8df93
  have hBridge3 : q11EdgeS002G001082F04AtanDown = N3.frac (22762870325) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (22762870325 : Int) * (22762870325 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (518148265432765605625 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS002G001082F04AtanDown * q11EdgeS002G001082F04AtanDown) = N3.frac (518148265432765605625) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G001082F04AtanDown ^ 2) = (q11EdgeS002G001082F04AtanDown * q11EdgeS002G001082F04AtanDown) := pow_two q11EdgeS002G001082F04AtanDown
  have hBridge10 : (q11EdgeS002G001082F04AtanDown ^ 2) = N3.frac (518148265432765605625) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (139111215686223772139371947756641205843338138460997365478515625 : Int) * (518148265432765605625 : Int) * (((1 * 2 ^ 320 : Nat) : Int) : Int) = (72080235110060181441449543638941585913272209814518073454997396181979907379150390625 : Int) * ((1 * 2 ^ 240 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G001082F04AtanP3 * (q11EdgeS002G001082F04AtanDown ^ 2)) = N3.frac (72080235110060181441449543638941585913272209814518073454997396181979907379150390625) (((1 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (72080235110060181441449543638941585913272209814518073454997396181979907379150390625 : Int) * ((1 * 2 ^ 320 : Nat) : Int) = (72080235110060181441449543638941585913272209814518073454997396181979907379150390625 : Int) * ((1 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G001082F04AtanP3 * (q11EdgeS002G001082F04AtanDown ^ 2)) = q11EdgeS002G001082F04AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G001082F04AtanDown ^ 2) 3 q11EdgeS002G001082F04AtanP3 q11EdgeS002G001082F04AtanP4 q11EdgeS002G001082F04AtanP3_exact hBridge19
private theorem root158SharedFracBridge_9b6824aa8446671f : q11EdgeS002G001082F04AtanP5 = N3.frac (37348248794263613660469863073265666408096857749863728177711439387470697614860069404935440921783447265625) (((1 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS002G001082F04AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G001082F04AtanP5_exact : (q11EdgeS002G001082F04AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS002G001082F04AtanP5 := by
  have hBridge1 : q11EdgeS002G001082F04AtanP5 = N3.frac (37348248794263613660469863073265666408096857749863728177711439387470697614860069404935440921783447265625) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_9b6824aa8446671f
  have hBridge2 : q11EdgeS002G001082F04AtanP4 = N3.frac (72080235110060181441449543638941585913272209814518073454997396181979907379150390625) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_dd4fa6d7a1a125b1
  have hBridge3 : q11EdgeS002G001082F04AtanDown = N3.frac (22762870325) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (22762870325 : Int) * (22762870325 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (518148265432765605625 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS002G001082F04AtanDown * q11EdgeS002G001082F04AtanDown) = N3.frac (518148265432765605625) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G001082F04AtanDown ^ 2) = (q11EdgeS002G001082F04AtanDown * q11EdgeS002G001082F04AtanDown) := pow_two q11EdgeS002G001082F04AtanDown
  have hBridge10 : (q11EdgeS002G001082F04AtanDown ^ 2) = N3.frac (518148265432765605625) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (72080235110060181441449543638941585913272209814518073454997396181979907379150390625 : Int) * (518148265432765605625 : Int) * (((1 * 2 ^ 400 : Nat) : Int) : Int) = (37348248794263613660469863073265666408096857749863728177711439387470697614860069404935440921783447265625 : Int) * ((1 * 2 ^ 320 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G001082F04AtanP4 * (q11EdgeS002G001082F04AtanDown ^ 2)) = N3.frac (37348248794263613660469863073265666408096857749863728177711439387470697614860069404935440921783447265625) (((1 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (37348248794263613660469863073265666408096857749863728177711439387470697614860069404935440921783447265625 : Int) * ((1 * 2 ^ 400 : Nat) : Int) = (37348248794263613660469863073265666408096857749863728177711439387470697614860069404935440921783447265625 : Int) * ((1 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G001082F04AtanP4 * (q11EdgeS002G001082F04AtanDown ^ 2)) = q11EdgeS002G001082F04AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G001082F04AtanDown ^ 2) 4 q11EdgeS002G001082F04AtanP4 q11EdgeS002G001082F04AtanP5 q11EdgeS002G001082F04AtanP4_exact hBridge19
private theorem root158SharedFracBridge_ea7129244c1aa63c : q11EdgeS002G001082F04AtanP6 = N3.frac (19351930329699070879285427427874436348386808664662949789492045075318273400488618670183042086288513360944609701633453369140625) (((1 * 2 ^ 480 : Nat) : Int)) := by simp only [q11EdgeS002G001082F04AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G001082F04AtanP6_exact : (q11EdgeS002G001082F04AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS002G001082F04AtanP6 := by
  have hBridge1 : q11EdgeS002G001082F04AtanP6 = N3.frac (19351930329699070879285427427874436348386808664662949789492045075318273400488618670183042086288513360944609701633453369140625) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_ea7129244c1aa63c
  have hBridge2 : q11EdgeS002G001082F04AtanP5 = N3.frac (37348248794263613660469863073265666408096857749863728177711439387470697614860069404935440921783447265625) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_9b6824aa8446671f
  have hBridge3 : q11EdgeS002G001082F04AtanDown = N3.frac (22762870325) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (22762870325 : Int) * (22762870325 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (518148265432765605625 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS002G001082F04AtanDown * q11EdgeS002G001082F04AtanDown) = N3.frac (518148265432765605625) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G001082F04AtanDown ^ 2) = (q11EdgeS002G001082F04AtanDown * q11EdgeS002G001082F04AtanDown) := pow_two q11EdgeS002G001082F04AtanDown
  have hBridge10 : (q11EdgeS002G001082F04AtanDown ^ 2) = N3.frac (518148265432765605625) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (37348248794263613660469863073265666408096857749863728177711439387470697614860069404935440921783447265625 : Int) * (518148265432765605625 : Int) * (((1 * 2 ^ 480 : Nat) : Int) : Int) = (19351930329699070879285427427874436348386808664662949789492045075318273400488618670183042086288513360944609701633453369140625 : Int) * ((1 * 2 ^ 400 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G001082F04AtanP5 * (q11EdgeS002G001082F04AtanDown ^ 2)) = N3.frac (19351930329699070879285427427874436348386808664662949789492045075318273400488618670183042086288513360944609701633453369140625) (((1 * 2 ^ 480 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (19351930329699070879285427427874436348386808664662949789492045075318273400488618670183042086288513360944609701633453369140625 : Int) * ((1 * 2 ^ 480 : Nat) : Int) = (19351930329699070879285427427874436348386808664662949789492045075318273400488618670183042086288513360944609701633453369140625 : Int) * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G001082F04AtanP5 * (q11EdgeS002G001082F04AtanDown ^ 2)) = q11EdgeS002G001082F04AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G001082F04AtanDown ^ 2) 5 q11EdgeS002G001082F04AtanP5 q11EdgeS002G001082F04AtanP6 q11EdgeS002G001082F04AtanP5_exact hBridge19
def q11EdgeS002G001082F04AtanSeries : QI := ⟨((49237516872404532951878057642870398744578935234770064290922237518820199725407602338585668346243179867404833253090129884618789687744479015127609999917639971475 : Rat) / (693 * 2 ^ 520)), ((49237516874567904697294004920460757700450495397553783193157015025728979533992893272738579402194879061192514899565393425253515702735823128908512459430309219693 : Rat) / (693 * 2 ^ 520))⟩
def q11EdgeS002G001082F04AtanShifted : QI := ⟨((49237516872404532951878057642870398744578935234770064290922237518820199725407602338585668346243179867404833253090129884618789687744479015127609999917639971475 : Rat) / (693 * 2 ^ 520)), ((49237516874567904697294004920460757700450495397553783193157015025728979533992893272738579402194879061192514899565393425253515702735823128908512459430309219693 : Rat) / (693 * 2 ^ 520))⟩
def q11EdgeS002G001082F04AtanPositive : QI := ⟨((351633159528548939753472614581028764098538746792974974289061012903445725633113918507105325905742503908226927135912818161306420220039385154954380825042007647913336287176495139 : Rat) / (66089630126953125 * 2 ^ 520)), ((351633159528755254961651059369367104885193953787717580704919670183834277004722766971803341559466043098909339876994173595450716091247298048281160791751352352886870347083870173 : Rat) / (66089630126953125 * 2 ^ 520))⟩
def q11EdgeS002G001082F04AtanValue : QI := ⟨((106521825443 : Rat) / 68719476736), ((852174603545 : Rat) / 549755813888)⟩
private theorem root158SharedFracBridge_ed45de14864a6072 : q11EdgeS002G001082F04AtanSeries.lo = N3.frac (49237516872404532951878057642870398744578935234770064290922237518820199725407602338585668346243179867404833253090129884618789687744479015127609999917639971475) (((693 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS002G001082F04AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_e46185bcbca4f4fd : q11EdgeS002G001082F04AtanSeries.hi = N3.frac (49237516874567904697294004920460757700450495397553783193157015025728979533992893272738579402194879061192514899565393425253515702735823128908512459430309219693) (((693 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS002G001082F04AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G001082F04AtanSeries_exact : atser q11EdgeS002G001082F04AtanRatio = q11EdgeS002G001082F04AtanSeries := by
  refine q11Atser082_exact q11EdgeS002G001082F04AtanRatio q11EdgeS002G001082F04AtanDown q11EdgeS002G001082F04AtanUp q11EdgeS002G001082F04AtanH0 q11EdgeS002G001082F04AtanP6 q11EdgeS002G001082F04AtanSeries
    q11EdgeS002G001082F04AtanDown_exact q11EdgeS002G001082F04AtanUp_exact q11EdgeS002G001082F04AtanH0_exact q11EdgeS002G001082F04AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G001082F04AtanDown = N3.frac (22762870325) (1099511627776) := rfl
  have hBridge5 : q11EdgeS002G001082F04AtanUp = N3.frac (11381435163) (549755813888) := rfl
  have hBridge6 : q11EdgeS002G001082F04AtanH0 = N3.frac (1789243570147413601764904673682302009153475006387105499012777760454880467402150025257897783088944426920812333643514508135193) (((693 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_cb1e326ccc0ca00c
  have hBridge7 : q11EdgeS002G001082F04AtanP6 = N3.frac (19351930329699070879285427427874436348386808664662949789492045075318273400488618670183042086288513360944609701633453369140625) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_ea7129244c1aa63c
  have hInt8 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt9 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt10 : (0 : Int) * 1099511627776 ≤ (22762870325 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 22762870325 rfl
  have hBridge11 : (0 : Rat) ≤ q11EdgeS002G001082F04AtanDown := by simpa only [hBridge1, hBridge4] using N3.le hInt8 hInt9 hInt10
  have hInt12 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((693 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt14 : (((693 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt15 : (22762870325 : Int) * (1789243570147413601764904673682302009153475006387105499012777760454880467402150025257897783088944426920812333643514508135193 : Int) * (((693 * 2 ^ 440 : Nat) : Int) : Int) = (40728319367105616951115716223016680881847514593518229226122275679278357092850530651141001918558619931129890194387955525937555827847725 : Int) * 1099511627776 * ((693 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS002G001082F04AtanDown * q11EdgeS002G001082F04AtanH0) = N3.frac (40728319367105616951115716223016680881847514593518229226122275679278357092850530651141001918558619931129890194387955525937555827847725) (((693 * 2 ^ 440 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hInt17 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt19 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (22762870325 : Int) * (19351930329699070879285427427874436348386808664662949789492045075318273400488618670183042086288513360944609701633453369140625 : Int) * (((1 * 2 ^ 520 : Nat) : Int) : Int) = (440505480633374446698157913202904084980795448574309135890193469668524715518219218427750531024202890172212070146019239723682403564453125 : Int) * 1099511627776 * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge21 : (q11EdgeS002G001082F04AtanDown * q11EdgeS002G001082F04AtanP6) = N3.frac (440505480633374446698157913202904084980795448574309135890193469668524715518219218427750531024202890172212070146019239723682403564453125) (((1 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt23 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt26 : (13 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (440505480633374446698157913202904084980795448574309135890193469668524715518219218427750531024202890172212070146019239723682403564453125 : Int) * 1 * (((1 * 2 ^ 520 : Nat) : Int) : Int) = (33885036971798034361396762554069544998522726813408395068476420743732670424478401417519271617246376167093236165078403055667877197265625 : Int) * ((1 * 2 ^ 520 : Nat) : Int) * (13 : Int) := rfl
  have hBridge28 : ((q11EdgeS002G001082F04AtanDown * q11EdgeS002G001082F04AtanP6) / (13 : Rat)) = N3.frac (33885036971798034361396762554069544998522726813408395068476420743732670424478401417519271617246376167093236165078403055667877197265625) (((1 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge21 hBridge22).trans (N3.div hInt23 hInt26 hInt24 hInt25 hInt27)
  have hInt29 : (((693 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt30 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt31 : (((693 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt32 : ((40728319367105616951115716223016680881847514593518229226122275679278357092850530651141001918558619931129890194387955525937555827847725 : Int) * ((1 * 2 ^ 520 : Nat) : Int) - (33885036971798034361396762554069544998522726813408395068476420743732670424478401417519271617246376167093236165078403055667877197265625 : Int) * ((693 * 2 ^ 440 : Nat) : Int)) * (((693 * 2 ^ 520 : Nat) : Int) : Int) = (49237516872404532951878057642870398744578935234770064290922237518820199725407602338585668346243179867404833253090129884618789687744479015127609999917639971475 : Int) * ((693 * 2 ^ 440 : Nat) : Int) * ((1 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge33 : ((q11EdgeS002G001082F04AtanDown * q11EdgeS002G001082F04AtanH0) - ((q11EdgeS002G001082F04AtanDown * q11EdgeS002G001082F04AtanP6) / (13 : Rat))) = N3.frac (49237516872404532951878057642870398744578935234770064290922237518820199725407602338585668346243179867404833253090129884618789687744479015127609999917639971475) (((693 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge28).trans (N3.sub hInt29 hInt30 hInt31 hInt32)
  have hInt34 : (((693 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt35 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt36 : (((693 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt37 : ((40728319367105616951115716223016680881847514593518229226122275679278357092850530651141001918558619931129890194387955525937555827847725 : Int) * ((1 * 2 ^ 520 : Nat) : Int) + (33885036971798034361396762554069544998522726813408395068476420743732670424478401417519271617246376167093236165078403055667877197265625 : Int) * ((693 * 2 ^ 440 : Nat) : Int)) * (((693 * 2 ^ 520 : Nat) : Int) : Int) = (49237516872404532951925022304113310820203831147670004680290190018183583760972510657736481827451506931769514963551633361986380913069277681762765677713050127725 : Int) * ((693 * 2 ^ 440 : Nat) : Int) * ((1 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge38 : ((q11EdgeS002G001082F04AtanDown * q11EdgeS002G001082F04AtanH0) + ((q11EdgeS002G001082F04AtanDown * q11EdgeS002G001082F04AtanP6) / (13 : Rat))) = N3.frac (49237516872404532951925022304113310820203831147670004680290190018183583760972510657736481827451506931769514963551633361986380913069277681762765677713050127725) (((693 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge28).trans (N3.add hInt34 hInt35 hInt36 hInt37)
  have hInt39 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((11381435163 : Int) * 1099511627776 - (22762870325 : Int) * 549755813888) * (1099511627776 : Int) = (1 : Int) * 549755813888 * 1099511627776 := rfl
  have hBridge43 : (q11EdgeS002G001082F04AtanUp - q11EdgeS002G001082F04AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (((693 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt45 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (((693 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt47 : ((49237516872404532951925022304113310820203831147670004680290190018183583760972510657736481827451506931769514963551633361986380913069277681762765677713050127725 : Int) * 1099511627776 + (1 : Int) * ((693 * 2 ^ 520 : Nat) : Int)) * (((693 * 2 ^ 520 : Nat) : Int) : Int) = (49237516874567904697294004920460757700450495397553783193157015025728979533992893272738579402194879061192514899565393425253515702735823128908512459430309219693 : Int) * ((693 * 2 ^ 520 : Nat) : Int) * 1099511627776 := rfl
  have hBridge48 : (((q11EdgeS002G001082F04AtanDown * q11EdgeS002G001082F04AtanH0) + ((q11EdgeS002G001082F04AtanDown * q11EdgeS002G001082F04AtanP6) / (13 : Rat))) + (q11EdgeS002G001082F04AtanUp - q11EdgeS002G001082F04AtanDown)) = N3.frac (49237516874567904697294004920460757700450495397553783193157015025728979533992893272738579402194879061192514899565393425253515702735823128908512459430309219693) (((693 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge38 hBridge43).trans (N3.add hInt44 hInt45 hInt46 hInt47)
  have hInt49 : (2 : Nat) * 6 + 1 = 13 := rfl
  have hBridge50 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt49
  have hBridge51 : q11EdgeS002G001082F04AtanSeries.lo = N3.frac (49237516872404532951878057642870398744578935234770064290922237518820199725407602338585668346243179867404833253090129884618789687744479015127609999917639971475) (((693 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_ed45de14864a6072
  have hBridge52 : q11EdgeS002G001082F04AtanSeries.hi = N3.frac (49237516874567904697294004920460757700450495397553783193157015025728979533992893272738579402194879061192514899565393425253515702735823128908512459430309219693) (((693 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_e46185bcbca4f4fd
  have hInt53 : (((693 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt54 : (((693 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt55 : (49237516872404532951878057642870398744578935234770064290922237518820199725407602338585668346243179867404833253090129884618789687744479015127609999917639971475 : Int) * ((693 * 2 ^ 520 : Nat) : Int) = (49237516872404532951878057642870398744578935234770064290922237518820199725407602338585668346243179867404833253090129884618789687744479015127609999917639971475 : Int) * ((693 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge56 : ((q11EdgeS002G001082F04AtanDown * q11EdgeS002G001082F04AtanH0) - ((q11EdgeS002G001082F04AtanDown * q11EdgeS002G001082F04AtanP6) / (13 : Rat))) = q11EdgeS002G001082F04AtanSeries.lo := by simpa only [hBridge33, hBridge51] using N3.eq hInt53 hInt54 hInt55
  have hInt57 : (((693 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt58 : (((693 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt59 : (49237516874567904697294004920460757700450495397553783193157015025728979533992893272738579402194879061192514899565393425253515702735823128908512459430309219693 : Int) * ((693 * 2 ^ 520 : Nat) : Int) = (49237516874567904697294004920460757700450495397553783193157015025728979533992893272738579402194879061192514899565393425253515702735823128908512459430309219693 : Int) * ((693 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge60 : (((q11EdgeS002G001082F04AtanDown * q11EdgeS002G001082F04AtanH0) + ((q11EdgeS002G001082F04AtanDown * q11EdgeS002G001082F04AtanP6) / (13 : Rat))) + (q11EdgeS002G001082F04AtanUp - q11EdgeS002G001082F04AtanDown)) = q11EdgeS002G001082F04AtanSeries.hi := by simpa only [hBridge48, hBridge52] using N3.eq hInt57 hInt58 hInt59
  simp only [q11QIFields082, q11AtserFinish082, abs_of_nonneg hBridge11, nAtan, hBridge50]
  exact ⟨hBridge56, hBridge60⟩
private theorem root158SharedFracBridge_4e3c31ce7fd4cc67 : q11EdgeS002G001082F04AtanShifted.lo = N3.frac (49237516872404532951878057642870398744578935234770064290922237518820199725407602338585668346243179867404833253090129884618789687744479015127609999917639971475) (((693 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS002G001082F04AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_f0d71f0f2da5fbd7 : q11EdgeS002G001082F04AtanShifted.hi = N3.frac (49237516874567904697294004920460757700450495397553783193157015025728979533992893272738579402194879061192514899565393425253515702735823128908512459430309219693) (((693 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS002G001082F04AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G001082F04AtanShifted_exact : atanS q11EdgeS002G001082F04AtanReduced = q11EdgeS002G001082F04AtanShifted := by
  refine q11AtanS082_exact q11EdgeS002G001082F04AtanReduced q11EdgeS002G001082F04AtanRatio q11EdgeS002G001082F04AtanIndex q11EdgeS002G001082F04AtanSeries q11EdgeS002G001082F04AtanShifted
    q11EdgeS002G001082F04AtanIndex_exact q11EdgeS002G001082F04AtanRatio_exact q11EdgeS002G001082F04AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G001082F04AtanSeries.lo = N3.frac (49237516872404532951878057642870398744578935234770064290922237518820199725407602338585668346243179867404833253090129884618789687744479015127609999917639971475) (((693 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_ed45de14864a6072
  have hBridge5 : q11EdgeS002G001082F04AtanSeries.hi = N3.frac (49237516874567904697294004920460757700450495397553783193157015025728979533992893272738579402194879061192514899565393425253515702735823128908512459430309219693) (((693 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_e46185bcbca4f4fd
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (((693 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt8 : (((693 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt9 : ((0 : Int) * ((693 * 2 ^ 520 : Nat) : Int) + (49237516872404532951878057642870398744578935234770064290922237518820199725407602338585668346243179867404833253090129884618789687744479015127609999917639971475 : Int) * 1) * (((693 * 2 ^ 520 : Nat) : Int) : Int) = (49237516872404532951878057642870398744578935234770064290922237518820199725407602338585668346243179867404833253090129884618789687744479015127609999917639971475 : Int) * 1 * ((693 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge10 : ((0 : Rat) + q11EdgeS002G001082F04AtanSeries.lo) = N3.frac (49237516872404532951878057642870398744578935234770064290922237518820199725407602338585668346243179867404833253090129884618789687744479015127609999917639971475) (((693 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge4).trans (N3.add hInt6 hInt7 hInt8 hInt9)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((693 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt13 : (((693 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt14 : ((0 : Int) * ((693 * 2 ^ 520 : Nat) : Int) + (49237516874567904697294004920460757700450495397553783193157015025728979533992893272738579402194879061192514899565393425253515702735823128908512459430309219693 : Int) * 1) * (((693 * 2 ^ 520 : Nat) : Int) : Int) = (49237516874567904697294004920460757700450495397553783193157015025728979533992893272738579402194879061192514899565393425253515702735823128908512459430309219693 : Int) * 1 * ((693 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge15 : ((0 : Rat) + q11EdgeS002G001082F04AtanSeries.hi) = N3.frac (49237516874567904697294004920460757700450495397553783193157015025728979533992893272738579402194879061192514899565393425253515702735823128908512459430309219693) (((693 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge5).trans (N3.add hInt11 hInt12 hInt13 hInt14)
  have hBridge16 : q11EdgeS002G001082F04AtanShifted.lo = N3.frac (49237516872404532951878057642870398744578935234770064290922237518820199725407602338585668346243179867404833253090129884618789687744479015127609999917639971475) (((693 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_4e3c31ce7fd4cc67
  have hBridge17 : q11EdgeS002G001082F04AtanShifted.hi = N3.frac (49237516874567904697294004920460757700450495397553783193157015025728979533992893272738579402194879061192514899565393425253515702735823128908512459430309219693) (((693 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_f0d71f0f2da5fbd7
  have hInt18 : (((693 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt19 : (((693 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt20 : (49237516872404532951878057642870398744578935234770064290922237518820199725407602338585668346243179867404833253090129884618789687744479015127609999917639971475 : Int) * ((693 * 2 ^ 520 : Nat) : Int) = (49237516872404532951878057642870398744578935234770064290922237518820199725407602338585668346243179867404833253090129884618789687744479015127609999917639971475 : Int) * ((693 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge21 : ((0 : Rat) + q11EdgeS002G001082F04AtanSeries.lo) = q11EdgeS002G001082F04AtanShifted.lo := by simpa only [hBridge10, hBridge16] using N3.eq hInt18 hInt19 hInt20
  have hInt22 : (((693 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt23 : (((693 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt24 : (49237516874567904697294004920460757700450495397553783193157015025728979533992893272738579402194879061192514899565393425253515702735823128908512459430309219693 : Int) * ((693 * 2 ^ 520 : Nat) : Int) = (49237516874567904697294004920460757700450495397553783193157015025728979533992893272738579402194879061192514899565393425253515702735823128908512459430309219693 : Int) * ((693 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge25 : ((0 : Rat) + q11EdgeS002G001082F04AtanSeries.hi) = q11EdgeS002G001082F04AtanShifted.hi := by simpa only [hBridge15, hBridge17] using N3.eq hInt22 hInt23 hInt24
  simp only [q11QIFields082, q11EdgeS002G001082F04AtanIndex, atTab, add, pt]
  exact ⟨hBridge21, hBridge25⟩
private theorem root158SharedFracBridge_ec239c221bf52909 : q11EdgeS002G001082F04AtanPositive.lo = N3.frac (351633159528548939753472614581028764098538746792974974289061012903445725633113918507105325905742503908226927135912818161306420220039385154954380825042007647913336287176495139) (((66089630126953125 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS002G001082F04AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_d711ffaa14532939 : q11EdgeS002G001082F04AtanPositive.hi = N3.frac (351633159528755254961651059369367104885193953787717580704919670183834277004722766971803341559466043098909339876994173595450716091247298048281160791751352352886870347083870173) (((66089630126953125 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS002G001082F04AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G001082F04AtanPositive_exact : atanP q11EdgeS002G001082F04AtanMagnitude = q11EdgeS002G001082F04AtanPositive := by
  refine q11AtanP082_exact q11EdgeS002G001082F04AtanMagnitude q11EdgeS002G001082F04AtanReduced q11EdgeS002G001082F04AtanShifted q11EdgeS002G001082F04AtanPositive
    q11EdgeS002G001082F04AtanReduced_exact q11EdgeS002G001082F04AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G001082F04AtanMagnitude = N3.frac (34617205322269385990581) (716669961350000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (716669961350000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 716669961349999999999 rfl
  have hInt7 : (1 : Int) * 716669961350000000000 < (34617205322269385990581 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 33900535360919385990580 rfl
  have hBridge8 : (1 : Rat) < q11EdgeS002G001082F04AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS002G001082F04AtanShifted.lo = N3.frac (49237516872404532951878057642870398744578935234770064290922237518820199725407602338585668346243179867404833253090129884618789687744479015127609999917639971475) (((693 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_4e3c31ce7fd4cc67
  have hBridge24 : q11EdgeS002G001082F04AtanShifted.hi = N3.frac (49237516874567904697294004920460757700450495397553783193157015025728979533992893272738579402194879061192514899565393425253515702735823128908512459430309219693) (((693 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_f0d71f0f2da5fbd7
  have hInt25 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (((693 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt32 : (((66089630126953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 66089630126953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 66089630126953124)
  have hInt33 : ((157079632679489661923 : Int) * ((693 * 2 ^ 520 : Nat) : Int) - (49237516874567904697294004920460757700450495397553783193157015025728979533992893272738579402194879061192514899565393425253515702735823128908512459430309219693 : Int) * 100000000000000000000) * (((66089630126953125 * 2 ^ 520 : Nat) : Int) : Int) = (351633159528548939753472614581028764098538746792974974289061012903445725633113918507105325905742503908226927135912818161306420220039385154954380825042007647913336287176495139 : Int) * 100000000000000000000 * ((693 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS002G001082F04AtanShifted.hi) = N3.frac (351633159528548939753472614581028764098538746792974974289061012903445725633113918507105325905742503908226927135912818161306420220039385154954380825042007647913336287176495139) (((66089630126953125 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (((693 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt42 : (((66089630126953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 66089630126953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 66089630126953124)
  have hInt43 : ((314159265358979323847 : Int) * ((693 * 2 ^ 520 : Nat) : Int) - (49237516872404532951878057642870398744578935234770064290922237518820199725407602338585668346243179867404833253090129884618789687744479015127609999917639971475 : Int) * 200000000000000000000) * (((66089630126953125 * 2 ^ 520 : Nat) : Int) : Int) = (351633159528755254961651059369367104885193953787717580704919670183834277004722766971803341559466043098909339876994173595450716091247298048281160791751352352886870347083870173 : Int) * 200000000000000000000 * ((693 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS002G001082F04AtanShifted.lo) = N3.frac (351633159528755254961651059369367104885193953787717580704919670183834277004722766971803341559466043098909339876994173595450716091247298048281160791751352352886870347083870173) (((66089630126953125 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS002G001082F04AtanPositive.lo = N3.frac (351633159528548939753472614581028764098538746792974974289061012903445725633113918507105325905742503908226927135912818161306420220039385154954380825042007647913336287176495139) (((66089630126953125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_ec239c221bf52909
  have hBridge46 : q11EdgeS002G001082F04AtanPositive.hi = N3.frac (351633159528755254961651059369367104885193953787717580704919670183834277004722766971803341559466043098909339876994173595450716091247298048281160791751352352886870347083870173) (((66089630126953125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_d711ffaa14532939
  have hInt47 : (((66089630126953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 66089630126953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 66089630126953124)
  have hInt48 : (((66089630126953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 66089630126953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 66089630126953124)
  have hInt49 : (351633159528548939753472614581028764098538746792974974289061012903445725633113918507105325905742503908226927135912818161306420220039385154954380825042007647913336287176495139 : Int) * ((66089630126953125 * 2 ^ 520 : Nat) : Int) = (351633159528548939753472614581028764098538746792974974289061012903445725633113918507105325905742503908226927135912818161306420220039385154954380825042007647913336287176495139 : Int) * ((66089630126953125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS002G001082F04AtanShifted.hi) = q11EdgeS002G001082F04AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((66089630126953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 66089630126953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 66089630126953124)
  have hInt52 : (((66089630126953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 66089630126953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 66089630126953124)
  have hInt53 : (351633159528755254961651059369367104885193953787717580704919670183834277004722766971803341559466043098909339876994173595450716091247298048281160791751352352886870347083870173 : Int) * ((66089630126953125 * 2 ^ 520 : Nat) : Int) = (351633159528755254961651059369367104885193953787717580704919670183834277004722766971803341559466043098909339876994173595450716091247298048281160791751352352886870347083870173 : Int) * ((66089630126953125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS002G001082F04AtanShifted.lo) = q11EdgeS002G001082F04AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS002G001082F04AtanValue_exact : atanI q11EdgeS002G001082F04AtanArgument = q11EdgeS002G001082F04AtanValue := by
  refine q11AtanI082_exact q11EdgeS002G001082F04AtanArgument q11EdgeS002G001082F04AtanMagnitude q11EdgeS002G001082F04AtanPositive q11EdgeS002G001082F04AtanValue
    q11EdgeS002G001082F04AtanMagnitude_exact q11EdgeS002G001082F04AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G001082F04AtanArgument = N3.frac (34617205322269385990581) (716669961350000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (716669961350000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 716669961349999999999 rfl
  have hInt7 : (0 : Int) * 716669961350000000000 ≤ (34617205322269385990581 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 34617205322269385990581 rfl
  have hBridge8 : (0 : Rat) ≤ q11EdgeS002G001082F04AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS002G001082F04AtanPositive.lo = N3.frac (351633159528548939753472614581028764098538746792974974289061012903445725633113918507105325905742503908226927135912818161306420220039385154954380825042007647913336287176495139) (((66089630126953125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_ec239c221bf52909
  have hBridge10 : q11EdgeS002G001082F04AtanPositive.hi = N3.frac (351633159528755254961651059369367104885193953787717580704919670183834277004722766971803341559466043098909339876994173595450716091247298048281160791751352352886870347083870173) (((66089630126953125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_d711ffaa14532939
  have hInt11 : 0 < ((66089630126953125 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 66089630126953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 66089630126953124)
  have hInt12 : (1704349207088 : Int) * ((66089630126953125 * 2 ^ 520 : Nat) : Int) ≤ (351633159528548939753472614581028764098538746792974974289061012903445725633113918507105325905742503908226927135912818161306420220039385154954380825042007647913336287176495139 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 195996926433947131059022781482998957491644955489154236415907649130397921904231795024510256194821470064192904526982820502987665936335490742779919204325272492316365288441380864 rfl
  have hInt13 : (351633159528548939753472614581028764098538746792974974289061012903445725633113918507105325905742503908226927135912818161306420220039385154954380825042007647913336287176495139 : Int) * 1099511627776 < ((1704349207088 : Int)+1) * ((66089630126953125 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 30849042693255500532891264507153663756968338301630153495284442678664150186612151628900361203363688026363542683057092417951089942294366995815747757618484307683634711558619135 rfl
  have hBridge14 : (rdn q11EdgeS002G001082F04AtanPositive.lo) = N3.frac (1704349207088) 1099511627776 := root129_rdn_cert (1704349207088 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((66089630126953125 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 66089630126953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 66089630126953124)
  have hInt16 : ((1704349207090 : Int)-1) * ((66089630126953125 * 2 ^ 520 : Nat) : Int) < (351633159528755254961651059369367104885193953787717580704919670183834277004722766971803341559466043098909339876994173595450716091247298048281160791751352352886870347083870173 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 195996927685970636569141596059125317498695916140023293606444917673578297198421512073796969831585597175079597157360830599217266731051322093362939078118432900452188709084725247 rfl
  have hInt17 : (351633159528755254961651059369367104885193953787717580704919670183834277004722766971803341559466043098909339876994173595450716091247298048281160791751352352886870347083870173 : Int) * 1099511627776 ≤ (1704349207090 : Int) * ((66089630126953125 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 30849041441231995022772449931027303749917377650761096304747174135483774892422434579613647566599560915476850052679082321721489147578535645232727883825323899547811290915274752 rfl
  have hBridge18 : (rup q11EdgeS002G001082F04AtanPositive.hi) = N3.frac (1704349207090) 1099511627776 := root129_rup_cert (1704349207090 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS002G001082F04AtanValue.lo = N3.frac (106521825443) (68719476736) := rfl
  have hBridge20 : q11EdgeS002G001082F04AtanValue.hi = N3.frac (852174603545) (549755813888) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1704349207088 : Int) * 68719476736 = (106521825443 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn q11EdgeS002G001082F04AtanPositive.lo) = q11EdgeS002G001082F04AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1704349207090 : Int) * 549755813888 = (852174603545 : Int) * 1099511627776 := rfl
  have hBridge28 : (rup q11EdgeS002G001082F04AtanPositive.hi) = q11EdgeS002G001082F04AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS002G001082F04 : EV := ⟨⟨((7304475814013 : Rat) / 1099511627776), ((7304475814259 : Rat) / 1099511627776)⟩, ⟨((530848928795 : Rat) / 274877906944), ((4246791430431 : Rat) / 2199023255552)⟩, ⟨((106521825443 : Rat) / 68719476736), ((852174603545 : Rat) / 549755813888)⟩⟩
theorem q11EdgeS002G001082F04AtU_exact : edge q11EdgeS002G001082F04U q11EdgeS002G001082Y = q11EdgeS002G001082F04 := by
  refine q11Edge082_exact q11EdgeS002G001082F04U q11EdgeS002G001082Y q11EdgeS002G001082F04LogArgument q11EdgeS002G001082F04AtanArgument q11EdgeS002G001082F04LogValue q11EdgeS002G001082F04AtanValue q11EdgeS002G001082F04
    q11EdgeS002G001082F04LogArgument_exact q11EdgeS002G001082F04AtanArgument_exact q11EdgeS002G001082F04LogValue_exact q11EdgeS002G001082F04AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G001082F04U = N3.frac (34617205322269385990581) (5019588331019675845000) := rfl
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
  have hInt18 : (0 : Int) * 5019588331019675845000 ≤ (34617205322269385990581 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 34617205322269385990581 rfl
  have hBridge19 : (0 : Rat) ≤ q11EdgeS002G001082F04U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt21 : 0 < (1003917666203935169 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1003917666203935168 rfl
  have hInt22 : (0 : Int) * 1003917666203935169 ≤ (143333992270000000 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 143333992270000000 rfl
  have hBridge23 : (0 : Rat) ≤ q11EdgeS002G001082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS002G001082F04LogValue.lo = N3.frac (530848928795) (137438953472) := rfl
  have hBridge25 : q11EdgeS002G001082F04LogValue.hi = N3.frac (4246791430431) (1099511627776) := rfl
  have hInt26 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) * (530848928795 : Int) * (274877906944 : Int) = (530848928795 : Int) * 2 * 137438953472 := rfl
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS002G001082F04LogValue.lo) = N3.frac (530848928795) (274877906944) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1 : Int) * (4246791430431 : Int) * (2199023255552 : Int) = (4246791430431 : Int) * 2 * 1099511627776 := rfl
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS002G001082F04LogValue.hi) = N3.frac (4246791430431) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS002G001082F04AtanValue.lo = N3.frac (106521825443) (68719476736) := rfl
  have hBridge37 : q11EdgeS002G001082F04AtanValue.hi = N3.frac (852174603545) (549755813888) := rfl
  have hInt38 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : ((530848928795 : Int) * 1 - (1 : Int) * 274877906944) * (274877906944 : Int) = (255971021851 : Int) * 274877906944 * 1 := rfl
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G001082F04LogValue.lo) - (1 : Rat)) = N3.frac (255971021851) (274877906944) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (5019588331019675845000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt44 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (1379773934151214725554954567680000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (34617205322269385990581 : Int) * (255971021851 : Int) * (1379773934151214725554954567680000 : Int) = (8861001419967170498303362431185431 : Int) * 5019588331019675845000 * 274877906944 := rfl
  have hBridge47 : (q11EdgeS002G001082F04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G001082F04LogValue.lo) - (1 : Rat))) = N3.frac (8861001419967170498303362431185431) (1379773934151214725554954567680000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (1003917666203935169 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt50 : (538974193027818252169904128 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (143333992270000000 : Int) * (106521825443 : Int) * (538974193027818252169904128 : Int) = (119282800817447275981328125 : Int) * 1003917666203935169 * 68719476736 := rfl
  have hBridge52 : (q11EdgeS002G001082Y * q11EdgeS002G001082F04AtanValue.lo) = N3.frac (119282800817447275981328125) (538974193027818252169904128) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (1379773934151214725554954567680000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (538974193027818252169904128 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt55 : (1379773934151214725554954567680000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt56 : ((8861001419967170498303362431185431 : Int) * 538974193027818252169904128 + (119282800817447275981328125 : Int) * 1379773934151214725554954567680000) * (1379773934151214725554954567680000 : Int) = (9166365390059835524815562431185431 : Int) * 1379773934151214725554954567680000 * 538974193027818252169904128 := rfl
  have hBridge57 : ((q11EdgeS002G001082F04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G001082F04LogValue.lo) - (1 : Rat))) + (q11EdgeS002G001082Y * q11EdgeS002G001082F04AtanValue.lo)) = N3.frac (9166365390059835524815562431185431) (1379773934151214725554954567680000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt59 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt60 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt61 : ((4246791430431 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (2047768174879 : Int) * 2199023255552 * 1 := rfl
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G001082F04LogValue.hi) - (1 : Rat)) = N3.frac (2047768174879) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (5019588331019675845000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt64 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt65 : (11038191473209717804439636541440000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt66 : (34617205322269385990581 : Int) * (2047768174879 : Int) * (11038191473209717804439636541440000 : Int) = (70888011362195185564308025854814699 : Int) * 5019588331019675845000 * 2199023255552 := rfl
  have hBridge67 : (q11EdgeS002G001082F04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G001082F04LogValue.hi) - (1 : Rat))) = N3.frac (70888011362195185564308025854814699) (11038191473209717804439636541440000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (1003917666203935169 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : (4311793544222546017359233024 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt71 : (143333992270000000 : Int) * (852174603545 : Int) * (4311793544222546017359233024 : Int) = (954262406540698004665234375 : Int) * 1003917666203935169 * 549755813888 := rfl
  have hBridge72 : (q11EdgeS002G001082Y * q11EdgeS002G001082F04AtanValue.hi) = N3.frac (954262406540698004665234375) (4311793544222546017359233024) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (11038191473209717804439636541440000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (4311793544222546017359233024 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (11038191473209717804439636541440000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : ((70888011362195185564308025854814699 : Int) * 4311793544222546017359233024 + (954262406540698004665234375 : Int) * 11038191473209717804439636541440000) * (11038191473209717804439636541440000 : Int) = (73330923122939372456251025854814699 : Int) * 11038191473209717804439636541440000 * 4311793544222546017359233024 := rfl
  have hBridge77 : ((q11EdgeS002G001082F04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G001082F04LogValue.hi) - (1 : Rat))) + (q11EdgeS002G001082Y * q11EdgeS002G001082F04AtanValue.hi)) = N3.frac (73330923122939372456251025854814699) (11038191473209717804439636541440000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (1379773934151214725554954567680000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt79 : (7304475814013 : Int) * 1379773934151214725554954567680000 ≤ (9166365390059835524815562431185431 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1165285248011131970044723206291456 rfl
  have hInt80 : (9166365390059835524815562431185431 : Int) * 1099511627776 < ((7304475814013 : Int)+1) * 1379773934151214725554954567680000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 214488686140082755510231361388543 rfl
  have hBridge81 : (rdn ((q11EdgeS002G001082F04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G001082F04LogValue.lo) - (1 : Rat))) + (q11EdgeS002G001082Y * q11EdgeS002G001082F04AtanValue.lo))) = N3.frac (7304475814013) 1099511627776 := root129_rdn_cert (7304475814013 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (11038191473209717804439636541440000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt83 : ((7304475814259 : Int)-1) * 11038191473209717804439636541440000 < (73330923122939372456251025854814699 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 10520722749890650652656584489959423 rfl
  have hInt84 : (73330923122939372456251025854814699 : Int) * 1099511627776 ≤ (7304475814259 : Int) * 11038191473209717804439636541440000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 517468723319067151783052051480576 rfl
  have hBridge85 : (rup ((q11EdgeS002G001082F04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G001082F04LogValue.hi) - (1 : Rat))) + (q11EdgeS002G001082Y * q11EdgeS002G001082F04AtanValue.hi))) = N3.frac (7304475814259) 1099511627776 := root129_rup_cert (7304475814259 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS002G001082F04.g.lo = N3.frac (7304475814013) (1099511627776) := rfl
  have hInt87 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (7304475814013 : Int) * 1099511627776 = (7304475814013 : Int) * 1099511627776 := rfl
  have hBridge90 : (rdn ((q11EdgeS002G001082F04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G001082F04LogValue.lo) - (1 : Rat))) + (q11EdgeS002G001082Y * q11EdgeS002G001082F04AtanValue.lo))) = q11EdgeS002G001082F04.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS002G001082F04.g.hi = N3.frac (7304475814259) (1099511627776) := rfl
  have hInt92 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (7304475814259 : Int) * 1099511627776 = (7304475814259 : Int) * 1099511627776 := rfl
  have hBridge95 : (rup ((q11EdgeS002G001082F04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G001082F04LogValue.hi) - (1 : Rat))) + (q11EdgeS002G001082Y * q11EdgeS002G001082F04AtanValue.hi))) = q11EdgeS002G001082F04.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS002G001082F04.l.lo = N3.frac (530848928795) (274877906944) := rfl
  have hInt97 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (530848928795 : Int) * 274877906944 = (530848928795 : Int) * 274877906944 := rfl
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS002G001082F04LogValue.lo) = q11EdgeS002G001082F04.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS002G001082F04.l.hi = N3.frac (4246791430431) (2199023255552) := rfl
  have hInt102 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (4246791430431 : Int) * 2199023255552 = (4246791430431 : Int) * 2199023255552 := rfl
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS002G001082F04LogValue.hi) = q11EdgeS002G001082F04.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS002G001082F04.a.lo = N3.frac (106521825443) (68719476736) := rfl
  have hInt107 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (106521825443 : Int) * 68719476736 = (106521825443 : Int) * 68719476736 := rfl
  have hBridge110 : q11EdgeS002G001082F04AtanValue.lo = q11EdgeS002G001082F04.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS002G001082F04.a.hi = N3.frac (852174603545) (549755813888) := rfl
  have hInt112 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt113 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt114 : (852174603545 : Int) * 549755813888 = (852174603545 : Int) * 549755813888 := rfl
  have hBridge115 : q11EdgeS002G001082F04AtanValue.hi = q11EdgeS002G001082F04.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS002G001082F04_exact : edge (q11EdgeS002G001082X + frequencyEdge 4) q11EdgeS002G001082Y = q11EdgeS002G001082F04 := by
  rw [q11EdgeS002G001082F04U_exact]
  exact q11EdgeS002G001082F04AtU_exact

end Li2Lean.P0.Q11Data
end
