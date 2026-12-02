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
def q11EdgeS002G001082P06U : Rat := ((7009469501661168843081 : Rat) / 5019588331019675845000)
def q11EdgeS002G001082P06LogArgument : Rat := ((49646278528219485176435092984223068001572561 : Rat) / 25196267012908894844929516528876464025000000)
def q11EdgeS002G001082P06AtanArgument : Rat := ((7009469501661168843081 : Rat) / 716669961350000000000)
theorem q11EdgeS002G001082P06U_exact : q11EdgeS002G001082X - pinnedEdge 6 = q11EdgeS002G001082P06U := by
  have hBridge1 : q11EdgeS002G001082X = N3.frac (12029057832680844688081) (5019588331019675845000) := rfl
  have hBridge2 : pinnedEdge 6 = N3.frac (32) (32) := by simp only [pinnedEdge, pinnedEdge32Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (5019588331019675845000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (32 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (5019588331019675845000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((12029057832680844688081 : Int) * 32 - (32 : Int) * 5019588331019675845000) * (5019588331019675845000 : Int) = (7009469501661168843081 : Int) * 5019588331019675845000 * 32 := rfl
  have hBridge7 : (q11EdgeS002G001082X - pinnedEdge 6) = N3.frac (7009469501661168843081) (5019588331019675845000) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS002G001082P06U = N3.frac (7009469501661168843081) (5019588331019675845000) := rfl
  have hInt9 : (5019588331019675845000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (5019588331019675845000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (7009469501661168843081 : Int) * 5019588331019675845000 = (7009469501661168843081 : Int) * 5019588331019675845000 := rfl
  have hBridge12 : (q11EdgeS002G001082X - pinnedEdge 6) = q11EdgeS002G001082P06U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS002G001082P06LogArgument_exact : q11EdgeS002G001082P06U ^ 2 + q11EdgeS002G001082Y ^ 2 = q11EdgeS002G001082P06LogArgument := by
  have hBridge1 : q11EdgeS002G001082P06U = N3.frac (7009469501661168843081) (5019588331019675845000) := rfl
  have hInt2 : (5019588331019675845000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (5019588331019675845000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (25196267012908894844929516528876464025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (7009469501661168843081 : Int) * (7009469501661168843081 : Int) * (25196267012908894844929516528876464025000000 : Int) = (49132662694718074682612592984223068001572561 : Int) * 5019588331019675845000 * 5019588331019675845000 := rfl
  have hBridge6 : (q11EdgeS002G001082P06U * q11EdgeS002G001082P06U) = N3.frac (49132662694718074682612592984223068001572561) (25196267012908894844929516528876464025000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G001082P06U ^ 2) = (q11EdgeS002G001082P06U * q11EdgeS002G001082P06U) := pow_two q11EdgeS002G001082P06U
  have hBridge8 : (q11EdgeS002G001082P06U ^ 2) = N3.frac (49132662694718074682612592984223068001572561) (25196267012908894844929516528876464025000000) := hBridge7.trans hBridge6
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
  have hInt20 : ((49132662694718074682612592984223068001572561 : Int) * 1007850680516355793797180661155058561 + (20544633340056419752900000000000000 : Int) * 25196267012908894844929516528876464025000000) * (25196267012908894844929516528876464025000000 : Int) = (49646278528219485176435092984223068001572561 : Int) * 25196267012908894844929516528876464025000000 * 1007850680516355793797180661155058561 := rfl
  have hBridge21 : ((q11EdgeS002G001082P06U ^ 2) + (q11EdgeS002G001082Y ^ 2)) = N3.frac (49646278528219485176435092984223068001572561) (25196267012908894844929516528876464025000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS002G001082P06LogArgument = N3.frac (49646278528219485176435092984223068001572561) (25196267012908894844929516528876464025000000) := rfl
  have hInt23 : (25196267012908894844929516528876464025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (25196267012908894844929516528876464025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (49646278528219485176435092984223068001572561 : Int) * 25196267012908894844929516528876464025000000 = (49646278528219485176435092984223068001572561 : Int) * 25196267012908894844929516528876464025000000 := rfl
  have hBridge26 : ((q11EdgeS002G001082P06U ^ 2) + (q11EdgeS002G001082Y ^ 2)) = q11EdgeS002G001082P06LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS002G001082P06AtanArgument_exact : q11EdgeS002G001082P06U / q11EdgeS002G001082Y = q11EdgeS002G001082P06AtanArgument := by
  have hBridge1 : q11EdgeS002G001082P06U = N3.frac (7009469501661168843081) (5019588331019675845000) := rfl
  have hBridge2 : q11EdgeS002G001082Y = N3.frac (143333992270000000) (1003917666203935169) := rfl
  have hInt3 : (5019588331019675845000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1003917666203935169 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (716669961350000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (143333992270000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (7009469501661168843081 : Int) * 1003917666203935169 * (716669961350000000000 : Int) = (7009469501661168843081 : Int) * 5019588331019675845000 * (143333992270000000 : Int) := rfl
  have hBridge8 : (q11EdgeS002G001082P06U / q11EdgeS002G001082Y) = N3.frac (7009469501661168843081) (716669961350000000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS002G001082P06AtanArgument = N3.frac (7009469501661168843081) (716669961350000000000) := rfl
  have hInt10 : (716669961350000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (716669961350000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (7009469501661168843081 : Int) * 716669961350000000000 = (7009469501661168843081 : Int) * 716669961350000000000 := rfl
  have hBridge13 : (q11EdgeS002G001082P06U / q11EdgeS002G001082Y) = q11EdgeS002G001082P06AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS002G001082P06LogK : Int := 1
def q11EdgeS002G001082P06LogDown : Rat := ((135403640571 : Rat) / 137438953472)
def q11EdgeS002G001082P06LogUp : Rat := ((1083229124569 : Rat) / 1099511627776)
def q11EdgeS002G001082P06LogY : Rat := ((-2035312901 : Rat) / 272842594043)
theorem q11EdgeS002G001082P06LogK_exact : logRed q11EdgeS002G001082P06LogArgument = q11EdgeS002G001082P06LogK := by
  have hBridge1 : q11EdgeS002G001082P06LogArgument = N3.frac (49646278528219485176435092984223068001572561) (25196267012908894844929516528876464025000000) := rfl
  have hInt2 : (25196267012908894844929516528876464025000000 : Nat) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.natNe0 _ rfl
  have hInt3 : (4923833536441535474588013751843313656525041 : Int) * 49646278528219485176435092984223068001572561 + (-9701834444424821184260227946513302107255947 : Int) * 25196267012908894844929516528876464025000000 = 1 := rfl
  have hBridge4 : q11EdgeS002G001082P06LogArgument.num = (49646278528219485176435092984223068001572561 : Int) ∧ q11EdgeS002G001082P06LogArgument.den = (25196267012908894844929516528876464025000000 : Nat) := N3.canonical hInt2 (4923833536441535474588013751843313656525041) (-9701834444424821184260227946513302107255947) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 145 ≤ 49646278528219485176435092984223068001572561 := Nat.le_of_ble_eq_true rfl
  have hInt6 : (49646278528219485176435092984223068001572561 : Nat) < 2 ^ (145 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge7 : Nat.log2 49646278528219485176435092984223068001572561 = 145 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 144 ≤ 25196267012908894844929516528876464025000000 := Nat.le_of_ble_eq_true rfl
  have hInt9 : (25196267012908894844929516528876464025000000 : Nat) < 2 ^ (144 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge10 : Nat.log2 25196267012908894844929516528876464025000000 = 144 := N3.log2 hInt8 hInt9
  have hBridge11 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt12 : 0 ≤ (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1 rfl
  have hInt13 : ((2 : Int) ^ 1) = 2 := rfl
  have hBridge14 : pow2z (1 : Int) = (2 : Rat) := by rw [root129_pow2z_nonneg _ hInt12]; exact_mod_cast hInt13
  have hBridge15 : pow2z (1 : Int) = (2 : Rat) := hBridge14
  have hBridge16 : pow2z (1 : Int) = N3.frac (2) (1) := hBridge15.trans hBridge11
  have hInt17 : (25196267012908894844929516528876464025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (50392534025817789689859033057752928050000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (49646278528219485176435092984223068001572561 : Int) * 1 * (50392534025817789689859033057752928050000000 : Int) = (49646278528219485176435092984223068001572561 : Int) * 25196267012908894844929516528876464025000000 * (2 : Int) := rfl
  have hBridge22 : (q11EdgeS002G001082P06LogArgument / pow2z (1 : Int)) = N3.frac (49646278528219485176435092984223068001572561) (50392534025817789689859033057752928050000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt39 : 0 < (50392534025817789689859033057752928050000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 50392534025817789689859033057752928049999999 rfl
  have hInt40 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt41 : (49646278528219485176435092984223068001572561 : Int) * 3 ≤ (4 : Int) * 50392534025817789689859033057752928050000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 52631300518612703230130853278342508195282317 rfl
  have hBridge42 : (q11EdgeS002G001082P06LogArgument / pow2z (1 : Int)) ≤ ((4 : Rat) / (3 : Rat)) := by simpa only [hBridge22, hBridge30] using N3.le hInt39 hInt40 hInt41
  have hInt43 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt44 : 0 < (50392534025817789689859033057752928050000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 50392534025817789689859033057752928049999999 rfl
  have hInt45 : (2 : Int) * 50392534025817789689859033057752928050000000 ≤ (49646278528219485176435092984223068001572561 : Int) * 3 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 48153767533022876149587212837163347904717683 rfl
  have hBridge46 : ((2 : Rat) / (3 : Rat)) ≤ (q11EdgeS002G001082P06LogArgument / pow2z (1 : Int)) := by simpa only [hBridge38, hBridge22] using N3.le hInt43 hInt44 hInt45
  have hInt47 : (145 : Int) - 144 = 1 := rfl
  have he : (Nat.log2 q11EdgeS002G001082P06LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS002G001082P06LogArgument.den : Int) = 1 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 49646278528219485176435092984223068001572561 : Int) - (Nat.log2 25196267012908894844929516528876464025000000 : Int)) = 1
    rw [hBridge7, hBridge10]
    exact hInt47
  exact root129_logRed_middle q11EdgeS002G001082P06LogArgument (1) he hBridge42 hBridge46
theorem q11EdgeS002G001082P06LogDown_exact : rdn (q11EdgeS002G001082P06LogArgument / pow2z q11EdgeS002G001082P06LogK) = q11EdgeS002G001082P06LogDown := by
  have hBridge1 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt2 : 0 ≤ (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1 rfl
  have hInt3 : ((2 : Int) ^ 1) = 2 := rfl
  have hBridge4 : pow2z (1 : Int) = (2 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (1 : Int) = (2 : Rat) := hBridge4
  have hBridge6 : pow2z (1 : Int) = N3.frac (2) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS002G001082P06LogK = pow2z (1 : Int) := by simp only [q11EdgeS002G001082P06LogK]
  have hBridge8 : pow2z q11EdgeS002G001082P06LogK = N3.frac (2) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G001082P06LogArgument = N3.frac (49646278528219485176435092984223068001572561) (25196267012908894844929516528876464025000000) := rfl
  have hInt10 : (25196267012908894844929516528876464025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (50392534025817789689859033057752928050000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (49646278528219485176435092984223068001572561 : Int) * 1 * (50392534025817789689859033057752928050000000 : Int) = (49646278528219485176435092984223068001572561 : Int) * 25196267012908894844929516528876464025000000 * (2 : Int) := rfl
  have hBridge15 : (q11EdgeS002G001082P06LogArgument / pow2z q11EdgeS002G001082P06LogK) = N3.frac (49646278528219485176435092984223068001572561) (50392534025817789689859033057752928050000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (50392534025817789689859033057752928050000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : (1083229124568 : Int) * 50392534025817789689859033057752928050000000 ≤ (49646278528219485176435092984223068001572561 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 33526661316115037416346548257594540487054336 rfl
  have hInt18 : (49646278528219485176435092984223068001572561 : Int) * 1099511627776 < ((1083229124568 : Int)+1) * 50392534025817789689859033057752928050000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 16865872709702752273512484800158387562945663 rfl
  have hBridge19 : (rdn (q11EdgeS002G001082P06LogArgument / pow2z q11EdgeS002G001082P06LogK)) = N3.frac (1083229124568) 1099511627776 := root129_rdn_cert (1083229124568 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS002G001082P06LogDown = N3.frac (135403640571) (137438953472) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1083229124568 : Int) * 137438953472 = (135403640571 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn (q11EdgeS002G001082P06LogArgument / pow2z q11EdgeS002G001082P06LogK)) = q11EdgeS002G001082P06LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS002G001082P06LogUp_exact : rup (q11EdgeS002G001082P06LogArgument / pow2z q11EdgeS002G001082P06LogK) = q11EdgeS002G001082P06LogUp := by
  have hBridge1 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt2 : 0 ≤ (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1 rfl
  have hInt3 : ((2 : Int) ^ 1) = 2 := rfl
  have hBridge4 : pow2z (1 : Int) = (2 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (1 : Int) = (2 : Rat) := hBridge4
  have hBridge6 : pow2z (1 : Int) = N3.frac (2) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS002G001082P06LogK = pow2z (1 : Int) := by simp only [q11EdgeS002G001082P06LogK]
  have hBridge8 : pow2z q11EdgeS002G001082P06LogK = N3.frac (2) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G001082P06LogArgument = N3.frac (49646278528219485176435092984223068001572561) (25196267012908894844929516528876464025000000) := rfl
  have hInt10 : (25196267012908894844929516528876464025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (50392534025817789689859033057752928050000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (49646278528219485176435092984223068001572561 : Int) * 1 * (50392534025817789689859033057752928050000000 : Int) = (49646278528219485176435092984223068001572561 : Int) * 25196267012908894844929516528876464025000000 * (2 : Int) := rfl
  have hBridge15 : (q11EdgeS002G001082P06LogArgument / pow2z q11EdgeS002G001082P06LogK) = N3.frac (49646278528219485176435092984223068001572561) (50392534025817789689859033057752928050000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (50392534025817789689859033057752928050000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : ((1083229124569 : Int)-1) * 50392534025817789689859033057752928050000000 < (49646278528219485176435092984223068001572561 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 33526661316115037416346548257594540487054335 rfl
  have hInt18 : (49646278528219485176435092984223068001572561 : Int) * 1099511627776 ≤ (1083229124569 : Int) * 50392534025817789689859033057752928050000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 16865872709702752273512484800158387562945664 rfl
  have hBridge19 : (rup (q11EdgeS002G001082P06LogArgument / pow2z q11EdgeS002G001082P06LogK)) = N3.frac (1083229124569) 1099511627776 := root129_rup_cert (1083229124569 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS002G001082P06LogUp = N3.frac (1083229124569) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1083229124569 : Int) * 1099511627776 = (1083229124569 : Int) * 1099511627776 := rfl
  have hBridge24 : (rup (q11EdgeS002G001082P06LogArgument / pow2z q11EdgeS002G001082P06LogK)) = q11EdgeS002G001082P06LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS002G001082P06LogY_exact : logCoordinate q11EdgeS002G001082P06LogDown = q11EdgeS002G001082P06LogY := by
  have hBridge1 : q11EdgeS002G001082P06LogDown = N3.frac (135403640571) (137438953472) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((135403640571 : Int) * 1 - (1 : Int) * 137438953472) * (137438953472 : Int) = (-2035312901 : Int) * 137438953472 * 1 := rfl
  have hBridge7 : (q11EdgeS002G001082P06LogDown - (1 : Rat)) = N3.frac (-2035312901) (137438953472) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : ((135403640571 : Int) * 1 + (1 : Int) * 137438953472) * (137438953472 : Int) = (272842594043 : Int) * 137438953472 * 1 := rfl
  have hBridge13 : (q11EdgeS002G001082P06LogDown + (1 : Rat)) = N3.frac (272842594043) (137438953472) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (272842594043 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (272842594043 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (-2035312901 : Int) * 137438953472 * (272842594043 : Int) = (-2035312901 : Int) * 137438953472 * (272842594043 : Int) := rfl
  have hBridge19 : ((q11EdgeS002G001082P06LogDown - (1 : Rat)) / (q11EdgeS002G001082P06LogDown + (1 : Rat))) = N3.frac (-2035312901) (272842594043) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS002G001082P06LogDown = ((q11EdgeS002G001082P06LogDown - (1 : Rat)) / (q11EdgeS002G001082P06LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS002G001082P06LogDown = N3.frac (-2035312901) (272842594043) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS002G001082P06LogY = N3.frac (-2035312901) (272842594043) := rfl
  have hInt23 : (272842594043 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (272842594043 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (-2035312901 : Int) * 272842594043 = (-2035312901 : Int) * 272842594043 := rfl
  have hBridge26 : logCoordinate q11EdgeS002G001082P06LogDown = q11EdgeS002G001082P06LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS002G001082P06LogH0 : Rat := ((7921966362455682291336823374041079375980448461683153054734310254370548370919191373850106339954235516137749705248565772 : Rat) / 7921819416981396417368252288757246515787581280299735385770808996083775769965930305994580907161213266882309723040222785)
def q11EdgeS002G001082P06LogH1 : Rat := ((35472667174667297192522557627845338089748419288311196923560702918494233031001355732045945088387 : Rat) / 106414448426361452621387336917583540477432892339690705438868530037848007774780234650279229647465)
def q11EdgeS002G001082P06LogH2 : Rat := ((285906162701745637110302559039545339900281861173196456395421655216513632 : Rat) / 1429473993008762216486553122338878153122786922224835346082057794165144785)
def q11EdgeS002G001082P06LogH3 : Rat := ((548659206766676054823749650830205322858084823935 : Rat) / 3840448222785160442231814052137404509816931205093)
def q11EdgeS002G001082P06LogH4 : Rat := ((818911174852691083266548 : Rat) / 7369865031287216609499051)
def q11EdgeS002G001082P06LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS002G001082P06LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS002G001082P06LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS002G001082P06LogP1 : Rat := ((4142498604977035801 : Rat) / 74443081124113299085849)
def q11EdgeS002G001082P06LogP2 : Rat := ((17160294692236687700355642564435711601 : Rat) / 5541772327251313769454277131511406219072050801)
def q11EdgeS002G001082P06LogP3 : Rat := ((71086496823585310706332740275601738572702244601088027401 : Rat) / 412546606928935704613723844830845065836302142056229537108818988215049)
def q11EdgeS002G001082P06LogP4 : Rat := ((294475713924406636240205260288970461965089506171046424678078214527245983201 : Rat) / 30711240527088442314974700409115018896806029535264272853930311699234634278435854155924741601)
def q11EdgeS002G001082P06LogP5 : Rat := ((1219865234131471167182565590709181350178466122820010459146652939625461320846027566924821579001 : Rat) / 2286239369980200986253463863999205343661639619134122766456221932491710178922346408656444706251432400254634840704249)
def q11EdgeS002G001082P06LogP6 : Rat := ((5053290030649604468661723043787841998250714223169065011541222131451697635796632536538906505479192372825326814801 : Rat) / 170194702888577781124142169718667152140938602600753263395092211953390461173242363550084319188954615478878522330038895600772973147070072401)
theorem q11EdgeS002G001082P06LogH6_exact : hsum (q11EdgeS002G001082P06LogY ^ 2) 6 0 = q11EdgeS002G001082P06LogH6 := by
  have hBridge1 : q11EdgeS002G001082P06LogY = N3.frac (-2035312901) (272842594043) := rfl
  have hInt2 : (272842594043 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (272842594043 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (74443081124113299085849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-2035312901 : Int) * (-2035312901 : Int) * (74443081124113299085849 : Int) = (4142498604977035801 : Int) * 272842594043 * 272842594043 := rfl
  have hBridge6 : (q11EdgeS002G001082P06LogY * q11EdgeS002G001082P06LogY) = N3.frac (4142498604977035801) (74443081124113299085849) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G001082P06LogY ^ 2) = (q11EdgeS002G001082P06LogY * q11EdgeS002G001082P06LogY) := pow_two q11EdgeS002G001082P06LogY
  have hBridge8 : (q11EdgeS002G001082P06LogY ^ 2) = N3.frac (4142498604977035801) (74443081124113299085849) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G001082P06LogH6 = N3.frac (0) (1) := rfl
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge14 : (0 : Rat) = q11EdgeS002G001082P06LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS002G001082P06LogH5_exact : hsum (q11EdgeS002G001082P06LogY ^ 2) 5 1 = q11EdgeS002G001082P06LogH5 := by
  have hBridge1 : q11EdgeS002G001082P06LogY = N3.frac (-2035312901) (272842594043) := rfl
  have hInt2 : (272842594043 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (272842594043 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (74443081124113299085849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-2035312901 : Int) * (-2035312901 : Int) * (74443081124113299085849 : Int) = (4142498604977035801 : Int) * 272842594043 * 272842594043 := rfl
  have hBridge6 : (q11EdgeS002G001082P06LogY * q11EdgeS002G001082P06LogY) = N3.frac (4142498604977035801) (74443081124113299085849) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G001082P06LogY ^ 2) = (q11EdgeS002G001082P06LogY * q11EdgeS002G001082P06LogY) := pow_two q11EdgeS002G001082P06LogY
  have hBridge8 : (q11EdgeS002G001082P06LogY ^ 2) = N3.frac (4142498604977035801) (74443081124113299085849) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G001082P06LogH5 = N3.frac (1) (11) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G001082P06LogH6 = N3.frac (0) (1) := rfl
  have hInt19 : (74443081124113299085849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (4142498604977035801 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 74443081124113299085849 * 1 := rfl
  have hBridge23 : ((q11EdgeS002G001082P06LogY ^ 2) * q11EdgeS002G001082P06LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS002G001082P06LogY ^ 2) * q11EdgeS002G001082P06LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS002G001082P06LogY ^ 2) * q11EdgeS002G001082P06LogH6)) = q11EdgeS002G001082P06LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G001082P06LogY ^ 2) 5 0 q11EdgeS002G001082P06LogH6 q11EdgeS002G001082P06LogH5 q11EdgeS002G001082P06LogH6_exact hBridge32
theorem q11EdgeS002G001082P06LogH4_exact : hsum (q11EdgeS002G001082P06LogY ^ 2) 4 2 = q11EdgeS002G001082P06LogH4 := by
  have hBridge1 : q11EdgeS002G001082P06LogY = N3.frac (-2035312901) (272842594043) := rfl
  have hInt2 : (272842594043 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (272842594043 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (74443081124113299085849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-2035312901 : Int) * (-2035312901 : Int) * (74443081124113299085849 : Int) = (4142498604977035801 : Int) * 272842594043 * 272842594043 := rfl
  have hBridge6 : (q11EdgeS002G001082P06LogY * q11EdgeS002G001082P06LogY) = N3.frac (4142498604977035801) (74443081124113299085849) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G001082P06LogY ^ 2) = (q11EdgeS002G001082P06LogY * q11EdgeS002G001082P06LogY) := pow_two q11EdgeS002G001082P06LogY
  have hBridge8 : (q11EdgeS002G001082P06LogY ^ 2) = N3.frac (4142498604977035801) (74443081124113299085849) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G001082P06LogH4 = N3.frac (818911174852691083266548) (7369865031287216609499051) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G001082P06LogH5 = N3.frac (1) (11) := rfl
  have hInt19 : (74443081124113299085849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (818873892365246289944339 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (4142498604977035801 : Int) * (1 : Int) * (818873892365246289944339 : Int) = (4142498604977035801 : Int) * 74443081124113299085849 * 11 := rfl
  have hBridge23 : ((q11EdgeS002G001082P06LogY ^ 2) * q11EdgeS002G001082P06LogH5) = N3.frac (4142498604977035801) (818873892365246289944339) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (818873892365246289944339 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (7369865031287216609499051 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 818873892365246289944339 + (4142498604977035801 : Int) * 9) * (7369865031287216609499051 : Int) = (818911174852691083266548 : Int) * 9 * 818873892365246289944339 := rfl
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS002G001082P06LogY ^ 2) * q11EdgeS002G001082P06LogH5)) = N3.frac (818911174852691083266548) (7369865031287216609499051) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (7369865031287216609499051 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (7369865031287216609499051 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (818911174852691083266548 : Int) * 7369865031287216609499051 = (818911174852691083266548 : Int) * 7369865031287216609499051 := rfl
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS002G001082P06LogY ^ 2) * q11EdgeS002G001082P06LogH5)) = q11EdgeS002G001082P06LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G001082P06LogY ^ 2) 4 1 q11EdgeS002G001082P06LogH5 q11EdgeS002G001082P06LogH4 q11EdgeS002G001082P06LogH5_exact hBridge32
theorem q11EdgeS002G001082P06LogH3_exact : hsum (q11EdgeS002G001082P06LogY ^ 2) 3 3 = q11EdgeS002G001082P06LogH3 := by
  have hBridge1 : q11EdgeS002G001082P06LogY = N3.frac (-2035312901) (272842594043) := rfl
  have hInt2 : (272842594043 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (272842594043 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (74443081124113299085849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-2035312901 : Int) * (-2035312901 : Int) * (74443081124113299085849 : Int) = (4142498604977035801 : Int) * 272842594043 * 272842594043 := rfl
  have hBridge6 : (q11EdgeS002G001082P06LogY * q11EdgeS002G001082P06LogY) = N3.frac (4142498604977035801) (74443081124113299085849) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G001082P06LogY ^ 2) = (q11EdgeS002G001082P06LogY * q11EdgeS002G001082P06LogY) := pow_two q11EdgeS002G001082P06LogY
  have hBridge8 : (q11EdgeS002G001082P06LogY ^ 2) = N3.frac (4142498604977035801) (74443081124113299085849) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G001082P06LogH3 = N3.frac (548659206766676054823749650830205322858084823935) (3840448222785160442231814052137404509816931205093) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G001082P06LogH4 = N3.frac (818911174852691083266548) (7369865031287216609499051) := rfl
  have hInt19 : (74443081124113299085849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (7369865031287216609499051 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (548635460397880063175973436019629215688133029299 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (4142498604977035801 : Int) * (818911174852691083266548 : Int) * (548635460397880063175973436019629215688133029299 : Int) = (3392338399427378253744972939443881421684948 : Int) * 74443081124113299085849 * 7369865031287216609499051 := rfl
  have hBridge23 : ((q11EdgeS002G001082P06LogY ^ 2) * q11EdgeS002G001082P06LogH4) = N3.frac (3392338399427378253744972939443881421684948) (548635460397880063175973436019629215688133029299) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (548635460397880063175973436019629215688133029299 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (3840448222785160442231814052137404509816931205093 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 548635460397880063175973436019629215688133029299 + (3392338399427378253744972939443881421684948 : Int) * 7) * (3840448222785160442231814052137404509816931205093 : Int) = (548659206766676054823749650830205322858084823935 : Int) * 7 * 548635460397880063175973436019629215688133029299 := rfl
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS002G001082P06LogY ^ 2) * q11EdgeS002G001082P06LogH4)) = N3.frac (548659206766676054823749650830205322858084823935) (3840448222785160442231814052137404509816931205093) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (3840448222785160442231814052137404509816931205093 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (3840448222785160442231814052137404509816931205093 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (548659206766676054823749650830205322858084823935 : Int) * 3840448222785160442231814052137404509816931205093 = (548659206766676054823749650830205322858084823935 : Int) * 3840448222785160442231814052137404509816931205093 := rfl
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS002G001082P06LogY ^ 2) * q11EdgeS002G001082P06LogH4)) = q11EdgeS002G001082P06LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G001082P06LogY ^ 2) 3 2 q11EdgeS002G001082P06LogH4 q11EdgeS002G001082P06LogH3 q11EdgeS002G001082P06LogH4_exact hBridge32
theorem q11EdgeS002G001082P06LogH2_exact : hsum (q11EdgeS002G001082P06LogY ^ 2) 2 4 = q11EdgeS002G001082P06LogH2 := by
  have hBridge1 : q11EdgeS002G001082P06LogY = N3.frac (-2035312901) (272842594043) := rfl
  have hInt2 : (272842594043 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (272842594043 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (74443081124113299085849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-2035312901 : Int) * (-2035312901 : Int) * (74443081124113299085849 : Int) = (4142498604977035801 : Int) * 272842594043 * 272842594043 := rfl
  have hBridge6 : (q11EdgeS002G001082P06LogY * q11EdgeS002G001082P06LogY) = N3.frac (4142498604977035801) (74443081124113299085849) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G001082P06LogY ^ 2) = (q11EdgeS002G001082P06LogY * q11EdgeS002G001082P06LogY) := pow_two q11EdgeS002G001082P06LogY
  have hBridge8 : (q11EdgeS002G001082P06LogY ^ 2) = N3.frac (4142498604977035801) (74443081124113299085849) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G001082P06LogH2 = N3.frac (285906162701745637110302559039545339900281861173196456395421655216513632) (1429473993008762216486553122338878153122786922224835346082057794165144785) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G001082P06LogH3 = N3.frac (548659206766676054823749650830205322858084823935) (3840448222785160442231814052137404509816931205093) := rfl
  have hInt19 : (74443081124113299085849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (3840448222785160442231814052137404509816931205093 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (285894798601752443297310624467775630624557384444967069216411558833028957 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (4142498604977035801 : Int) * (548659206766676054823749650830205322858084823935 : Int) * (285894798601752443297310624467775630624557384444967069216411558833028957 : Int) = (2272819998638762598386914353941855144895345645877435802019276696935 : Int) * 74443081124113299085849 * 3840448222785160442231814052137404509816931205093 := rfl
  have hBridge23 : ((q11EdgeS002G001082P06LogY ^ 2) * q11EdgeS002G001082P06LogH3) = N3.frac (2272819998638762598386914353941855144895345645877435802019276696935) (285894798601752443297310624467775630624557384444967069216411558833028957) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (285894798601752443297310624467775630624557384444967069216411558833028957 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1429473993008762216486553122338878153122786922224835346082057794165144785 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 285894798601752443297310624467775630624557384444967069216411558833028957 + (2272819998638762598386914353941855144895345645877435802019276696935 : Int) * 5) * (1429473993008762216486553122338878153122786922224835346082057794165144785 : Int) = (285906162701745637110302559039545339900281861173196456395421655216513632 : Int) * 5 * 285894798601752443297310624467775630624557384444967069216411558833028957 := rfl
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS002G001082P06LogY ^ 2) * q11EdgeS002G001082P06LogH3)) = N3.frac (285906162701745637110302559039545339900281861173196456395421655216513632) (1429473993008762216486553122338878153122786922224835346082057794165144785) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (1429473993008762216486553122338878153122786922224835346082057794165144785 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (1429473993008762216486553122338878153122786922224835346082057794165144785 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (285906162701745637110302559039545339900281861173196456395421655216513632 : Int) * 1429473993008762216486553122338878153122786922224835346082057794165144785 = (285906162701745637110302559039545339900281861173196456395421655216513632 : Int) * 1429473993008762216486553122338878153122786922224835346082057794165144785 := rfl
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS002G001082P06LogY ^ 2) * q11EdgeS002G001082P06LogH3)) = q11EdgeS002G001082P06LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G001082P06LogY ^ 2) 2 3 q11EdgeS002G001082P06LogH3 q11EdgeS002G001082P06LogH2 q11EdgeS002G001082P06LogH3_exact hBridge32
theorem q11EdgeS002G001082P06LogH1_exact : hsum (q11EdgeS002G001082P06LogY ^ 2) 1 5 = q11EdgeS002G001082P06LogH1 := by
  have hBridge1 : q11EdgeS002G001082P06LogY = N3.frac (-2035312901) (272842594043) := rfl
  have hInt2 : (272842594043 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (272842594043 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (74443081124113299085849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-2035312901 : Int) * (-2035312901 : Int) * (74443081124113299085849 : Int) = (4142498604977035801 : Int) * 272842594043 * 272842594043 := rfl
  have hBridge6 : (q11EdgeS002G001082P06LogY * q11EdgeS002G001082P06LogY) = N3.frac (4142498604977035801) (74443081124113299085849) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G001082P06LogY ^ 2) = (q11EdgeS002G001082P06LogY * q11EdgeS002G001082P06LogY) := pow_two q11EdgeS002G001082P06LogY
  have hBridge8 : (q11EdgeS002G001082P06LogY ^ 2) = N3.frac (4142498604977035801) (74443081124113299085849) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G001082P06LogH1 = N3.frac (35472667174667297192522557627845338089748419288311196923560702918494233031001355732045945088387) (106414448426361452621387336917583540477432892339690705438868530037848007774780234650279229647465) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G001082P06LogH2 = N3.frac (285906162701745637110302559039545339900281861173196456395421655216513632) (1429473993008762216486553122338878153122786922224835346082057794165144785) := rfl
  have hInt19 : (74443081124113299085849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1429473993008762216486553122338878153122786922224835346082057794165144785 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (106414448426361452621387336917583540477432892339690705438868530037848007774780234650279229647465 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (4142498604977035801 : Int) * (285906162701745637110302559039545339900281861173196456395421655216513632 : Int) * (106414448426361452621387336917583540477432892339690705438868530037848007774780234650279229647465 : Int) = (1184365880146318726778655317491263937455175080961777271192905878230439407944181952868539232 : Int) * 74443081124113299085849 * 1429473993008762216486553122338878153122786922224835346082057794165144785 := rfl
  have hBridge23 : ((q11EdgeS002G001082P06LogY ^ 2) * q11EdgeS002G001082P06LogH2) = N3.frac (1184365880146318726778655317491263937455175080961777271192905878230439407944181952868539232) (106414448426361452621387336917583540477432892339690705438868530037848007774780234650279229647465) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (106414448426361452621387336917583540477432892339690705438868530037848007774780234650279229647465 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (106414448426361452621387336917583540477432892339690705438868530037848007774780234650279229647465 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 106414448426361452621387336917583540477432892339690705438868530037848007774780234650279229647465 + (1184365880146318726778655317491263937455175080961777271192905878230439407944181952868539232 : Int) * 3) * (106414448426361452621387336917583540477432892339690705438868530037848007774780234650279229647465 : Int) = (35472667174667297192522557627845338089748419288311196923560702918494233031001355732045945088387 : Int) * 3 * 106414448426361452621387336917583540477432892339690705438868530037848007774780234650279229647465 := rfl
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS002G001082P06LogY ^ 2) * q11EdgeS002G001082P06LogH2)) = N3.frac (35472667174667297192522557627845338089748419288311196923560702918494233031001355732045945088387) (106414448426361452621387336917583540477432892339690705438868530037848007774780234650279229647465) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (106414448426361452621387336917583540477432892339690705438868530037848007774780234650279229647465 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (106414448426361452621387336917583540477432892339690705438868530037848007774780234650279229647465 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (35472667174667297192522557627845338089748419288311196923560702918494233031001355732045945088387 : Int) * 106414448426361452621387336917583540477432892339690705438868530037848007774780234650279229647465 = (35472667174667297192522557627845338089748419288311196923560702918494233031001355732045945088387 : Int) * 106414448426361452621387336917583540477432892339690705438868530037848007774780234650279229647465 := rfl
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS002G001082P06LogY ^ 2) * q11EdgeS002G001082P06LogH2)) = q11EdgeS002G001082P06LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G001082P06LogY ^ 2) 1 4 q11EdgeS002G001082P06LogH2 q11EdgeS002G001082P06LogH1 q11EdgeS002G001082P06LogH2_exact hBridge32
theorem q11EdgeS002G001082P06LogH0_exact : hsum (q11EdgeS002G001082P06LogY ^ 2) 0 6 = q11EdgeS002G001082P06LogH0 := by
  have hBridge1 : q11EdgeS002G001082P06LogY = N3.frac (-2035312901) (272842594043) := rfl
  have hInt2 : (272842594043 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (272842594043 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (74443081124113299085849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-2035312901 : Int) * (-2035312901 : Int) * (74443081124113299085849 : Int) = (4142498604977035801 : Int) * 272842594043 * 272842594043 := rfl
  have hBridge6 : (q11EdgeS002G001082P06LogY * q11EdgeS002G001082P06LogY) = N3.frac (4142498604977035801) (74443081124113299085849) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G001082P06LogY ^ 2) = (q11EdgeS002G001082P06LogY * q11EdgeS002G001082P06LogY) := pow_two q11EdgeS002G001082P06LogY
  have hBridge8 : (q11EdgeS002G001082P06LogY ^ 2) = N3.frac (4142498604977035801) (74443081124113299085849) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G001082P06LogH0 = N3.frac (7921966362455682291336823374041079375980448461683153054734310254370548370919191373850106339954235516137749705248565772) (7921819416981396417368252288757246515787581280299735385770808996083775769965930305994580907161213266882309723040222785) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G001082P06LogH1 = N3.frac (35472667174667297192522557627845338089748419288311196923560702918494233031001355732045945088387) (106414448426361452621387336917583540477432892339690705438868530037848007774780234650279229647465) := rfl
  have hInt19 : (74443081124113299085849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (106414448426361452621387336917583540477432892339690705438868530037848007774780234650279229647465 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (7921819416981396417368252288757246515787581280299735385770808996083775769965930305994580907161213266882309723040222785 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (4142498604977035801 : Int) * (35472667174667297192522557627845338089748419288311196923560702918494233031001355732045945088387 : Int) * (7921819416981396417368252288757246515787581280299735385770808996083775769965930305994580907161213266882309723040222785 : Int) = (146945474285873968571085283832860192867181383417668963501258286772600953261067855525432793022249255439982208342987 : Int) * 74443081124113299085849 * 106414448426361452621387336917583540477432892339690705438868530037848007774780234650279229647465 := rfl
  have hBridge23 : ((q11EdgeS002G001082P06LogY ^ 2) * q11EdgeS002G001082P06LogH1) = N3.frac (146945474285873968571085283832860192867181383417668963501258286772600953261067855525432793022249255439982208342987) (7921819416981396417368252288757246515787581280299735385770808996083775769965930305994580907161213266882309723040222785) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (7921819416981396417368252288757246515787581280299735385770808996083775769965930305994580907161213266882309723040222785 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (7921819416981396417368252288757246515787581280299735385770808996083775769965930305994580907161213266882309723040222785 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 7921819416981396417368252288757246515787581280299735385770808996083775769965930305994580907161213266882309723040222785 + (146945474285873968571085283832860192867181383417668963501258286772600953261067855525432793022249255439982208342987 : Int) * 1) * (7921819416981396417368252288757246515787581280299735385770808996083775769965930305994580907161213266882309723040222785 : Int) = (7921966362455682291336823374041079375980448461683153054734310254370548370919191373850106339954235516137749705248565772 : Int) * 1 * 7921819416981396417368252288757246515787581280299735385770808996083775769965930305994580907161213266882309723040222785 := rfl
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS002G001082P06LogY ^ 2) * q11EdgeS002G001082P06LogH1)) = N3.frac (7921966362455682291336823374041079375980448461683153054734310254370548370919191373850106339954235516137749705248565772) (7921819416981396417368252288757246515787581280299735385770808996083775769965930305994580907161213266882309723040222785) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (7921819416981396417368252288757246515787581280299735385770808996083775769965930305994580907161213266882309723040222785 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (7921819416981396417368252288757246515787581280299735385770808996083775769965930305994580907161213266882309723040222785 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (7921966362455682291336823374041079375980448461683153054734310254370548370919191373850106339954235516137749705248565772 : Int) * 7921819416981396417368252288757246515787581280299735385770808996083775769965930305994580907161213266882309723040222785 = (7921966362455682291336823374041079375980448461683153054734310254370548370919191373850106339954235516137749705248565772 : Int) * 7921819416981396417368252288757246515787581280299735385770808996083775769965930305994580907161213266882309723040222785 := rfl
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS002G001082P06LogY ^ 2) * q11EdgeS002G001082P06LogH1)) = q11EdgeS002G001082P06LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G001082P06LogY ^ 2) 0 5 q11EdgeS002G001082P06LogH1 q11EdgeS002G001082P06LogH0 q11EdgeS002G001082P06LogH1_exact hBridge32
theorem q11EdgeS002G001082P06LogP0_exact : (q11EdgeS002G001082P06LogY ^ 2) ^ (0 : Nat) = q11EdgeS002G001082P06LogP0 := by
  have hBridge1 : q11EdgeS002G001082P06LogP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS002G001082P06LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS002G001082P06LogP1_exact : (q11EdgeS002G001082P06LogY ^ 2) ^ (1 : Nat) = q11EdgeS002G001082P06LogP1 := by
  have hBridge1 : q11EdgeS002G001082P06LogP1 = N3.frac (4142498604977035801) (74443081124113299085849) := rfl
  have hBridge2 : q11EdgeS002G001082P06LogP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS002G001082P06LogY = N3.frac (-2035312901) (272842594043) := rfl
  have hInt4 : (272842594043 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (272842594043 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (74443081124113299085849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-2035312901 : Int) * (-2035312901 : Int) * (74443081124113299085849 : Int) = (4142498604977035801 : Int) * 272842594043 * 272842594043 := rfl
  have hBridge8 : (q11EdgeS002G001082P06LogY * q11EdgeS002G001082P06LogY) = N3.frac (4142498604977035801) (74443081124113299085849) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G001082P06LogY ^ 2) = (q11EdgeS002G001082P06LogY * q11EdgeS002G001082P06LogY) := pow_two q11EdgeS002G001082P06LogY
  have hBridge10 : (q11EdgeS002G001082P06LogY ^ 2) = N3.frac (4142498604977035801) (74443081124113299085849) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (74443081124113299085849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (74443081124113299085849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) * (4142498604977035801 : Int) * (74443081124113299085849 : Int) = (4142498604977035801 : Int) * 1 * 74443081124113299085849 := rfl
  have hBridge15 : (q11EdgeS002G001082P06LogP0 * (q11EdgeS002G001082P06LogY ^ 2)) = N3.frac (4142498604977035801) (74443081124113299085849) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (74443081124113299085849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (74443081124113299085849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (4142498604977035801 : Int) * 74443081124113299085849 = (4142498604977035801 : Int) * 74443081124113299085849 := rfl
  have hBridge19 : (q11EdgeS002G001082P06LogP0 * (q11EdgeS002G001082P06LogY ^ 2)) = q11EdgeS002G001082P06LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G001082P06LogY ^ 2) 0 q11EdgeS002G001082P06LogP0 q11EdgeS002G001082P06LogP1 q11EdgeS002G001082P06LogP0_exact hBridge19
theorem q11EdgeS002G001082P06LogP2_exact : (q11EdgeS002G001082P06LogY ^ 2) ^ (2 : Nat) = q11EdgeS002G001082P06LogP2 := by
  have hBridge1 : q11EdgeS002G001082P06LogP2 = N3.frac (17160294692236687700355642564435711601) (5541772327251313769454277131511406219072050801) := rfl
  have hBridge2 : q11EdgeS002G001082P06LogP1 = N3.frac (4142498604977035801) (74443081124113299085849) := rfl
  have hBridge3 : q11EdgeS002G001082P06LogY = N3.frac (-2035312901) (272842594043) := rfl
  have hInt4 : (272842594043 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (272842594043 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (74443081124113299085849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-2035312901 : Int) * (-2035312901 : Int) * (74443081124113299085849 : Int) = (4142498604977035801 : Int) * 272842594043 * 272842594043 := rfl
  have hBridge8 : (q11EdgeS002G001082P06LogY * q11EdgeS002G001082P06LogY) = N3.frac (4142498604977035801) (74443081124113299085849) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G001082P06LogY ^ 2) = (q11EdgeS002G001082P06LogY * q11EdgeS002G001082P06LogY) := pow_two q11EdgeS002G001082P06LogY
  have hBridge10 : (q11EdgeS002G001082P06LogY ^ 2) = N3.frac (4142498604977035801) (74443081124113299085849) := hBridge9.trans hBridge8
  have hInt11 : (74443081124113299085849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (74443081124113299085849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (5541772327251313769454277131511406219072050801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (4142498604977035801 : Int) * (4142498604977035801 : Int) * (5541772327251313769454277131511406219072050801 : Int) = (17160294692236687700355642564435711601 : Int) * 74443081124113299085849 * 74443081124113299085849 := rfl
  have hBridge15 : (q11EdgeS002G001082P06LogP1 * (q11EdgeS002G001082P06LogY ^ 2)) = N3.frac (17160294692236687700355642564435711601) (5541772327251313769454277131511406219072050801) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (5541772327251313769454277131511406219072050801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (5541772327251313769454277131511406219072050801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (17160294692236687700355642564435711601 : Int) * 5541772327251313769454277131511406219072050801 = (17160294692236687700355642564435711601 : Int) * 5541772327251313769454277131511406219072050801 := rfl
  have hBridge19 : (q11EdgeS002G001082P06LogP1 * (q11EdgeS002G001082P06LogY ^ 2)) = q11EdgeS002G001082P06LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G001082P06LogY ^ 2) 1 q11EdgeS002G001082P06LogP1 q11EdgeS002G001082P06LogP2 q11EdgeS002G001082P06LogP1_exact hBridge19
theorem q11EdgeS002G001082P06LogP3_exact : (q11EdgeS002G001082P06LogY ^ 2) ^ (3 : Nat) = q11EdgeS002G001082P06LogP3 := by
  have hBridge1 : q11EdgeS002G001082P06LogP3 = N3.frac (71086496823585310706332740275601738572702244601088027401) (412546606928935704613723844830845065836302142056229537108818988215049) := rfl
  have hBridge2 : q11EdgeS002G001082P06LogP2 = N3.frac (17160294692236687700355642564435711601) (5541772327251313769454277131511406219072050801) := rfl
  have hBridge3 : q11EdgeS002G001082P06LogY = N3.frac (-2035312901) (272842594043) := rfl
  have hInt4 : (272842594043 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (272842594043 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (74443081124113299085849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-2035312901 : Int) * (-2035312901 : Int) * (74443081124113299085849 : Int) = (4142498604977035801 : Int) * 272842594043 * 272842594043 := rfl
  have hBridge8 : (q11EdgeS002G001082P06LogY * q11EdgeS002G001082P06LogY) = N3.frac (4142498604977035801) (74443081124113299085849) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G001082P06LogY ^ 2) = (q11EdgeS002G001082P06LogY * q11EdgeS002G001082P06LogY) := pow_two q11EdgeS002G001082P06LogY
  have hBridge10 : (q11EdgeS002G001082P06LogY ^ 2) = N3.frac (4142498604977035801) (74443081124113299085849) := hBridge9.trans hBridge8
  have hInt11 : (5541772327251313769454277131511406219072050801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (74443081124113299085849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (412546606928935704613723844830845065836302142056229537108818988215049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (17160294692236687700355642564435711601 : Int) * (4142498604977035801 : Int) * (412546606928935704613723844830845065836302142056229537108818988215049 : Int) = (71086496823585310706332740275601738572702244601088027401 : Int) * 5541772327251313769454277131511406219072050801 * 74443081124113299085849 := rfl
  have hBridge15 : (q11EdgeS002G001082P06LogP2 * (q11EdgeS002G001082P06LogY ^ 2)) = N3.frac (71086496823585310706332740275601738572702244601088027401) (412546606928935704613723844830845065836302142056229537108818988215049) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (412546606928935704613723844830845065836302142056229537108818988215049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (412546606928935704613723844830845065836302142056229537108818988215049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (71086496823585310706332740275601738572702244601088027401 : Int) * 412546606928935704613723844830845065836302142056229537108818988215049 = (71086496823585310706332740275601738572702244601088027401 : Int) * 412546606928935704613723844830845065836302142056229537108818988215049 := rfl
  have hBridge19 : (q11EdgeS002G001082P06LogP2 * (q11EdgeS002G001082P06LogY ^ 2)) = q11EdgeS002G001082P06LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G001082P06LogY ^ 2) 2 q11EdgeS002G001082P06LogP2 q11EdgeS002G001082P06LogP3 q11EdgeS002G001082P06LogP2_exact hBridge19
theorem q11EdgeS002G001082P06LogP4_exact : (q11EdgeS002G001082P06LogY ^ 2) ^ (4 : Nat) = q11EdgeS002G001082P06LogP4 := by
  have hBridge1 : q11EdgeS002G001082P06LogP4 = N3.frac (294475713924406636240205260288970461965089506171046424678078214527245983201) (30711240527088442314974700409115018896806029535264272853930311699234634278435854155924741601) := rfl
  have hBridge2 : q11EdgeS002G001082P06LogP3 = N3.frac (71086496823585310706332740275601738572702244601088027401) (412546606928935704613723844830845065836302142056229537108818988215049) := rfl
  have hBridge3 : q11EdgeS002G001082P06LogY = N3.frac (-2035312901) (272842594043) := rfl
  have hInt4 : (272842594043 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (272842594043 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (74443081124113299085849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-2035312901 : Int) * (-2035312901 : Int) * (74443081124113299085849 : Int) = (4142498604977035801 : Int) * 272842594043 * 272842594043 := rfl
  have hBridge8 : (q11EdgeS002G001082P06LogY * q11EdgeS002G001082P06LogY) = N3.frac (4142498604977035801) (74443081124113299085849) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G001082P06LogY ^ 2) = (q11EdgeS002G001082P06LogY * q11EdgeS002G001082P06LogY) := pow_two q11EdgeS002G001082P06LogY
  have hBridge10 : (q11EdgeS002G001082P06LogY ^ 2) = N3.frac (4142498604977035801) (74443081124113299085849) := hBridge9.trans hBridge8
  have hInt11 : (412546606928935704613723844830845065836302142056229537108818988215049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (74443081124113299085849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (30711240527088442314974700409115018896806029535264272853930311699234634278435854155924741601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (71086496823585310706332740275601738572702244601088027401 : Int) * (4142498604977035801 : Int) * (30711240527088442314974700409115018896806029535264272853930311699234634278435854155924741601 : Int) = (294475713924406636240205260288970461965089506171046424678078214527245983201 : Int) * 412546606928935704613723844830845065836302142056229537108818988215049 * 74443081124113299085849 := rfl
  have hBridge15 : (q11EdgeS002G001082P06LogP3 * (q11EdgeS002G001082P06LogY ^ 2)) = N3.frac (294475713924406636240205260288970461965089506171046424678078214527245983201) (30711240527088442314974700409115018896806029535264272853930311699234634278435854155924741601) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (30711240527088442314974700409115018896806029535264272853930311699234634278435854155924741601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (30711240527088442314974700409115018896806029535264272853930311699234634278435854155924741601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (294475713924406636240205260288970461965089506171046424678078214527245983201 : Int) * 30711240527088442314974700409115018896806029535264272853930311699234634278435854155924741601 = (294475713924406636240205260288970461965089506171046424678078214527245983201 : Int) * 30711240527088442314974700409115018896806029535264272853930311699234634278435854155924741601 := rfl
  have hBridge19 : (q11EdgeS002G001082P06LogP3 * (q11EdgeS002G001082P06LogY ^ 2)) = q11EdgeS002G001082P06LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G001082P06LogY ^ 2) 3 q11EdgeS002G001082P06LogP3 q11EdgeS002G001082P06LogP4 q11EdgeS002G001082P06LogP3_exact hBridge19
theorem q11EdgeS002G001082P06LogP5_exact : (q11EdgeS002G001082P06LogY ^ 2) ^ (5 : Nat) = q11EdgeS002G001082P06LogP5 := by
  have hBridge1 : q11EdgeS002G001082P06LogP5 = N3.frac (1219865234131471167182565590709181350178466122820010459146652939625461320846027566924821579001) (2286239369980200986253463863999205343661639619134122766456221932491710178922346408656444706251432400254634840704249) := rfl
  have hBridge2 : q11EdgeS002G001082P06LogP4 = N3.frac (294475713924406636240205260288970461965089506171046424678078214527245983201) (30711240527088442314974700409115018896806029535264272853930311699234634278435854155924741601) := rfl
  have hBridge3 : q11EdgeS002G001082P06LogY = N3.frac (-2035312901) (272842594043) := rfl
  have hInt4 : (272842594043 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (272842594043 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (74443081124113299085849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-2035312901 : Int) * (-2035312901 : Int) * (74443081124113299085849 : Int) = (4142498604977035801 : Int) * 272842594043 * 272842594043 := rfl
  have hBridge8 : (q11EdgeS002G001082P06LogY * q11EdgeS002G001082P06LogY) = N3.frac (4142498604977035801) (74443081124113299085849) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G001082P06LogY ^ 2) = (q11EdgeS002G001082P06LogY * q11EdgeS002G001082P06LogY) := pow_two q11EdgeS002G001082P06LogY
  have hBridge10 : (q11EdgeS002G001082P06LogY ^ 2) = N3.frac (4142498604977035801) (74443081124113299085849) := hBridge9.trans hBridge8
  have hInt11 : (30711240527088442314974700409115018896806029535264272853930311699234634278435854155924741601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (74443081124113299085849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2286239369980200986253463863999205343661639619134122766456221932491710178922346408656444706251432400254634840704249 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (294475713924406636240205260288970461965089506171046424678078214527245983201 : Int) * (4142498604977035801 : Int) * (2286239369980200986253463863999205343661639619134122766456221932491710178922346408656444706251432400254634840704249 : Int) = (1219865234131471167182565590709181350178466122820010459146652939625461320846027566924821579001 : Int) * 30711240527088442314974700409115018896806029535264272853930311699234634278435854155924741601 * 74443081124113299085849 := rfl
  have hBridge15 : (q11EdgeS002G001082P06LogP4 * (q11EdgeS002G001082P06LogY ^ 2)) = N3.frac (1219865234131471167182565590709181350178466122820010459146652939625461320846027566924821579001) (2286239369980200986253463863999205343661639619134122766456221932491710178922346408656444706251432400254634840704249) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (2286239369980200986253463863999205343661639619134122766456221932491710178922346408656444706251432400254634840704249 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (2286239369980200986253463863999205343661639619134122766456221932491710178922346408656444706251432400254634840704249 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1219865234131471167182565590709181350178466122820010459146652939625461320846027566924821579001 : Int) * 2286239369980200986253463863999205343661639619134122766456221932491710178922346408656444706251432400254634840704249 = (1219865234131471167182565590709181350178466122820010459146652939625461320846027566924821579001 : Int) * 2286239369980200986253463863999205343661639619134122766456221932491710178922346408656444706251432400254634840704249 := rfl
  have hBridge19 : (q11EdgeS002G001082P06LogP4 * (q11EdgeS002G001082P06LogY ^ 2)) = q11EdgeS002G001082P06LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G001082P06LogY ^ 2) 4 q11EdgeS002G001082P06LogP4 q11EdgeS002G001082P06LogP5 q11EdgeS002G001082P06LogP4_exact hBridge19
theorem q11EdgeS002G001082P06LogP6_exact : (q11EdgeS002G001082P06LogY ^ 2) ^ (6 : Nat) = q11EdgeS002G001082P06LogP6 := by
  have hBridge1 : q11EdgeS002G001082P06LogP6 = N3.frac (5053290030649604468661723043787841998250714223169065011541222131451697635796632536538906505479192372825326814801) (170194702888577781124142169718667152140938602600753263395092211953390461173242363550084319188954615478878522330038895600772973147070072401) := rfl
  have hBridge2 : q11EdgeS002G001082P06LogP5 = N3.frac (1219865234131471167182565590709181350178466122820010459146652939625461320846027566924821579001) (2286239369980200986253463863999205343661639619134122766456221932491710178922346408656444706251432400254634840704249) := rfl
  have hBridge3 : q11EdgeS002G001082P06LogY = N3.frac (-2035312901) (272842594043) := rfl
  have hInt4 : (272842594043 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (272842594043 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (74443081124113299085849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-2035312901 : Int) * (-2035312901 : Int) * (74443081124113299085849 : Int) = (4142498604977035801 : Int) * 272842594043 * 272842594043 := rfl
  have hBridge8 : (q11EdgeS002G001082P06LogY * q11EdgeS002G001082P06LogY) = N3.frac (4142498604977035801) (74443081124113299085849) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G001082P06LogY ^ 2) = (q11EdgeS002G001082P06LogY * q11EdgeS002G001082P06LogY) := pow_two q11EdgeS002G001082P06LogY
  have hBridge10 : (q11EdgeS002G001082P06LogY ^ 2) = N3.frac (4142498604977035801) (74443081124113299085849) := hBridge9.trans hBridge8
  have hInt11 : (2286239369980200986253463863999205343661639619134122766456221932491710178922346408656444706251432400254634840704249 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (74443081124113299085849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (170194702888577781124142169718667152140938602600753263395092211953390461173242363550084319188954615478878522330038895600772973147070072401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1219865234131471167182565590709181350178466122820010459146652939625461320846027566924821579001 : Int) * (4142498604977035801 : Int) * (170194702888577781124142169718667152140938602600753263395092211953390461173242363550084319188954615478878522330038895600772973147070072401 : Int) = (5053290030649604468661723043787841998250714223169065011541222131451697635796632536538906505479192372825326814801 : Int) * 2286239369980200986253463863999205343661639619134122766456221932491710178922346408656444706251432400254634840704249 * 74443081124113299085849 := rfl
  have hBridge15 : (q11EdgeS002G001082P06LogP5 * (q11EdgeS002G001082P06LogY ^ 2)) = N3.frac (5053290030649604468661723043787841998250714223169065011541222131451697635796632536538906505479192372825326814801) (170194702888577781124142169718667152140938602600753263395092211953390461173242363550084319188954615478878522330038895600772973147070072401) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (170194702888577781124142169718667152140938602600753263395092211953390461173242363550084319188954615478878522330038895600772973147070072401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (170194702888577781124142169718667152140938602600753263395092211953390461173242363550084319188954615478878522330038895600772973147070072401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (5053290030649604468661723043787841998250714223169065011541222131451697635796632536538906505479192372825326814801 : Int) * 170194702888577781124142169718667152140938602600753263395092211953390461173242363550084319188954615478878522330038895600772973147070072401 = (5053290030649604468661723043787841998250714223169065011541222131451697635796632536538906505479192372825326814801 : Int) * 170194702888577781124142169718667152140938602600753263395092211953390461173242363550084319188954615478878522330038895600772973147070072401 := rfl
  have hBridge19 : (q11EdgeS002G001082P06LogP5 * (q11EdgeS002G001082P06LogY ^ 2)) = q11EdgeS002G001082P06LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G001082P06LogY ^ 2) 5 q11EdgeS002G001082P06LogP5 q11EdgeS002G001082P06LogP6 q11EdgeS002G001082P06LogP5_exact hBridge19
def q11EdgeS002G001082P06LogPositive : QI := ⟨((23303722355 : Rat) / 34359738368), ((372859557681 : Rat) / 549755813888)⟩
theorem q11EdgeS002G001082P06LogPositive_exact : logPos q11EdgeS002G001082P06LogArgument q11EdgeS002G001082P06LogK = q11EdgeS002G001082P06LogPositive := by
  refine q11LogPos082_exact q11EdgeS002G001082P06LogArgument q11EdgeS002G001082P06LogK q11EdgeS002G001082P06LogDown q11EdgeS002G001082P06LogUp q11EdgeS002G001082P06LogY q11EdgeS002G001082P06LogH0 q11EdgeS002G001082P06LogP6 q11EdgeS002G001082P06LogPositive
    q11EdgeS002G001082P06LogDown_exact q11EdgeS002G001082P06LogUp_exact q11EdgeS002G001082P06LogY_exact q11EdgeS002G001082P06LogH0_exact q11EdgeS002G001082P06LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G001082P06LogDown = N3.frac (135403640571) (137438953472) := rfl
  have hBridge5 : q11EdgeS002G001082P06LogUp = N3.frac (1083229124569) (1099511627776) := rfl
  have hBridge6 : q11EdgeS002G001082P06LogY = N3.frac (-2035312901) (272842594043) := rfl
  have hBridge7 : q11EdgeS002G001082P06LogH0 = N3.frac (7921966362455682291336823374041079375980448461683153054734310254370548370919191373850106339954235516137749705248565772) (7921819416981396417368252288757246515787581280299735385770808996083775769965930305994580907161213266882309723040222785) := rfl
  have hBridge8 : q11EdgeS002G001082P06LogP6 = N3.frac (5053290030649604468661723043787841998250714223169065011541222131451697635796632536538906505479192372825326814801) (170194702888577781124142169718667152140938602600753263395092211953390461173242363550084319188954615478878522330038895600772973147070072401) := rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : 0 < (137438953472 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 137438953471 rfl
  have hInt11 : (0 : Int) * 137438953472 < (135403640571 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 135403640570 rfl
  have hBridge12 : (0 : Rat) < q11EdgeS002G001082P06LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (272842594043 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 272842594042 rfl
  have hInt14 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt15 : (-2035312901 : Int) * 1 < (0 : Int) * 272842594043 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2035312900 rfl
  have hBridge16 : q11EdgeS002G001082P06LogY < (0 : Rat) := by simpa only [hBridge6, hBridge1] using N3.lt hInt13 hInt14 hInt15
  have hBridge17 : (-q11EdgeS002G001082P06LogY) = N3.frac (2035312901) (272842594043) := (congrArg (fun a : Rat => -a) hBridge6).trans (N3.neg (-2035312901) (272842594043))
  have hInt18 : (272842594043 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (7921819416981396417368252288757246515787581280299735385770808996083775769965930305994580907161213266882309723040222785 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (2161409759269410083187260653657799024081507229681686895220186837558178009223454074419310207810505582931315848021655269088033869755 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (-2035312901 : Int) * (7921966362455682291336823374041079375980448461683153054734310254370548370919191373850106339954235516137749705248565772 : Int) * (2161409759269410083187260653657799024081507229681686895220186837558178009223454074419310207810505582931315848021655269088033869755 : Int) = (-16123680338794092208315077149544157357898036277829325586658300788056968733776363431685035473930747295587555668201353327498624572 : Int) * 272842594043 * 7921819416981396417368252288757246515787581280299735385770808996083775769965930305994580907161213266882309723040222785 := rfl
  have hBridge22 : (q11EdgeS002G001082P06LogY * q11EdgeS002G001082P06LogH0) = N3.frac (-16123680338794092208315077149544157357898036277829325586658300788056968733776363431685035473930747295587555668201353327498624572) (2161409759269410083187260653657799024081507229681686895220186837558178009223454074419310207810505582931315848021655269088033869755) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (2161409759269410083187260653657799024081507229681686895220186837558178009223454074419310207810505582931315848021655269088033869755 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (2161409759269410083187260653657799024081507229681686895220186837558178009223454074419310207810505582931315848021655269088033869755 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (2 : Int) * (-16123680338794092208315077149544157357898036277829325586658300788056968733776363431685035473930747295587555668201353327498624572 : Int) * (2161409759269410083187260653657799024081507229681686895220186837558178009223454074419310207810505582931315848021655269088033869755 : Int) = (-32247360677588184416630154299088314715796072555658651173316601576113937467552726863370070947861494591175111336402706654997249144 : Int) * 1 * 2161409759269410083187260653657799024081507229681686895220186837558178009223454074419310207810505582931315848021655269088033869755 := rfl
  have hBridge27 : ((2 : Rat) * (q11EdgeS002G001082P06LogY * q11EdgeS002G001082P06LogH0)) = N3.frac (-32247360677588184416630154299088314715796072555658651173316601576113937467552726863370070947861494591175111336402706654997249144) (2161409759269410083187260653657799024081507229681686895220186837558178009223454074419310207810505582931315848021655269088033869755) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge22).trans (N3.mul hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (272842594043 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (170194702888577781124142169718667152140938602600753263395092211953390461173242363550084319188954615478878522330038895600772973147070072401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (46436364228497226996884030199167509310629029470385026650514596304549825635359519692145476198891979160654816709006512856801758909372179898980661307243 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (2035312901 : Int) * (5053290030649604468661723043787841998250714223169065011541222131451697635796632536538906505479192372825326814801 : Int) * (46436364228497226996884030199167509310629029470385026650514596304549825635359519692145476198891979160654816709006512856801758909372179898980661307243 : Int) = (10285026391875825385614455115910382725989298090880191122097563297450358056488085613973990299034627423472189485705713047701 : Int) * 272842594043 * 170194702888577781124142169718667152140938602600753263395092211953390461173242363550084319188954615478878522330038895600772973147070072401 := rfl
  have hBridge32 : ((-q11EdgeS002G001082P06LogY) * q11EdgeS002G001082P06LogP6) = N3.frac (10285026391875825385614455115910382725989298090880191122097563297450358056488085613973990299034627423472189485705713047701) (46436364228497226996884030199167509310629029470385026650514596304549825635359519692145476198891979160654816709006512856801758909372179898980661307243) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge8).trans (N3.mul hInt28 hInt29 hInt30 hInt31)
  have hInt33 : (272842594043 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (272842594043 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (74443081124113299085849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (-2035312901 : Int) * (-2035312901 : Int) * (74443081124113299085849 : Int) = (4142498604977035801 : Int) * 272842594043 * 272842594043 := rfl
  have hBridge37 : (q11EdgeS002G001082P06LogY * q11EdgeS002G001082P06LogY) = N3.frac (4142498604977035801) (74443081124113299085849) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt33 hInt34 hInt35 hInt36)
  have hBridge38 : (q11EdgeS002G001082P06LogY ^ 2) = (q11EdgeS002G001082P06LogY * q11EdgeS002G001082P06LogY) := pow_two q11EdgeS002G001082P06LogY
  have hBridge39 : (q11EdgeS002G001082P06LogY ^ 2) = N3.frac (4142498604977035801) (74443081124113299085849) := hBridge38.trans hBridge37
  have hInt40 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (74443081124113299085849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : (74443081124113299085849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt43 : ((1 : Int) * 74443081124113299085849 - (4142498604977035801 : Int) * 1) * (74443081124113299085849 : Int) = (74438938625508322050048 : Int) * 1 * 74443081124113299085849 := rfl
  have hBridge44 : ((1 : Rat) - (q11EdgeS002G001082P06LogY ^ 2)) = N3.frac (74438938625508322050048) (74443081124113299085849) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge39).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (46436364228497226996884030199167509310629029470385026650514596304549825635359519692145476198891979160654816709006512856801758909372179898980661307243 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (74443081124113299085849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (46433780206300240768299630846675796207657395260477216321789270458611035855997270061853215786919083070140362799653916304645475429753206131871434407936 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt48 : (74438938625508322050048 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (10285026391875825385614455115910382725989298090880191122097563297450358056488085613973990299034627423472189485705713047701 : Int) * 74443081124113299085849 * (46433780206300240768299630846675796207657395260477216321789270458611035855997270061853215786919083070140362799653916304645475429753206131871434407936 : Int) = (10285026391875825385614455115910382725989298090880191122097563297450358056488085613973990299034627423472189485705713047701 : Int) * 46436364228497226996884030199167509310629029470385026650514596304549825635359519692145476198891979160654816709006512856801758909372179898980661307243 * (74438938625508322050048 : Int) := rfl
  have hBridge50 : (((-q11EdgeS002G001082P06LogY) * q11EdgeS002G001082P06LogP6) / ((1 : Rat) - (q11EdgeS002G001082P06LogY ^ 2))) = N3.frac (10285026391875825385614455115910382725989298090880191122097563297450358056488085613973990299034627423472189485705713047701) (46433780206300240768299630846675796207657395260477216321789270458611035855997270061853215786919083070140362799653916304645475429753206131871434407936) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge32 hBridge44).trans (N3.div hInt45 hInt48 hInt46 hInt47 hInt49)
  have hInt51 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt52 : (46433780206300240768299630846675796207657395260477216321789270458611035855997270061853215786919083070140362799653916304645475429753206131871434407936 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt53 : (23216890103150120384149815423337898103828697630238608160894635229305517927998635030926607893459541535070181399826958152322737714876603065935717203968 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (2 : Int) * (10285026391875825385614455115910382725989298090880191122097563297450358056488085613973990299034627423472189485705713047701 : Int) * (23216890103150120384149815423337898103828697630238608160894635229305517927998635030926607893459541535070181399826958152322737714876603065935717203968 : Int) = (10285026391875825385614455115910382725989298090880191122097563297450358056488085613973990299034627423472189485705713047701 : Int) * 1 * 46433780206300240768299630846675796207657395260477216321789270458611035855997270061853215786919083070140362799653916304645475429753206131871434407936 := rfl
  have hBridge55 : ((2 : Rat) * (((-q11EdgeS002G001082P06LogY) * q11EdgeS002G001082P06LogP6) / ((1 : Rat) - (q11EdgeS002G001082P06LogY ^ 2)))) = N3.frac (10285026391875825385614455115910382725989298090880191122097563297450358056488085613973990299034627423472189485705713047701) (23216890103150120384149815423337898103828697630238608160894635229305517927998635030926607893459541535070181399826958152322737714876603065935717203968) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge50).trans (N3.mul hInt51 hInt52 hInt53 hInt54)
  have hInt56 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge57 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt56
  have hBridge58 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge60 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge61 : (q11EdgeS002G001082P06LogK : Rat) = (1 : Rat) := by simp only [q11EdgeS002G001082P06LogK, Int.cast_ofNat, Int.cast_one]
  have hBridge62 : (q11EdgeS002G001082P06LogK : Rat) = N3.frac (1) (1) := hBridge61.trans hBridge60
  have hInt63 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt64 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt65 : (0 : Int) * 1 ≤ (1 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1 rfl
  have hBridge66 : (0 : Rat) ≤ (q11EdgeS002G001082P06LogK : Rat) := by simpa only [hBridge1, hBridge62] using N3.le hInt63 hInt64 hInt65
  have hInt67 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt68 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : ((1083229124569 : Int) * 137438953472 - (135403640571 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 137438953472 := rfl
  have hBridge71 : (q11EdgeS002G001082P06LogUp - q11EdgeS002G001082P06LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt67 hInt68 hInt69 hInt70)
  have hInt72 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt73 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (1083229124568 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (135403640571 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : (1 : Int) * 137438953472 * (1083229124568 : Int) = (1 : Int) * 1099511627776 * (135403640571 : Int) := rfl
  have hBridge77 : ((q11EdgeS002G001082P06LogUp - q11EdgeS002G001082P06LogDown) / q11EdgeS002G001082P06LogDown) = N3.frac (1) (1083229124568) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge71 hBridge4).trans (N3.div hInt72 hInt75 hInt73 hInt74 hInt76)
  have hInt78 : (2161409759269410083187260653657799024081507229681686895220186837558178009223454074419310207810505582931315848021655269088033869755 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt79 : (23216890103150120384149815423337898103828697630238608160894635229305517927998635030926607893459541535070181399826958152322737714876603065935717203968 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt80 : (26815508069138389043693036813955272309922145762925592425833303689847873206838423460720232116945770473006059516800136665932762060682476541155753370583040 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt81 : ((-32247360677588184416630154299088314715796072555658651173316601576113937467552726863370070947861494591175111336402706654997249144 : Int) * 23216890103150120384149815423337898103828697630238608160894635229305517927998635030926607893459541535070181399826958152322737714876603065935717203968 - (10285026391875825385614455115910382725989298090880191122097563297450358056488085613973990299034627423472189485705713047701 : Int) * 2161409759269410083187260653657799024081507229681686895220186837558178009223454074419310207810505582931315848021655269088033869755) * (26815508069138389043693036813955272309922145762925592425833303689847873206838423460720232116945770473006059516800136665932762060682476541155753370583040 : Int) = (-400076550385602886217163740790051929210070869661438341748258398278514373737082084112106467146909929599665174281653829588177032008814516214878352287807 : Int) * 2161409759269410083187260653657799024081507229681686895220186837558178009223454074419310207810505582931315848021655269088033869755 * 23216890103150120384149815423337898103828697630238608160894635229305517927998635030926607893459541535070181399826958152322737714876603065935717203968 := rfl
  have hBridge82 : (((2 : Rat) * (q11EdgeS002G001082P06LogY * q11EdgeS002G001082P06LogH0)) - ((2 : Rat) * (((-q11EdgeS002G001082P06LogY) * q11EdgeS002G001082P06LogP6) / ((1 : Rat) - (q11EdgeS002G001082P06LogY ^ 2))))) = N3.frac (-400076550385602886217163740790051929210070869661438341748258398278514373737082084112106467146909929599665174281653829588177032008814516214878352287807) (26815508069138389043693036813955272309922145762925592425833303689847873206838423460720232116945770473006059516800136665932762060682476541155753370583040) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge27 hBridge55).trans (N3.sub hInt78 hInt79 hInt80 hInt81)
  have hInt83 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt84 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt85 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt86 : (1 : Int) * (693147180559945309417 : Int) * (1000000000000000000000 : Int) = (693147180559945309417 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge87 : ((q11EdgeS002G001082P06LogK : Rat) * L2.lo) = N3.frac (693147180559945309417) (1000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge58).trans (N3.mul hInt83 hInt84 hInt85 hInt86)
  have hInt88 : (26815508069138389043693036813955272309922145762925592425833303689847873206838423460720232116945770473006059516800136665932762060682476541155753370583040 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt90 : (2557326132692183403367332154651190978042807174961623423178987854943072624858705850669882976240708396244626952819837252229000288074729589572501504000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt91 : ((-400076550385602886217163740790051929210070869661438341748258398278514373737082084112106467146909929599665174281653829588177032008814516214878352287807 : Int) * 1000000000000000000000 + (693147180559945309417 : Int) * 26815508069138389043693036813955272309922145762925592425833303689847873206838423460720232116945770473006059516800136665932762060682476541155753370583040) * (2557326132692183403367332154651190978042807174961623423178987854943072624858705850669882976240708396244626952819837252229000288074729589572501504000000000000000000000 : Int) = (1734449125577939460001880359087262148828802805198405535359325559850158159947941114215325189466184940823269985124336620928601178657325762623755826409780920763784503793 : Int) * 26815508069138389043693036813955272309922145762925592425833303689847873206838423460720232116945770473006059516800136665932762060682476541155753370583040 * 1000000000000000000000 := rfl
  have hBridge92 : ((((2 : Rat) * (q11EdgeS002G001082P06LogY * q11EdgeS002G001082P06LogH0)) - ((2 : Rat) * (((-q11EdgeS002G001082P06LogY) * q11EdgeS002G001082P06LogP6) / ((1 : Rat) - (q11EdgeS002G001082P06LogY ^ 2))))) + ((q11EdgeS002G001082P06LogK : Rat) * L2.lo)) = N3.frac (1734449125577939460001880359087262148828802805198405535359325559850158159947941114215325189466184940823269985124336620928601178657325762623755826409780920763784503793) (2557326132692183403367332154651190978042807174961623423178987854943072624858705850669882976240708396244626952819837252229000288074729589572501504000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge82 hBridge87).trans (N3.add hInt88 hInt89 hInt90 hInt91)
  have hInt93 : (2161409759269410083187260653657799024081507229681686895220186837558178009223454074419310207810505582931315848021655269088033869755 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (23216890103150120384149815423337898103828697630238608160894635229305517927998635030926607893459541535070181399826958152322737714876603065935717203968 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt95 : (26815508069138389043693036813955272309922145762925592425833303689847873206838423460720232116945770473006059516800136665932762060682476541155753370583040 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt96 : ((-32247360677588184416630154299088314715796072555658651173316601576113937467552726863370070947861494591175111336402706654997249144 : Int) * 23216890103150120384149815423337898103828697630238608160894635229305517927998635030926607893459541535070181399826958152322737714876603065935717203968 + (10285026391875825385614455115910382725989298090880191122097563297450358056488085613973990299034627423472189485705713047701 : Int) * 2161409759269410083187260653657799024081507229681686895220186837558178009223454074419310207810505582931315848021655269088033869755) * (26815508069138389043693036813955272309922145762925592425833303689847873206838423460720232116945770473006059516800136665932762060682476541155753370583040 : Int) = (-400076550385602886217163717031640963976914228892047023995274301243235783803840592066735250036582819112187406001736238818187683788056804234681212098497 : Int) * 2161409759269410083187260653657799024081507229681686895220186837558178009223454074419310207810505582931315848021655269088033869755 * 23216890103150120384149815423337898103828697630238608160894635229305517927998635030926607893459541535070181399826958152322737714876603065935717203968 := rfl
  have hBridge97 : (((2 : Rat) * (q11EdgeS002G001082P06LogY * q11EdgeS002G001082P06LogH0)) + ((2 : Rat) * (((-q11EdgeS002G001082P06LogY) * q11EdgeS002G001082P06LogP6) / ((1 : Rat) - (q11EdgeS002G001082P06LogY ^ 2))))) = N3.frac (-400076550385602886217163717031640963976914228892047023995274301243235783803840592066735250036582819112187406001736238818187683788056804234681212098497) (26815508069138389043693036813955272309922145762925592425833303689847873206838423460720232116945770473006059516800136665932762060682476541155753370583040) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge27 hBridge55).trans (N3.add hInt93 hInt94 hInt95 hInt96)
  have hInt98 : (26815508069138389043693036813955272309922145762925592425833303689847873206838423460720232116945770473006059516800136665932762060682476541155753370583040 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (1083229124568 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt100 : (26815508069138389043693036813955272309922145762925592425833303689847873206838423460720232116945770473006059516800136665932762060682476541155753370583040 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt101 : ((-400076550385602886217163717031640963976914228892047023995274301243235783803840592066735250036582819112187406001736238818187683788056804234681212098497 : Int) * 1083229124568 + (1 : Int) * 26815508069138389043693036813955272309922145762925592425833303689847873206838423460720232116945770473006059516800136665932762060682476541155753370583040) * (26815508069138389043693036813955272309922145762925592425833303689847873206838423460720232116945770473006059516800136665932762060682476541155753370583040 : Int) = (-400076550360847728272317452603635833440146683335324917355619886029682500640315154608172259087812452356387178684628459134188975306672310326579749345217 : Int) * 26815508069138389043693036813955272309922145762925592425833303689847873206838423460720232116945770473006059516800136665932762060682476541155753370583040 * 1083229124568 := rfl
  have hBridge102 : ((((2 : Rat) * (q11EdgeS002G001082P06LogY * q11EdgeS002G001082P06LogH0)) + ((2 : Rat) * (((-q11EdgeS002G001082P06LogY) * q11EdgeS002G001082P06LogP6) / ((1 : Rat) - (q11EdgeS002G001082P06LogY ^ 2))))) + ((q11EdgeS002G001082P06LogUp - q11EdgeS002G001082P06LogDown) / q11EdgeS002G001082P06LogDown)) = N3.frac (-400076550360847728272317452603635833440146683335324917355619886029682500640315154608172259087812452356387178684628459134188975306672310326579749345217) (26815508069138389043693036813955272309922145762925592425833303689847873206838423460720232116945770473006059516800136665932762060682476541155753370583040) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge97 hBridge77).trans (N3.add hInt98 hInt99 hInt100 hInt101)
  have hInt103 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt105 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt106 : (1 : Int) * (693147180559945309418 : Int) * (500000000000000000000 : Int) = (346573590279972654709 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge107 : ((q11EdgeS002G001082P06LogK : Rat) * L2.hi) = N3.frac (346573590279972654709) (500000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge59).trans (N3.mul hInt103 hInt104 hInt105 hInt106)
  have hInt108 : (26815508069138389043693036813955272309922145762925592425833303689847873206838423460720232116945770473006059516800136665932762060682476541155753370583040 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt110 : (2557326132692183403367332154651190978042807174961623423178987854943072624858705850669882976240708396244626952819837252229000288074729589572501504000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt111 : ((-400076550360847728272317452603635833440146683335324917355619886029682500640315154608172259087812452356387178684628459134188975306672310326579749345217 : Int) * 500000000000000000000 + (346573590279972654709 : Int) * 26815508069138389043693036813955272309922145762925592425833303689847873206838423460720232116945770473006059516800136665932762060682476541155753370583040) * (2557326132692183403367332154651190978042807174961623423178987854943072624858705850669882976240708396244626952819837252229000288074729589572501504000000000000000000000 : Int) = (1734449125580300295837495688472595637752220585420351173701473449751486958768684697245432886120117121295071573918469916076210328229597333073034788068570791649743724047 : Int) * 26815508069138389043693036813955272309922145762925592425833303689847873206838423460720232116945770473006059516800136665932762060682476541155753370583040 * 500000000000000000000 := rfl
  have hBridge112 : (((((2 : Rat) * (q11EdgeS002G001082P06LogY * q11EdgeS002G001082P06LogH0)) + ((2 : Rat) * (((-q11EdgeS002G001082P06LogY) * q11EdgeS002G001082P06LogP6) / ((1 : Rat) - (q11EdgeS002G001082P06LogY ^ 2))))) + ((q11EdgeS002G001082P06LogUp - q11EdgeS002G001082P06LogDown) / q11EdgeS002G001082P06LogDown)) + ((q11EdgeS002G001082P06LogK : Rat) * L2.hi)) = N3.frac (1734449125580300295837495688472595637752220585420351173701473449751486958768684697245432886120117121295071573918469916076210328229597333073034788068570791649743724047) (2557326132692183403367332154651190978042807174961623423178987854943072624858705850669882976240708396244626952819837252229000288074729589572501504000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge102 hBridge107).trans (N3.add hInt108 hInt109 hInt110 hInt111)
  have hInt113 : 0 < (2557326132692183403367332154651190978042807174961623423178987854943072624858705850669882976240708396244626952819837252229000288074729589572501504000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt114 : (745719115360 : Int) * 2557326132692183403367332154651190978042807174961623423178987854943072624858705850669882976240708396244626952819837252229000288074729589572501504000000000000000000000 ≤ (1734449125577939460001880359087262148828802805198405535359325559850158159947941114215325189466184940823269985124336620928601178657325762623755826409780920763784503793 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 635069676688938151070153369493193573571343740211029244037788125542429954685935598195649125984257473161170637990467659955932262324647197432808756536776955525876154368 rfl
  have hInt115 : (1734449125577939460001880359087262148828802805198405535359325559850158159947941114215325189466184940823269985124336620928601178657325762623755826409780920763784503793 : Int) * 1099511627776 < ((745719115360 : Int)+1) * 2557326132692183403367332154651190978042807174961623423178987854943072624858705850669882976240708396244626952819837252229000288074729589572501504000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1922256456003245252297178785157997404471463434750594179141199729400642670172770252474233850256450923083456314829369592273068025750082392139692747463223044474123845631 rfl
  have hBridge116 : (rdn ((((2 : Rat) * (q11EdgeS002G001082P06LogY * q11EdgeS002G001082P06LogH0)) - ((2 : Rat) * (((-q11EdgeS002G001082P06LogY) * q11EdgeS002G001082P06LogP6) / ((1 : Rat) - (q11EdgeS002G001082P06LogY ^ 2))))) + ((q11EdgeS002G001082P06LogK : Rat) * L2.lo))) = N3.frac (745719115360) 1099511627776 := root129_rdn_cert (745719115360 : Int) hInt113 hBridge92 hInt114 hInt115
  have hInt117 : 0 < (2557326132692183403367332154651190978042807174961623423178987854943072624858705850669882976240708396244626952819837252229000288074729589572501504000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt118 : ((745719115362 : Int)-1) * 2557326132692183403367332154651190978042807174961623423178987854943072624858705850669882976240708396244626952819837252229000288074729589572501504000000000000000000000 < (1734449125580300295837495688472595637752220585420351173701473449751486958768684697245432886120117121295071573918469916076210328229597333073034788068570791649743724047 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 673509996526078714749251161634351932660603936607830274392459887381963541967553712076766451403113639257043992037008648566300552864488386827451288698670480157124329471 rfl
  have hInt119 : (1734449125580300295837495688472595637752220585420351173701473449751486958768684697245432886120117121295071573918469916076210328229597333073034788068570791649743724047 : Int) * 1099511627776 ≤ (745719115362 : Int) * 2557326132692183403367332154651190978042807174961623423178987854943072624858705850669882976240708396244626952819837252229000288074729589572501504000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1883816136166104688618080993016839045382203238353793148786527967561109082891152138593116524837594756987582960782828603662699735210241202745050215301329519842875670528 rfl
  have hBridge120 : (rup (((((2 : Rat) * (q11EdgeS002G001082P06LogY * q11EdgeS002G001082P06LogH0)) + ((2 : Rat) * (((-q11EdgeS002G001082P06LogY) * q11EdgeS002G001082P06LogP6) / ((1 : Rat) - (q11EdgeS002G001082P06LogY ^ 2))))) + ((q11EdgeS002G001082P06LogUp - q11EdgeS002G001082P06LogDown) / q11EdgeS002G001082P06LogDown)) + ((q11EdgeS002G001082P06LogK : Rat) * L2.hi))) = N3.frac (745719115362) 1099511627776 := root129_rup_cert (745719115362 : Int) hInt117 hBridge112 hInt118 hInt119
  have hBridge121 : q11EdgeS002G001082P06LogPositive.lo = N3.frac (23303722355) (34359738368) := rfl
  have hBridge122 : q11EdgeS002G001082P06LogPositive.hi = N3.frac (372859557681) (549755813888) := rfl
  have hInt123 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt124 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt125 : (745719115360 : Int) * 34359738368 = (23303722355 : Int) * 1099511627776 := rfl
  have hBridge126 : (rdn ((((2 : Rat) * (q11EdgeS002G001082P06LogY * q11EdgeS002G001082P06LogH0)) - ((2 : Rat) * (((-q11EdgeS002G001082P06LogY) * q11EdgeS002G001082P06LogP6) / ((1 : Rat) - (q11EdgeS002G001082P06LogY ^ 2))))) + ((q11EdgeS002G001082P06LogK : Rat) * L2.lo))) = q11EdgeS002G001082P06LogPositive.lo := by simpa only [hBridge116, hBridge121] using N3.eq hInt123 hInt124 hInt125
  have hInt127 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt128 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt129 : (745719115362 : Int) * 549755813888 = (372859557681 : Int) * 1099511627776 := rfl
  have hBridge130 : (rup (((((2 : Rat) * (q11EdgeS002G001082P06LogY * q11EdgeS002G001082P06LogH0)) + ((2 : Rat) * (((-q11EdgeS002G001082P06LogY) * q11EdgeS002G001082P06LogP6) / ((1 : Rat) - (q11EdgeS002G001082P06LogY ^ 2))))) + ((q11EdgeS002G001082P06LogUp - q11EdgeS002G001082P06LogDown) / q11EdgeS002G001082P06LogDown)) + ((q11EdgeS002G001082P06LogK : Rat) * L2.hi))) = q11EdgeS002G001082P06LogPositive.hi := by simpa only [hBridge120, hBridge122] using N3.eq hInt127 hInt128 hInt129
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge66, abs_of_neg hBridge16]
  exact ⟨hBridge126, hBridge130⟩
def q11EdgeS002G001082P06LogValue : QI := ⟨((23303722355 : Rat) / 34359738368), ((372859557681 : Rat) / 549755813888)⟩
theorem q11EdgeS002G001082P06LogValue_exact : logI q11EdgeS002G001082P06LogArgument = q11EdgeS002G001082P06LogValue := by
  refine q11LogI082_exact q11EdgeS002G001082P06LogArgument q11EdgeS002G001082P06LogK q11EdgeS002G001082P06LogPositive q11EdgeS002G001082P06LogValue q11EdgeS002G001082P06LogK_exact q11EdgeS002G001082P06LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G001082P06LogArgument = N3.frac (49646278528219485176435092984223068001572561) (25196267012908894844929516528876464025000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (25196267012908894844929516528876464025000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 25196267012908894844929516528876464024999999 rfl
  have hInt7 : (0 : Int) * 25196267012908894844929516528876464025000000 < (49646278528219485176435092984223068001572561 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 49646278528219485176435092984223068001572560 rfl
  have hBridge8 : (0 : Rat) < q11EdgeS002G001082P06LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS002G001082P06LogPositive.lo = N3.frac (23303722355) (34359738368) := rfl
  have hBridge10 : q11EdgeS002G001082P06LogPositive.hi = N3.frac (372859557681) (549755813888) := rfl
  have hBridge11 : q11EdgeS002G001082P06LogValue.lo = N3.frac (23303722355) (34359738368) := rfl
  have hBridge12 : q11EdgeS002G001082P06LogValue.hi = N3.frac (372859557681) (549755813888) := rfl
  have hInt13 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (23303722355 : Int) * 34359738368 = (23303722355 : Int) * 34359738368 := rfl
  have hBridge16 : q11EdgeS002G001082P06LogPositive.lo = q11EdgeS002G001082P06LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (372859557681 : Int) * 549755813888 = (372859557681 : Int) * 549755813888 := rfl
  have hBridge20 : q11EdgeS002G001082P06LogPositive.hi = q11EdgeS002G001082P06LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS002G001082P06AtanMagnitude : Rat := ((7009469501661168843081 : Rat) / 716669961350000000000)
def q11EdgeS002G001082P06AtanReduced : Rat := ((716669961350000000000 : Rat) / 7009469501661168843081)
def q11EdgeS002G001082P06AtanRatio : Rat := ((716669961350000000000 : Rat) / 7009469501661168843081)
def q11EdgeS002G001082P06AtanDown : Rat := ((14052186039 : Rat) / 137438953472)
def q11EdgeS002G001082P06AtanUp : Rat := ((112417488313 : Rat) / 1099511627776)
def q11EdgeS002G001082P06AtanIndex : Nat := 0
theorem q11EdgeS002G001082P06AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS002G001082P06AtanArgument = q11EdgeS002G001082P06AtanMagnitude := by
  have hBridge1 : q11EdgeS002G001082P06AtanArgument = N3.frac (7009469501661168843081) (716669961350000000000) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (716669961350000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 716669961349999999999 rfl
  have hInt5 : (0 : Int) * 716669961350000000000 ≤ (7009469501661168843081 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 7009469501661168843081 rfl
  have hBridge6 : (0 : Rat) ≤ q11EdgeS002G001082P06AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS002G001082P06AtanMagnitude = N3.frac (7009469501661168843081) (716669961350000000000) := rfl
  have hInt8 : (716669961350000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (716669961350000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (7009469501661168843081 : Int) * 716669961350000000000 = (7009469501661168843081 : Int) * 716669961350000000000 := rfl
  have hBridge11 : q11EdgeS002G001082P06AtanArgument = q11EdgeS002G001082P06AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS002G001082P06AtanReduced_exact : q11AtanPArg082 q11EdgeS002G001082P06AtanMagnitude = q11EdgeS002G001082P06AtanReduced := by
  have hBridge1 : q11EdgeS002G001082P06AtanMagnitude = N3.frac (7009469501661168843081) (716669961350000000000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (716669961350000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 716669961349999999999 rfl
  have hInt5 : (1 : Int) * 716669961350000000000 < (7009469501661168843081 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 6292799540311168843080 rfl
  have hBridge6 : (1 : Rat) < q11EdgeS002G001082P06AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (716669961350000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (7009469501661168843081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (7009469501661168843081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) * 716669961350000000000 * (7009469501661168843081 : Int) = (716669961350000000000 : Int) * 1 * (7009469501661168843081 : Int) := rfl
  have hBridge12 : ((1 : Rat) / q11EdgeS002G001082P06AtanMagnitude) = N3.frac (716669961350000000000) (7009469501661168843081) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS002G001082P06AtanReduced = N3.frac (716669961350000000000) (7009469501661168843081) := rfl
  have hInt14 : (7009469501661168843081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7009469501661168843081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (716669961350000000000 : Int) * 7009469501661168843081 = (716669961350000000000 : Int) * 7009469501661168843081 := rfl
  have hBridge17 : ((1 : Rat) / q11EdgeS002G001082P06AtanMagnitude) = q11EdgeS002G001082P06AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS002G001082P06AtanIndex_exact : atIdx q11EdgeS002G001082P06AtanReduced = q11EdgeS002G001082P06AtanIndex := by
  have hBridge1 : q11EdgeS002G001082P06AtanReduced = N3.frac (716669961350000000000) (7009469501661168843081) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (7009469501661168843081 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7009469501661168843080 rfl
  have hInt11 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt12 : (716669961350000000000 : Int) * 8 < (1 : Int) * 7009469501661168843081 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1276109810861168843080 rfl
  have hBridge13 : q11EdgeS002G001082P06AtanReduced < ((1 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge9] using N3.lt hInt10 hInt11 hInt12
  simp only [atIdx, if_pos hBridge13, q11EdgeS002G001082P06AtanIndex]
theorem q11EdgeS002G001082P06AtanRatio_exact : (q11EdgeS002G001082P06AtanReduced - (q11EdgeS002G001082P06AtanIndex : Rat) / 4) / (1 + q11EdgeS002G001082P06AtanReduced * ((q11EdgeS002G001082P06AtanIndex : Rat) / 4)) = q11EdgeS002G001082P06AtanRatio := by
  have hBridge1 : q11EdgeS002G001082P06AtanReduced = N3.frac (716669961350000000000) (7009469501661168843081) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge3 : (q11EdgeS002G001082P06AtanIndex : Rat) = (0 : Rat) := by simp only [q11EdgeS002G001082P06AtanIndex, Nat.cast_zero]
  have hBridge4 : (q11EdgeS002G001082P06AtanIndex : Rat) = N3.frac (0) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (0 : Int) * 1 * (1 : Int) = (0 : Int) * 1 * (4 : Int) := rfl
  have hBridge11 : ((q11EdgeS002G001082P06AtanIndex : Rat) / (4 : Rat)) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (7009469501661168843081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7009469501661168843081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : ((716669961350000000000 : Int) * 1 - (0 : Int) * 7009469501661168843081) * (7009469501661168843081 : Int) = (716669961350000000000 : Int) * 7009469501661168843081 * 1 := rfl
  have hBridge16 : (q11EdgeS002G001082P06AtanReduced - ((q11EdgeS002G001082P06AtanIndex : Rat) / (4 : Rat))) = N3.frac (716669961350000000000) (7009469501661168843081) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (7009469501661168843081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (716669961350000000000 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 7009469501661168843081 * 1 := rfl
  have hBridge22 : (q11EdgeS002G001082P06AtanReduced * ((q11EdgeS002G001082P06AtanIndex : Rat) / (4 : Rat))) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : ((1 : Int) * 1 + (0 : Int) * 1) * (1 : Int) = (1 : Int) * 1 * 1 := rfl
  have hBridge27 : ((1 : Rat) + (q11EdgeS002G001082P06AtanReduced * ((q11EdgeS002G001082P06AtanIndex : Rat) / (4 : Rat)))) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (7009469501661168843081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (7009469501661168843081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (716669961350000000000 : Int) * 1 * (7009469501661168843081 : Int) = (716669961350000000000 : Int) * 7009469501661168843081 * (1 : Int) := rfl
  have hBridge33 : ((q11EdgeS002G001082P06AtanReduced - ((q11EdgeS002G001082P06AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS002G001082P06AtanReduced * ((q11EdgeS002G001082P06AtanIndex : Rat) / (4 : Rat))))) = N3.frac (716669961350000000000) (7009469501661168843081) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS002G001082P06AtanRatio = N3.frac (716669961350000000000) (7009469501661168843081) := rfl
  have hInt35 : (7009469501661168843081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (7009469501661168843081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (716669961350000000000 : Int) * 7009469501661168843081 = (716669961350000000000 : Int) * 7009469501661168843081 := rfl
  have hBridge38 : ((q11EdgeS002G001082P06AtanReduced - ((q11EdgeS002G001082P06AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS002G001082P06AtanReduced * ((q11EdgeS002G001082P06AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS002G001082P06AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS002G001082P06AtanDown_exact : rdn q11EdgeS002G001082P06AtanRatio = q11EdgeS002G001082P06AtanDown := by
  have hBridge1 : q11EdgeS002G001082P06AtanRatio = N3.frac (716669961350000000000) (7009469501661168843081) := rfl
  have hInt2 : 0 < (7009469501661168843081 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : (112417488312 : Int) * 7009469501661168843081 ≤ (716669961350000000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 5786593456283120430728 rfl
  have hInt4 : (716669961350000000000 : Int) * 1099511627776 < ((112417488312 : Int)+1) * 7009469501661168843081 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1222876045378048412352 rfl
  have hBridge5 : (rdn q11EdgeS002G001082P06AtanRatio) = N3.frac (112417488312) 1099511627776 := root129_rdn_cert (112417488312 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS002G001082P06AtanDown = N3.frac (14052186039) (137438953472) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (112417488312 : Int) * 137438953472 = (14052186039 : Int) * 1099511627776 := rfl
  have hBridge10 : (rdn q11EdgeS002G001082P06AtanRatio) = q11EdgeS002G001082P06AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS002G001082P06AtanUp_exact : rup q11EdgeS002G001082P06AtanRatio = q11EdgeS002G001082P06AtanUp := by
  have hBridge1 : q11EdgeS002G001082P06AtanRatio = N3.frac (716669961350000000000) (7009469501661168843081) := rfl
  have hInt2 : 0 < (7009469501661168843081 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : ((112417488313 : Int)-1) * 7009469501661168843081 < (716669961350000000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 5786593456283120430727 rfl
  have hInt4 : (716669961350000000000 : Int) * 1099511627776 ≤ (112417488313 : Int) * 7009469501661168843081 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1222876045378048412353 rfl
  have hBridge5 : (rup q11EdgeS002G001082P06AtanRatio) = N3.frac (112417488313) 1099511627776 := root129_rup_cert (112417488313 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS002G001082P06AtanUp = N3.frac (112417488313) (1099511627776) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (112417488313 : Int) * 1099511627776 = (112417488313 : Int) * 1099511627776 := rfl
  have hBridge10 : (rup q11EdgeS002G001082P06AtanRatio) = q11EdgeS002G001082P06AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS002G001082P06AtanH0 : Rat := ((922683204881525077950798345991194869102465340722713514348270279595802993446477714170210706916026389722779531749293 : Rat) / (385 * 2 ^ 370))
def q11EdgeS002G001082P06AtanH1 : Rat := ((48711016402586945883440271734727576531618684087687964048372686498115910828222906080122538921 : Rat) / (1155 * 2 ^ 296))
def q11EdgeS002G001082P06AtanH2 : Rat := ((515135049621911880066486460953081381277710909245937283732110116218253 : Rat) / (385 * 2 ^ 222))
def q11EdgeS002G001082P06AtanH3 : Rat := ((3893291977491726857077910362411898557161579111 : Rat) / (77 * 2 ^ 148))
def q11EdgeS002G001082P06AtanH4 : Rat := ((206006949853992390816935 : Rat) / (99 * 2 ^ 74))
def q11EdgeS002G001082P06AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS002G001082P06AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS002G001082P06AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS002G001082P06AtanP1 : Rat := ((197463932474666509521 : Rat) / (1 * 2 ^ 74))
def q11EdgeS002G001082P06AtanP2 : Rat := ((38992004628359654942772488404849583649441 : Rat) / (1 * 2 ^ 148))
def q11EdgeS002G001082P06AtanP3 : Rat := ((7699514568986294911333244761351798733538926461922272352827761 : Rat) / (1 * 2 ^ 222))
def q11EdgeS002G001082P06AtanP4 : Rat := ((1520376424938020752770265237743803288515233640613850756626408139541725487979612481 : Rat) / (1 * 2 ^ 296))
def q11EdgeS002G001082P06AtanP5 : Rat := ((300219507710036204922963436007528897581962808781053122890599488725395805928887354251378390766476931601 : Rat) / (1 * 2 ^ 370))
def q11EdgeS002G001082P06AtanP6 : Rat := ((59282524598032210701281950337597568589362258191442260198996635441863849351497829824991771046279429449358096073412932273121 : Rat) / (1 * 2 ^ 444))
theorem q11EdgeS002G001082P06AtanH6_exact : hsum (-q11EdgeS002G001082P06AtanDown ^ 2) 6 0 = q11EdgeS002G001082P06AtanH6 := by
  have hBridge1 : q11EdgeS002G001082P06AtanDown = N3.frac (14052186039) (137438953472) := rfl
  have hInt2 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (14052186039 : Int) * (14052186039 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (197463932474666509521 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge6 : (q11EdgeS002G001082P06AtanDown * q11EdgeS002G001082P06AtanDown) = N3.frac (197463932474666509521) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G001082P06AtanDown ^ 2) = (q11EdgeS002G001082P06AtanDown * q11EdgeS002G001082P06AtanDown) := pow_two q11EdgeS002G001082P06AtanDown
  have hBridge8 : (q11EdgeS002G001082P06AtanDown ^ 2) = N3.frac (197463932474666509521) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G001082P06AtanDown ^ 2)) = N3.frac (-197463932474666509521) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (197463932474666509521) (((1 * 2 ^ 74 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G001082P06AtanH6 = N3.frac (0) (1) := rfl
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge15 : (0 : Rat) = q11EdgeS002G001082P06AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS002G001082P06AtanH5_exact : hsum (-q11EdgeS002G001082P06AtanDown ^ 2) 5 1 = q11EdgeS002G001082P06AtanH5 := by
  have hBridge1 : q11EdgeS002G001082P06AtanDown = N3.frac (14052186039) (137438953472) := rfl
  have hInt2 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (14052186039 : Int) * (14052186039 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (197463932474666509521 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge6 : (q11EdgeS002G001082P06AtanDown * q11EdgeS002G001082P06AtanDown) = N3.frac (197463932474666509521) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G001082P06AtanDown ^ 2) = (q11EdgeS002G001082P06AtanDown * q11EdgeS002G001082P06AtanDown) := pow_two q11EdgeS002G001082P06AtanDown
  have hBridge8 : (q11EdgeS002G001082P06AtanDown ^ 2) = N3.frac (197463932474666509521) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G001082P06AtanDown ^ 2)) = N3.frac (-197463932474666509521) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (197463932474666509521) (((1 * 2 ^ 74 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G001082P06AtanH5 = N3.frac (1) (11) := rfl
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G001082P06AtanH6 = N3.frac (0) (1) := rfl
  have hInt20 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (-197463932474666509521 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 74 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS002G001082P06AtanDown ^ 2)) * q11EdgeS002G001082P06AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS002G001082P06AtanDown ^ 2)) * q11EdgeS002G001082P06AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS002G001082P06AtanDown ^ 2)) * q11EdgeS002G001082P06AtanH6)) = q11EdgeS002G001082P06AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G001082P06AtanDown ^ 2) 5 0 q11EdgeS002G001082P06AtanH6 q11EdgeS002G001082P06AtanH5 q11EdgeS002G001082P06AtanH6_exact hBridge33
private theorem root158SharedFracBridge_b8e476039e9f1d58 : q11EdgeS002G001082P06AtanH4 = N3.frac (206006949853992390816935) (((99 * 2 ^ 74 : Nat) : Int)) := by simp only [q11EdgeS002G001082P06AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G001082P06AtanH4_exact : hsum (-q11EdgeS002G001082P06AtanDown ^ 2) 4 2 = q11EdgeS002G001082P06AtanH4 := by
  have hBridge1 : q11EdgeS002G001082P06AtanDown = N3.frac (14052186039) (137438953472) := rfl
  have hInt2 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (14052186039 : Int) * (14052186039 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (197463932474666509521 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge6 : (q11EdgeS002G001082P06AtanDown * q11EdgeS002G001082P06AtanDown) = N3.frac (197463932474666509521) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G001082P06AtanDown ^ 2) = (q11EdgeS002G001082P06AtanDown * q11EdgeS002G001082P06AtanDown) := pow_two q11EdgeS002G001082P06AtanDown
  have hBridge8 : (q11EdgeS002G001082P06AtanDown ^ 2) = N3.frac (197463932474666509521) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G001082P06AtanDown ^ 2)) = N3.frac (-197463932474666509521) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (197463932474666509521) (((1 * 2 ^ 74 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G001082P06AtanH4 = N3.frac (206006949853992390816935) (((99 * 2 ^ 74 : Nat) : Int)) := root158SharedFracBridge_b8e476039e9f1d58
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G001082P06AtanH5 = N3.frac (1) (11) := rfl
  have hInt20 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (((11 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-197463932474666509521 : Int) * (1 : Int) * (((11 * 2 ^ 74 : Nat) : Int) : Int) = (-197463932474666509521 : Int) * ((1 * 2 ^ 74 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS002G001082P06AtanDown ^ 2)) * q11EdgeS002G001082P06AtanH5) = N3.frac (-197463932474666509521) (((11 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 74 : Nat) : Int) + (-197463932474666509521 : Int) * 9) * (((99 * 2 ^ 74 : Nat) : Int) : Int) = (206006949853992390816935 : Int) * 9 * ((11 * 2 ^ 74 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS002G001082P06AtanDown ^ 2)) * q11EdgeS002G001082P06AtanH5)) = N3.frac (206006949853992390816935) (((99 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (206006949853992390816935 : Int) * ((99 * 2 ^ 74 : Nat) : Int) = (206006949853992390816935 : Int) * ((99 * 2 ^ 74 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS002G001082P06AtanDown ^ 2)) * q11EdgeS002G001082P06AtanH5)) = q11EdgeS002G001082P06AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G001082P06AtanDown ^ 2) 4 1 q11EdgeS002G001082P06AtanH5 q11EdgeS002G001082P06AtanH4 q11EdgeS002G001082P06AtanH5_exact hBridge33
private theorem root158SharedFracBridge_75adb7b3d519df3b : q11EdgeS002G001082P06AtanH3 = N3.frac (3893291977491726857077910362411898557161579111) (((77 * 2 ^ 148 : Nat) : Int)) := by simp only [q11EdgeS002G001082P06AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G001082P06AtanH3_exact : hsum (-q11EdgeS002G001082P06AtanDown ^ 2) 3 3 = q11EdgeS002G001082P06AtanH3 := by
  have hBridge1 : q11EdgeS002G001082P06AtanDown = N3.frac (14052186039) (137438953472) := rfl
  have hInt2 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (14052186039 : Int) * (14052186039 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (197463932474666509521 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge6 : (q11EdgeS002G001082P06AtanDown * q11EdgeS002G001082P06AtanDown) = N3.frac (197463932474666509521) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G001082P06AtanDown ^ 2) = (q11EdgeS002G001082P06AtanDown * q11EdgeS002G001082P06AtanDown) := pow_two q11EdgeS002G001082P06AtanDown
  have hBridge8 : (q11EdgeS002G001082P06AtanDown ^ 2) = N3.frac (197463932474666509521) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G001082P06AtanDown ^ 2)) = N3.frac (-197463932474666509521) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (197463932474666509521) (((1 * 2 ^ 74 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G001082P06AtanH3 = N3.frac (3893291977491726857077910362411898557161579111) (((77 * 2 ^ 148 : Nat) : Int)) := root158SharedFracBridge_75adb7b3d519df3b
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G001082P06AtanH4 = N3.frac (206006949853992390816935) (((99 * 2 ^ 74 : Nat) : Int)) := root158SharedFracBridge_b8e476039e9f1d58
  have hInt20 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((11 * 2 ^ 148 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 148 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-197463932474666509521 : Int) * (206006949853992390816935 : Int) * (((11 * 2 ^ 148 : Nat) : Int) : Int) = (-4519882492808973690339436224887581127282015 : Int) * ((1 * 2 ^ 74 : Nat) : Int) * ((99 * 2 ^ 74 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS002G001082P06AtanDown ^ 2)) * q11EdgeS002G001082P06AtanH4) = N3.frac (-4519882492808973690339436224887581127282015) (((11 * 2 ^ 148 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 148 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 148 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((77 * 2 ^ 148 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 148 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 148 : Nat) : Int) + (-4519882492808973690339436224887581127282015 : Int) * 7) * (((77 * 2 ^ 148 : Nat) : Int) : Int) = (3893291977491726857077910362411898557161579111 : Int) * 7 * ((11 * 2 ^ 148 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS002G001082P06AtanDown ^ 2)) * q11EdgeS002G001082P06AtanH4)) = N3.frac (3893291977491726857077910362411898557161579111) (((77 * 2 ^ 148 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((77 * 2 ^ 148 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 148 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt31 : (((77 * 2 ^ 148 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 148 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt32 : (3893291977491726857077910362411898557161579111 : Int) * ((77 * 2 ^ 148 : Nat) : Int) = (3893291977491726857077910362411898557161579111 : Int) * ((77 * 2 ^ 148 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS002G001082P06AtanDown ^ 2)) * q11EdgeS002G001082P06AtanH4)) = q11EdgeS002G001082P06AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G001082P06AtanDown ^ 2) 3 2 q11EdgeS002G001082P06AtanH4 q11EdgeS002G001082P06AtanH3 q11EdgeS002G001082P06AtanH4_exact hBridge33
private theorem root158SharedFracBridge_6a500c8a415b9a5d : q11EdgeS002G001082P06AtanH2 = N3.frac (515135049621911880066486460953081381277710909245937283732110116218253) (((385 * 2 ^ 222 : Nat) : Int)) := by simp only [q11EdgeS002G001082P06AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G001082P06AtanH2_exact : hsum (-q11EdgeS002G001082P06AtanDown ^ 2) 2 4 = q11EdgeS002G001082P06AtanH2 := by
  have hBridge1 : q11EdgeS002G001082P06AtanDown = N3.frac (14052186039) (137438953472) := rfl
  have hInt2 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (14052186039 : Int) * (14052186039 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (197463932474666509521 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge6 : (q11EdgeS002G001082P06AtanDown * q11EdgeS002G001082P06AtanDown) = N3.frac (197463932474666509521) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G001082P06AtanDown ^ 2) = (q11EdgeS002G001082P06AtanDown * q11EdgeS002G001082P06AtanDown) := pow_two q11EdgeS002G001082P06AtanDown
  have hBridge8 : (q11EdgeS002G001082P06AtanDown ^ 2) = N3.frac (197463932474666509521) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G001082P06AtanDown ^ 2)) = N3.frac (-197463932474666509521) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (197463932474666509521) (((1 * 2 ^ 74 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G001082P06AtanH2 = N3.frac (515135049621911880066486460953081381277710909245937283732110116218253) (((385 * 2 ^ 222 : Nat) : Int)) := root158SharedFracBridge_6a500c8a415b9a5d
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G001082P06AtanH3 = N3.frac (3893291977491726857077910362411898557161579111) (((77 * 2 ^ 148 : Nat) : Int)) := root158SharedFracBridge_75adb7b3d519df3b
  have hInt20 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((77 * 2 ^ 148 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 148 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt22 : (((77 * 2 ^ 222 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 222 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt23 : (-197463932474666509521 : Int) * (3893291977491726857077910362411898557161579111 : Int) * (((77 * 2 ^ 222 : Nat) : Int) : Int) = (-768784744147587196170715894409301837960824177593747305826876215831 : Int) * ((1 * 2 ^ 74 : Nat) : Int) * ((77 * 2 ^ 148 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS002G001082P06AtanDown ^ 2)) * q11EdgeS002G001082P06AtanH3) = N3.frac (-768784744147587196170715894409301837960824177593747305826876215831) (((77 * 2 ^ 222 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((77 * 2 ^ 222 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 222 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt27 : (((385 * 2 ^ 222 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 222 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt28 : ((1 : Int) * ((77 * 2 ^ 222 : Nat) : Int) + (-768784744147587196170715894409301837960824177593747305826876215831 : Int) * 5) * (((385 * 2 ^ 222 : Nat) : Int) : Int) = (515135049621911880066486460953081381277710909245937283732110116218253 : Int) * 5 * ((77 * 2 ^ 222 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS002G001082P06AtanDown ^ 2)) * q11EdgeS002G001082P06AtanH3)) = N3.frac (515135049621911880066486460953081381277710909245937283732110116218253) (((385 * 2 ^ 222 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((385 * 2 ^ 222 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 222 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt31 : (((385 * 2 ^ 222 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 222 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt32 : (515135049621911880066486460953081381277710909245937283732110116218253 : Int) * ((385 * 2 ^ 222 : Nat) : Int) = (515135049621911880066486460953081381277710909245937283732110116218253 : Int) * ((385 * 2 ^ 222 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS002G001082P06AtanDown ^ 2)) * q11EdgeS002G001082P06AtanH3)) = q11EdgeS002G001082P06AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G001082P06AtanDown ^ 2) 2 3 q11EdgeS002G001082P06AtanH3 q11EdgeS002G001082P06AtanH2 q11EdgeS002G001082P06AtanH3_exact hBridge33
private theorem root158SharedFracBridge_abf76922c18109be : q11EdgeS002G001082P06AtanH1 = N3.frac (48711016402586945883440271734727576531618684087687964048372686498115910828222906080122538921) (((1155 * 2 ^ 296 : Nat) : Int)) := by simp only [q11EdgeS002G001082P06AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G001082P06AtanH1_exact : hsum (-q11EdgeS002G001082P06AtanDown ^ 2) 1 5 = q11EdgeS002G001082P06AtanH1 := by
  have hBridge1 : q11EdgeS002G001082P06AtanDown = N3.frac (14052186039) (137438953472) := rfl
  have hInt2 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (14052186039 : Int) * (14052186039 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (197463932474666509521 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge6 : (q11EdgeS002G001082P06AtanDown * q11EdgeS002G001082P06AtanDown) = N3.frac (197463932474666509521) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G001082P06AtanDown ^ 2) = (q11EdgeS002G001082P06AtanDown * q11EdgeS002G001082P06AtanDown) := pow_two q11EdgeS002G001082P06AtanDown
  have hBridge8 : (q11EdgeS002G001082P06AtanDown ^ 2) = N3.frac (197463932474666509521) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G001082P06AtanDown ^ 2)) = N3.frac (-197463932474666509521) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (197463932474666509521) (((1 * 2 ^ 74 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G001082P06AtanH1 = N3.frac (48711016402586945883440271734727576531618684087687964048372686498115910828222906080122538921) (((1155 * 2 ^ 296 : Nat) : Int)) := root158SharedFracBridge_abf76922c18109be
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G001082P06AtanH2 = N3.frac (515135049621911880066486460953081381277710909245937283732110116218253) (((385 * 2 ^ 222 : Nat) : Int)) := root158SharedFracBridge_6a500c8a415b9a5d
  have hInt20 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((385 * 2 ^ 222 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 222 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt22 : (((385 * 2 ^ 296 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 296 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt23 : (-197463932474666509521 : Int) * (515135049621911880066486460953081381277710909245937283732110116218253 : Int) * (((385 * 2 ^ 296 : Nat) : Int) : Int) = (-101720592653875189131400880874361822894091378299542327519814354824629732444127804138486813 : Int) * ((1 * 2 ^ 74 : Nat) : Int) * ((385 * 2 ^ 222 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS002G001082P06AtanDown ^ 2)) * q11EdgeS002G001082P06AtanH2) = N3.frac (-101720592653875189131400880874361822894091378299542327519814354824629732444127804138486813) (((385 * 2 ^ 296 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((385 * 2 ^ 296 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 296 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt27 : (((1155 * 2 ^ 296 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 296 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt28 : ((1 : Int) * ((385 * 2 ^ 296 : Nat) : Int) + (-101720592653875189131400880874361822894091378299542327519814354824629732444127804138486813 : Int) * 3) * (((1155 * 2 ^ 296 : Nat) : Int) : Int) = (48711016402586945883440271734727576531618684087687964048372686498115910828222906080122538921 : Int) * 3 * ((385 * 2 ^ 296 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS002G001082P06AtanDown ^ 2)) * q11EdgeS002G001082P06AtanH2)) = N3.frac (48711016402586945883440271734727576531618684087687964048372686498115910828222906080122538921) (((1155 * 2 ^ 296 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((1155 * 2 ^ 296 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 296 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt31 : (((1155 * 2 ^ 296 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 296 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt32 : (48711016402586945883440271734727576531618684087687964048372686498115910828222906080122538921 : Int) * ((1155 * 2 ^ 296 : Nat) : Int) = (48711016402586945883440271734727576531618684087687964048372686498115910828222906080122538921 : Int) * ((1155 * 2 ^ 296 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS002G001082P06AtanDown ^ 2)) * q11EdgeS002G001082P06AtanH2)) = q11EdgeS002G001082P06AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G001082P06AtanDown ^ 2) 1 4 q11EdgeS002G001082P06AtanH2 q11EdgeS002G001082P06AtanH1 q11EdgeS002G001082P06AtanH2_exact hBridge33
private theorem root158SharedFracBridge_b8a861495af59be0 : q11EdgeS002G001082P06AtanH0 = N3.frac (922683204881525077950798345991194869102465340722713514348270279595802993446477714170210706916026389722779531749293) (((385 * 2 ^ 370 : Nat) : Int)) := by simp only [q11EdgeS002G001082P06AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G001082P06AtanH0_exact : hsum (-q11EdgeS002G001082P06AtanDown ^ 2) 0 6 = q11EdgeS002G001082P06AtanH0 := by
  have hBridge1 : q11EdgeS002G001082P06AtanDown = N3.frac (14052186039) (137438953472) := rfl
  have hInt2 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (14052186039 : Int) * (14052186039 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (197463932474666509521 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge6 : (q11EdgeS002G001082P06AtanDown * q11EdgeS002G001082P06AtanDown) = N3.frac (197463932474666509521) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G001082P06AtanDown ^ 2) = (q11EdgeS002G001082P06AtanDown * q11EdgeS002G001082P06AtanDown) := pow_two q11EdgeS002G001082P06AtanDown
  have hBridge8 : (q11EdgeS002G001082P06AtanDown ^ 2) = N3.frac (197463932474666509521) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G001082P06AtanDown ^ 2)) = N3.frac (-197463932474666509521) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (197463932474666509521) (((1 * 2 ^ 74 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G001082P06AtanH0 = N3.frac (922683204881525077950798345991194869102465340722713514348270279595802993446477714170210706916026389722779531749293) (((385 * 2 ^ 370 : Nat) : Int)) := root158SharedFracBridge_b8a861495af59be0
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G001082P06AtanH1 = N3.frac (48711016402586945883440271734727576531618684087687964048372686498115910828222906080122538921) (((1155 * 2 ^ 296 : Nat) : Int)) := root158SharedFracBridge_abf76922c18109be
  have hInt20 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((1155 * 2 ^ 296 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 296 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt22 : (((385 * 2 ^ 370 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 370 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt23 : (-197463932474666509521 : Int) * (48711016402586945883440271734727576531618684087687964048372686498115910828222906080122538921 : Int) * (((385 * 2 ^ 370 : Nat) : Int) : Int) = (-3206222951230933812350484487033360570123747358902511479372113021055092614705518580917986207184823760530513188947 : Int) * ((1 * 2 ^ 74 : Nat) : Int) * ((1155 * 2 ^ 296 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS002G001082P06AtanDown ^ 2)) * q11EdgeS002G001082P06AtanH1) = N3.frac (-3206222951230933812350484487033360570123747358902511479372113021055092614705518580917986207184823760530513188947) (((385 * 2 ^ 370 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((385 * 2 ^ 370 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 370 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt27 : (((385 * 2 ^ 370 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 370 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt28 : ((1 : Int) * ((385 * 2 ^ 370 : Nat) : Int) + (-3206222951230933812350484487033360570123747358902511479372113021055092614705518580917986207184823760530513188947 : Int) * 1) * (((385 * 2 ^ 370 : Nat) : Int) : Int) = (922683204881525077950798345991194869102465340722713514348270279595802993446477714170210706916026389722779531749293 : Int) * 1 * ((385 * 2 ^ 370 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS002G001082P06AtanDown ^ 2)) * q11EdgeS002G001082P06AtanH1)) = N3.frac (922683204881525077950798345991194869102465340722713514348270279595802993446477714170210706916026389722779531749293) (((385 * 2 ^ 370 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((385 * 2 ^ 370 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 370 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt31 : (((385 * 2 ^ 370 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 370 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt32 : (922683204881525077950798345991194869102465340722713514348270279595802993446477714170210706916026389722779531749293 : Int) * ((385 * 2 ^ 370 : Nat) : Int) = (922683204881525077950798345991194869102465340722713514348270279595802993446477714170210706916026389722779531749293 : Int) * ((385 * 2 ^ 370 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS002G001082P06AtanDown ^ 2)) * q11EdgeS002G001082P06AtanH1)) = q11EdgeS002G001082P06AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G001082P06AtanDown ^ 2) 0 5 q11EdgeS002G001082P06AtanH1 q11EdgeS002G001082P06AtanH0 q11EdgeS002G001082P06AtanH1_exact hBridge33
theorem q11EdgeS002G001082P06AtanP0_exact : (q11EdgeS002G001082P06AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS002G001082P06AtanP0 := by
  have hBridge1 : q11EdgeS002G001082P06AtanP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS002G001082P06AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_212d3683d4d4b134 : q11EdgeS002G001082P06AtanP1 = N3.frac (197463932474666509521) (((1 * 2 ^ 74 : Nat) : Int)) := by simp only [q11EdgeS002G001082P06AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G001082P06AtanP1_exact : (q11EdgeS002G001082P06AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS002G001082P06AtanP1 := by
  have hBridge1 : q11EdgeS002G001082P06AtanP1 = N3.frac (197463932474666509521) (((1 * 2 ^ 74 : Nat) : Int)) := root158SharedFracBridge_212d3683d4d4b134
  have hBridge2 : q11EdgeS002G001082P06AtanP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS002G001082P06AtanDown = N3.frac (14052186039) (137438953472) := rfl
  have hInt4 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (14052186039 : Int) * (14052186039 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (197463932474666509521 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge8 : (q11EdgeS002G001082P06AtanDown * q11EdgeS002G001082P06AtanDown) = N3.frac (197463932474666509521) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G001082P06AtanDown ^ 2) = (q11EdgeS002G001082P06AtanDown * q11EdgeS002G001082P06AtanDown) := pow_two q11EdgeS002G001082P06AtanDown
  have hBridge10 : (q11EdgeS002G001082P06AtanDown ^ 2) = N3.frac (197463932474666509521) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (197463932474666509521 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (197463932474666509521 : Int) * 1 * ((1 * 2 ^ 74 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G001082P06AtanP0 * (q11EdgeS002G001082P06AtanDown ^ 2)) = N3.frac (197463932474666509521) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (197463932474666509521 : Int) * ((1 * 2 ^ 74 : Nat) : Int) = (197463932474666509521 : Int) * ((1 * 2 ^ 74 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G001082P06AtanP0 * (q11EdgeS002G001082P06AtanDown ^ 2)) = q11EdgeS002G001082P06AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G001082P06AtanDown ^ 2) 0 q11EdgeS002G001082P06AtanP0 q11EdgeS002G001082P06AtanP1 q11EdgeS002G001082P06AtanP0_exact hBridge19
private theorem root158SharedFracBridge_fd0ea9846aa7be80 : q11EdgeS002G001082P06AtanP2 = N3.frac (38992004628359654942772488404849583649441) (((1 * 2 ^ 148 : Nat) : Int)) := by simp only [q11EdgeS002G001082P06AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G001082P06AtanP2_exact : (q11EdgeS002G001082P06AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS002G001082P06AtanP2 := by
  have hBridge1 : q11EdgeS002G001082P06AtanP2 = N3.frac (38992004628359654942772488404849583649441) (((1 * 2 ^ 148 : Nat) : Int)) := root158SharedFracBridge_fd0ea9846aa7be80
  have hBridge2 : q11EdgeS002G001082P06AtanP1 = N3.frac (197463932474666509521) (((1 * 2 ^ 74 : Nat) : Int)) := root158SharedFracBridge_212d3683d4d4b134
  have hBridge3 : q11EdgeS002G001082P06AtanDown = N3.frac (14052186039) (137438953472) := rfl
  have hInt4 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (14052186039 : Int) * (14052186039 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (197463932474666509521 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge8 : (q11EdgeS002G001082P06AtanDown * q11EdgeS002G001082P06AtanDown) = N3.frac (197463932474666509521) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G001082P06AtanDown ^ 2) = (q11EdgeS002G001082P06AtanDown * q11EdgeS002G001082P06AtanDown) := pow_two q11EdgeS002G001082P06AtanDown
  have hBridge10 : (q11EdgeS002G001082P06AtanDown ^ 2) = N3.frac (197463932474666509521) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 148 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 148 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (197463932474666509521 : Int) * (197463932474666509521 : Int) * (((1 * 2 ^ 148 : Nat) : Int) : Int) = (38992004628359654942772488404849583649441 : Int) * ((1 * 2 ^ 74 : Nat) : Int) * ((1 * 2 ^ 74 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G001082P06AtanP1 * (q11EdgeS002G001082P06AtanDown ^ 2)) = N3.frac (38992004628359654942772488404849583649441) (((1 * 2 ^ 148 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 148 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 148 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 148 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 148 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (38992004628359654942772488404849583649441 : Int) * ((1 * 2 ^ 148 : Nat) : Int) = (38992004628359654942772488404849583649441 : Int) * ((1 * 2 ^ 148 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G001082P06AtanP1 * (q11EdgeS002G001082P06AtanDown ^ 2)) = q11EdgeS002G001082P06AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G001082P06AtanDown ^ 2) 1 q11EdgeS002G001082P06AtanP1 q11EdgeS002G001082P06AtanP2 q11EdgeS002G001082P06AtanP1_exact hBridge19
private theorem root158SharedFracBridge_f591eb2762fa3cb5 : q11EdgeS002G001082P06AtanP3 = N3.frac (7699514568986294911333244761351798733538926461922272352827761) (((1 * 2 ^ 222 : Nat) : Int)) := by simp only [q11EdgeS002G001082P06AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G001082P06AtanP3_exact : (q11EdgeS002G001082P06AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS002G001082P06AtanP3 := by
  have hBridge1 : q11EdgeS002G001082P06AtanP3 = N3.frac (7699514568986294911333244761351798733538926461922272352827761) (((1 * 2 ^ 222 : Nat) : Int)) := root158SharedFracBridge_f591eb2762fa3cb5
  have hBridge2 : q11EdgeS002G001082P06AtanP2 = N3.frac (38992004628359654942772488404849583649441) (((1 * 2 ^ 148 : Nat) : Int)) := root158SharedFracBridge_fd0ea9846aa7be80
  have hBridge3 : q11EdgeS002G001082P06AtanDown = N3.frac (14052186039) (137438953472) := rfl
  have hInt4 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (14052186039 : Int) * (14052186039 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (197463932474666509521 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge8 : (q11EdgeS002G001082P06AtanDown * q11EdgeS002G001082P06AtanDown) = N3.frac (197463932474666509521) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G001082P06AtanDown ^ 2) = (q11EdgeS002G001082P06AtanDown * q11EdgeS002G001082P06AtanDown) := pow_two q11EdgeS002G001082P06AtanDown
  have hBridge10 : (q11EdgeS002G001082P06AtanDown ^ 2) = N3.frac (197463932474666509521) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 148 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 148 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 222 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 222 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (38992004628359654942772488404849583649441 : Int) * (197463932474666509521 : Int) * (((1 * 2 ^ 222 : Nat) : Int) : Int) = (7699514568986294911333244761351798733538926461922272352827761 : Int) * ((1 * 2 ^ 148 : Nat) : Int) * ((1 * 2 ^ 74 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G001082P06AtanP2 * (q11EdgeS002G001082P06AtanDown ^ 2)) = N3.frac (7699514568986294911333244761351798733538926461922272352827761) (((1 * 2 ^ 222 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 222 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 222 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 222 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 222 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (7699514568986294911333244761351798733538926461922272352827761 : Int) * ((1 * 2 ^ 222 : Nat) : Int) = (7699514568986294911333244761351798733538926461922272352827761 : Int) * ((1 * 2 ^ 222 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G001082P06AtanP2 * (q11EdgeS002G001082P06AtanDown ^ 2)) = q11EdgeS002G001082P06AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G001082P06AtanDown ^ 2) 2 q11EdgeS002G001082P06AtanP2 q11EdgeS002G001082P06AtanP3 q11EdgeS002G001082P06AtanP2_exact hBridge19
private theorem root158SharedFracBridge_d9fc4474c65ba6eb : q11EdgeS002G001082P06AtanP4 = N3.frac (1520376424938020752770265237743803288515233640613850756626408139541725487979612481) (((1 * 2 ^ 296 : Nat) : Int)) := by simp only [q11EdgeS002G001082P06AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G001082P06AtanP4_exact : (q11EdgeS002G001082P06AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS002G001082P06AtanP4 := by
  have hBridge1 : q11EdgeS002G001082P06AtanP4 = N3.frac (1520376424938020752770265237743803288515233640613850756626408139541725487979612481) (((1 * 2 ^ 296 : Nat) : Int)) := root158SharedFracBridge_d9fc4474c65ba6eb
  have hBridge2 : q11EdgeS002G001082P06AtanP3 = N3.frac (7699514568986294911333244761351798733538926461922272352827761) (((1 * 2 ^ 222 : Nat) : Int)) := root158SharedFracBridge_f591eb2762fa3cb5
  have hBridge3 : q11EdgeS002G001082P06AtanDown = N3.frac (14052186039) (137438953472) := rfl
  have hInt4 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (14052186039 : Int) * (14052186039 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (197463932474666509521 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge8 : (q11EdgeS002G001082P06AtanDown * q11EdgeS002G001082P06AtanDown) = N3.frac (197463932474666509521) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G001082P06AtanDown ^ 2) = (q11EdgeS002G001082P06AtanDown * q11EdgeS002G001082P06AtanDown) := pow_two q11EdgeS002G001082P06AtanDown
  have hBridge10 : (q11EdgeS002G001082P06AtanDown ^ 2) = N3.frac (197463932474666509521) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 222 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 222 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 296 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 296 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (7699514568986294911333244761351798733538926461922272352827761 : Int) * (197463932474666509521 : Int) * (((1 * 2 ^ 296 : Nat) : Int) : Int) = (1520376424938020752770265237743803288515233640613850756626408139541725487979612481 : Int) * ((1 * 2 ^ 222 : Nat) : Int) * ((1 * 2 ^ 74 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G001082P06AtanP3 * (q11EdgeS002G001082P06AtanDown ^ 2)) = N3.frac (1520376424938020752770265237743803288515233640613850756626408139541725487979612481) (((1 * 2 ^ 296 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 296 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 296 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 296 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 296 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (1520376424938020752770265237743803288515233640613850756626408139541725487979612481 : Int) * ((1 * 2 ^ 296 : Nat) : Int) = (1520376424938020752770265237743803288515233640613850756626408139541725487979612481 : Int) * ((1 * 2 ^ 296 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G001082P06AtanP3 * (q11EdgeS002G001082P06AtanDown ^ 2)) = q11EdgeS002G001082P06AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G001082P06AtanDown ^ 2) 3 q11EdgeS002G001082P06AtanP3 q11EdgeS002G001082P06AtanP4 q11EdgeS002G001082P06AtanP3_exact hBridge19
private theorem root158SharedFracBridge_14584d1b13945a7e : q11EdgeS002G001082P06AtanP5 = N3.frac (300219507710036204922963436007528897581962808781053122890599488725395805928887354251378390766476931601) (((1 * 2 ^ 370 : Nat) : Int)) := by simp only [q11EdgeS002G001082P06AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G001082P06AtanP5_exact : (q11EdgeS002G001082P06AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS002G001082P06AtanP5 := by
  have hBridge1 : q11EdgeS002G001082P06AtanP5 = N3.frac (300219507710036204922963436007528897581962808781053122890599488725395805928887354251378390766476931601) (((1 * 2 ^ 370 : Nat) : Int)) := root158SharedFracBridge_14584d1b13945a7e
  have hBridge2 : q11EdgeS002G001082P06AtanP4 = N3.frac (1520376424938020752770265237743803288515233640613850756626408139541725487979612481) (((1 * 2 ^ 296 : Nat) : Int)) := root158SharedFracBridge_d9fc4474c65ba6eb
  have hBridge3 : q11EdgeS002G001082P06AtanDown = N3.frac (14052186039) (137438953472) := rfl
  have hInt4 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (14052186039 : Int) * (14052186039 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (197463932474666509521 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge8 : (q11EdgeS002G001082P06AtanDown * q11EdgeS002G001082P06AtanDown) = N3.frac (197463932474666509521) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G001082P06AtanDown ^ 2) = (q11EdgeS002G001082P06AtanDown * q11EdgeS002G001082P06AtanDown) := pow_two q11EdgeS002G001082P06AtanDown
  have hBridge10 : (q11EdgeS002G001082P06AtanDown ^ 2) = N3.frac (197463932474666509521) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 296 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 296 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 370 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 370 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1520376424938020752770265237743803288515233640613850756626408139541725487979612481 : Int) * (197463932474666509521 : Int) * (((1 * 2 ^ 370 : Nat) : Int) : Int) = (300219507710036204922963436007528897581962808781053122890599488725395805928887354251378390766476931601 : Int) * ((1 * 2 ^ 296 : Nat) : Int) * ((1 * 2 ^ 74 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G001082P06AtanP4 * (q11EdgeS002G001082P06AtanDown ^ 2)) = N3.frac (300219507710036204922963436007528897581962808781053122890599488725395805928887354251378390766476931601) (((1 * 2 ^ 370 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 370 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 370 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 370 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 370 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (300219507710036204922963436007528897581962808781053122890599488725395805928887354251378390766476931601 : Int) * ((1 * 2 ^ 370 : Nat) : Int) = (300219507710036204922963436007528897581962808781053122890599488725395805928887354251378390766476931601 : Int) * ((1 * 2 ^ 370 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G001082P06AtanP4 * (q11EdgeS002G001082P06AtanDown ^ 2)) = q11EdgeS002G001082P06AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G001082P06AtanDown ^ 2) 4 q11EdgeS002G001082P06AtanP4 q11EdgeS002G001082P06AtanP5 q11EdgeS002G001082P06AtanP4_exact hBridge19
private theorem root158SharedFracBridge_8e9da048da4baf8d : q11EdgeS002G001082P06AtanP6 = N3.frac (59282524598032210701281950337597568589362258191442260198996635441863849351497829824991771046279429449358096073412932273121) (((1 * 2 ^ 444 : Nat) : Int)) := by simp only [q11EdgeS002G001082P06AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G001082P06AtanP6_exact : (q11EdgeS002G001082P06AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS002G001082P06AtanP6 := by
  have hBridge1 : q11EdgeS002G001082P06AtanP6 = N3.frac (59282524598032210701281950337597568589362258191442260198996635441863849351497829824991771046279429449358096073412932273121) (((1 * 2 ^ 444 : Nat) : Int)) := root158SharedFracBridge_8e9da048da4baf8d
  have hBridge2 : q11EdgeS002G001082P06AtanP5 = N3.frac (300219507710036204922963436007528897581962808781053122890599488725395805928887354251378390766476931601) (((1 * 2 ^ 370 : Nat) : Int)) := root158SharedFracBridge_14584d1b13945a7e
  have hBridge3 : q11EdgeS002G001082P06AtanDown = N3.frac (14052186039) (137438953472) := rfl
  have hInt4 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (14052186039 : Int) * (14052186039 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (197463932474666509521 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge8 : (q11EdgeS002G001082P06AtanDown * q11EdgeS002G001082P06AtanDown) = N3.frac (197463932474666509521) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G001082P06AtanDown ^ 2) = (q11EdgeS002G001082P06AtanDown * q11EdgeS002G001082P06AtanDown) := pow_two q11EdgeS002G001082P06AtanDown
  have hBridge10 : (q11EdgeS002G001082P06AtanDown ^ 2) = N3.frac (197463932474666509521) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 370 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 370 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 444 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 444 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (300219507710036204922963436007528897581962808781053122890599488725395805928887354251378390766476931601 : Int) * (197463932474666509521 : Int) * (((1 * 2 ^ 444 : Nat) : Int) : Int) = (59282524598032210701281950337597568589362258191442260198996635441863849351497829824991771046279429449358096073412932273121 : Int) * ((1 * 2 ^ 370 : Nat) : Int) * ((1 * 2 ^ 74 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G001082P06AtanP5 * (q11EdgeS002G001082P06AtanDown ^ 2)) = N3.frac (59282524598032210701281950337597568589362258191442260198996635441863849351497829824991771046279429449358096073412932273121) (((1 * 2 ^ 444 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 444 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 444 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 444 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 444 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (59282524598032210701281950337597568589362258191442260198996635441863849351497829824991771046279429449358096073412932273121 : Int) * ((1 * 2 ^ 444 : Nat) : Int) = (59282524598032210701281950337597568589362258191442260198996635441863849351497829824991771046279429449358096073412932273121 : Int) * ((1 * 2 ^ 444 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G001082P06AtanP5 * (q11EdgeS002G001082P06AtanDown ^ 2)) = q11EdgeS002G001082P06AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G001082P06AtanDown ^ 2) 5 q11EdgeS002G001082P06AtanP5 q11EdgeS002G001082P06AtanP6 q11EdgeS002G001082P06AtanP5_exact hBridge19
def q11EdgeS002G001082P06AtanSeries : QI := ⟨((3183900870861517364277109615477860886963328638555868189779560986133753799897274254796324360275203232324678515436677918690584924701708588868071424169 : Rat) / (5005 * 2 ^ 481)), ((3183900870890579341862249676369034353849090684371581966108384095930122324843093852181042752357676770908460948516153811554098856172810023596956745559 : Rat) / (5005 * 2 ^ 481))⟩
def q11EdgeS002G001082P06AtanShifted : QI := ⟨((3183900870861517364277109615477860886963328638555868189779560986133753799897274254796324360275203232324678515436677918690584924701708588868071424169 : Rat) / (5005 * 2 ^ 481)), ((3183900870890579341862249676369034353849090684371581966108384095930122324843093852181042752357676770908460948516153811554098856172810023596956745559 : Rat) / (5005 * 2 ^ 481))⟩
def q11EdgeS002G001082P06AtanPositive : QI := ⟨((875500621811029400777758928006678494742408736091395718323047957361846637491790787235753703676754144564750667777834863138938145310430219005690767904506746116202821 : Rat) / (95462799072265625 * 2 ^ 481)), ((875500621811583714012877480707379042496055796240910140738429206729307848334806847172543564356579027222198554312293093463112325710777505920607807634058984173903547 : Rat) / (95462799072265625 * 2 ^ 481))⟩
def q11EdgeS002G001082P06AtanValue : QI := ⟨((50471269487 : Rat) / 34359738368), ((807540311793 : Rat) / 549755813888)⟩
private theorem root158SharedFracBridge_3711f25cf23d74e7 : q11EdgeS002G001082P06AtanSeries.lo = N3.frac (3183900870861517364277109615477860886963328638555868189779560986133753799897274254796324360275203232324678515436677918690584924701708588868071424169) (((5005 * 2 ^ 481 : Nat) : Int)) := by simp only [q11EdgeS002G001082P06AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_35f79bcd16744a70 : q11EdgeS002G001082P06AtanSeries.hi = N3.frac (3183900870890579341862249676369034353849090684371581966108384095930122324843093852181042752357676770908460948516153811554098856172810023596956745559) (((5005 * 2 ^ 481 : Nat) : Int)) := by simp only [q11EdgeS002G001082P06AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G001082P06AtanSeries_exact : atser q11EdgeS002G001082P06AtanRatio = q11EdgeS002G001082P06AtanSeries := by
  refine q11Atser082_exact q11EdgeS002G001082P06AtanRatio q11EdgeS002G001082P06AtanDown q11EdgeS002G001082P06AtanUp q11EdgeS002G001082P06AtanH0 q11EdgeS002G001082P06AtanP6 q11EdgeS002G001082P06AtanSeries
    q11EdgeS002G001082P06AtanDown_exact q11EdgeS002G001082P06AtanUp_exact q11EdgeS002G001082P06AtanH0_exact q11EdgeS002G001082P06AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G001082P06AtanDown = N3.frac (14052186039) (137438953472) := rfl
  have hBridge5 : q11EdgeS002G001082P06AtanUp = N3.frac (112417488313) (1099511627776) := rfl
  have hBridge6 : q11EdgeS002G001082P06AtanH0 = N3.frac (922683204881525077950798345991194869102465340722713514348270279595802993446477714170210706916026389722779531749293) (((385 * 2 ^ 370 : Nat) : Int)) := root158SharedFracBridge_b8a861495af59be0
  have hBridge7 : q11EdgeS002G001082P06AtanP6 = N3.frac (59282524598032210701281950337597568589362258191442260198996635441863849351497829824991771046279429449358096073412932273121) (((1 * 2 ^ 444 : Nat) : Int)) := root158SharedFracBridge_8e9da048da4baf8d
  have hInt8 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt9 : 0 < (137438953472 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 137438953471 rfl
  have hInt10 : (0 : Int) * 137438953472 ≤ (14052186039 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 14052186039 rfl
  have hBridge11 : (0 : Rat) ≤ q11EdgeS002G001082P06AtanDown := by simpa only [hBridge1, hBridge4] using N3.le hInt8 hInt9 hInt10
  have hInt12 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((385 * 2 ^ 370 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 370 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt14 : (((385 * 2 ^ 407 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 407 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt15 : (14052186039 : Int) * (922683204881525077950798345991194869102465340722713514348270279595802993446477714170210706916026389722779531749293 : Int) * (((385 * 2 ^ 407 : Nat) : Int) : Int) = (12965716050055943349408595246441760156530095921385093016521389806734769387503002628787267365413706779018015616322372342720427 : Int) * 137438953472 * ((385 * 2 ^ 370 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS002G001082P06AtanDown * q11EdgeS002G001082P06AtanH0) = N3.frac (12965716050055943349408595246441760156530095921385093016521389806734769387503002628787267365413706779018015616322372342720427) (((385 * 2 ^ 407 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hInt17 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (((1 * 2 ^ 444 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 444 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt19 : (((1 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (14052186039 : Int) * (59282524598032210701281950337597568589362258191442260198996635441863849351497829824991771046279429449358096073412932273121 : Int) * (((1 * 2 ^ 481 : Nat) : Int) : Int) = (833049064513142318088860621936679890131781248471298318042945882364131779995917008005547178386412221401155295154433925970403451157719 : Int) * 137438953472 * ((1 * 2 ^ 444 : Nat) : Int) := rfl
  have hBridge21 : (q11EdgeS002G001082P06AtanDown * q11EdgeS002G001082P06AtanP6) = N3.frac (833049064513142318088860621936679890131781248471298318042945882364131779995917008005547178386412221401155295154433925970403451157719) (((1 * 2 ^ 481 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt23 : (((1 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (((13 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt26 : (13 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (833049064513142318088860621936679890131781248471298318042945882364131779995917008005547178386412221401155295154433925970403451157719 : Int) * 1 * (((13 * 2 ^ 481 : Nat) : Int) : Int) = (833049064513142318088860621936679890131781248471298318042945882364131779995917008005547178386412221401155295154433925970403451157719 : Int) * ((1 * 2 ^ 481 : Nat) : Int) * (13 : Int) := rfl
  have hBridge28 : ((q11EdgeS002G001082P06AtanDown * q11EdgeS002G001082P06AtanP6) / (13 : Rat)) = N3.frac (833049064513142318088860621936679890131781248471298318042945882364131779995917008005547178386412221401155295154433925970403451157719) (((13 * 2 ^ 481 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge21 hBridge22).trans (N3.div hInt23 hInt26 hInt24 hInt25 hInt27)
  have hInt29 : (((385 * 2 ^ 407 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 407 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt30 : (((13 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt31 : (((5005 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt32 : ((12965716050055943349408595246441760156530095921385093016521389806734769387503002628787267365413706779018015616322372342720427 : Int) * ((13 * 2 ^ 481 : Nat) : Int) - (833049064513142318088860621936679890131781248471298318042945882364131779995917008005547178386412221401155295154433925970403451157719 : Int) * ((385 * 2 ^ 407 : Nat) : Int)) * (((5005 * 2 ^ 481 : Nat) : Int) : Int) = (3183900870861517364277109615477860886963328638555868189779560986133753799897274254796324360275203232324678515436677918690584924701708588868071424169 : Int) * ((385 * 2 ^ 407 : Nat) : Int) * ((13 * 2 ^ 481 : Nat) : Int) := rfl
  have hBridge33 : ((q11EdgeS002G001082P06AtanDown * q11EdgeS002G001082P06AtanH0) - ((q11EdgeS002G001082P06AtanDown * q11EdgeS002G001082P06AtanP6) / (13 : Rat))) = N3.frac (3183900870861517364277109615477860886963328638555868189779560986133753799897274254796324360275203232324678515436677918690584924701708588868071424169) (((5005 * 2 ^ 481 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge28).trans (N3.sub hInt29 hInt30 hInt31 hInt32)
  have hInt34 : (((385 * 2 ^ 407 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 407 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt35 : (((13 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt36 : (((5005 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt37 : ((12965716050055943349408595246441760156530095921385093016521389806734769387503002628787267365413706779018015616322372342720427 : Int) * ((13 * 2 ^ 481 : Nat) : Int) + (833049064513142318088860621936679890131781248471298318042945882364131779995917008005547178386412221401155295154433925970403451157719 : Int) * ((385 * 2 ^ 407 : Nat) : Int)) * (((5005 * 2 ^ 481 : Nat) : Int) : Int) = (3183900870862158812056784735062789309642219882071269661340883885838646868226694636266921216371367503652036052847156808267853838824705799525462867799 : Int) * ((385 * 2 ^ 407 : Nat) : Int) * ((13 * 2 ^ 481 : Nat) : Int) := rfl
  have hBridge38 : ((q11EdgeS002G001082P06AtanDown * q11EdgeS002G001082P06AtanH0) + ((q11EdgeS002G001082P06AtanDown * q11EdgeS002G001082P06AtanP6) / (13 : Rat))) = N3.frac (3183900870862158812056784735062789309642219882071269661340883885838646868226694636266921216371367503652036052847156808267853838824705799525462867799) (((5005 * 2 ^ 481 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge28).trans (N3.add hInt34 hInt35 hInt36 hInt37)
  have hInt39 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((112417488313 : Int) * 137438953472 - (14052186039 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 137438953472 := rfl
  have hBridge43 : (q11EdgeS002G001082P06AtanUp - q11EdgeS002G001082P06AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (((5005 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt45 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (((5005 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt47 : ((3183900870862158812056784735062789309642219882071269661340883885838646868226694636266921216371367503652036052847156808267853838824705799525462867799 : Int) * 1099511627776 + (1 : Int) * ((5005 * 2 ^ 481 : Nat) : Int)) * (((5005 * 2 ^ 481 : Nat) : Int) : Int) = (3183900870890579341862249676369034353849090684371581966108384095930122324843093852181042752357676770908460948516153811554098856172810023596956745559 : Int) * ((5005 * 2 ^ 481 : Nat) : Int) * 1099511627776 := rfl
  have hBridge48 : (((q11EdgeS002G001082P06AtanDown * q11EdgeS002G001082P06AtanH0) + ((q11EdgeS002G001082P06AtanDown * q11EdgeS002G001082P06AtanP6) / (13 : Rat))) + (q11EdgeS002G001082P06AtanUp - q11EdgeS002G001082P06AtanDown)) = N3.frac (3183900870890579341862249676369034353849090684371581966108384095930122324843093852181042752357676770908460948516153811554098856172810023596956745559) (((5005 * 2 ^ 481 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge38 hBridge43).trans (N3.add hInt44 hInt45 hInt46 hInt47)
  have hInt49 : (2 : Nat) * 6 + 1 = 13 := rfl
  have hBridge50 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt49
  have hBridge51 : q11EdgeS002G001082P06AtanSeries.lo = N3.frac (3183900870861517364277109615477860886963328638555868189779560986133753799897274254796324360275203232324678515436677918690584924701708588868071424169) (((5005 * 2 ^ 481 : Nat) : Int)) := root158SharedFracBridge_3711f25cf23d74e7
  have hBridge52 : q11EdgeS002G001082P06AtanSeries.hi = N3.frac (3183900870890579341862249676369034353849090684371581966108384095930122324843093852181042752357676770908460948516153811554098856172810023596956745559) (((5005 * 2 ^ 481 : Nat) : Int)) := root158SharedFracBridge_35f79bcd16744a70
  have hInt53 : (((5005 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt54 : (((5005 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt55 : (3183900870861517364277109615477860886963328638555868189779560986133753799897274254796324360275203232324678515436677918690584924701708588868071424169 : Int) * ((5005 * 2 ^ 481 : Nat) : Int) = (3183900870861517364277109615477860886963328638555868189779560986133753799897274254796324360275203232324678515436677918690584924701708588868071424169 : Int) * ((5005 * 2 ^ 481 : Nat) : Int) := rfl
  have hBridge56 : ((q11EdgeS002G001082P06AtanDown * q11EdgeS002G001082P06AtanH0) - ((q11EdgeS002G001082P06AtanDown * q11EdgeS002G001082P06AtanP6) / (13 : Rat))) = q11EdgeS002G001082P06AtanSeries.lo := by simpa only [hBridge33, hBridge51] using N3.eq hInt53 hInt54 hInt55
  have hInt57 : (((5005 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt58 : (((5005 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt59 : (3183900870890579341862249676369034353849090684371581966108384095930122324843093852181042752357676770908460948516153811554098856172810023596956745559 : Int) * ((5005 * 2 ^ 481 : Nat) : Int) = (3183900870890579341862249676369034353849090684371581966108384095930122324843093852181042752357676770908460948516153811554098856172810023596956745559 : Int) * ((5005 * 2 ^ 481 : Nat) : Int) := rfl
  have hBridge60 : (((q11EdgeS002G001082P06AtanDown * q11EdgeS002G001082P06AtanH0) + ((q11EdgeS002G001082P06AtanDown * q11EdgeS002G001082P06AtanP6) / (13 : Rat))) + (q11EdgeS002G001082P06AtanUp - q11EdgeS002G001082P06AtanDown)) = q11EdgeS002G001082P06AtanSeries.hi := by simpa only [hBridge48, hBridge52] using N3.eq hInt57 hInt58 hInt59
  simp only [q11QIFields082, q11AtserFinish082, abs_of_nonneg hBridge11, nAtan, hBridge50]
  exact ⟨hBridge56, hBridge60⟩
private theorem root158SharedFracBridge_f9cd7df3c4ff8042 : q11EdgeS002G001082P06AtanShifted.lo = N3.frac (3183900870861517364277109615477860886963328638555868189779560986133753799897274254796324360275203232324678515436677918690584924701708588868071424169) (((5005 * 2 ^ 481 : Nat) : Int)) := by simp only [q11EdgeS002G001082P06AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_703fe98c05f00f18 : q11EdgeS002G001082P06AtanShifted.hi = N3.frac (3183900870890579341862249676369034353849090684371581966108384095930122324843093852181042752357676770908460948516153811554098856172810023596956745559) (((5005 * 2 ^ 481 : Nat) : Int)) := by simp only [q11EdgeS002G001082P06AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G001082P06AtanShifted_exact : atanS q11EdgeS002G001082P06AtanReduced = q11EdgeS002G001082P06AtanShifted := by
  refine q11AtanS082_exact q11EdgeS002G001082P06AtanReduced q11EdgeS002G001082P06AtanRatio q11EdgeS002G001082P06AtanIndex q11EdgeS002G001082P06AtanSeries q11EdgeS002G001082P06AtanShifted
    q11EdgeS002G001082P06AtanIndex_exact q11EdgeS002G001082P06AtanRatio_exact q11EdgeS002G001082P06AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G001082P06AtanSeries.lo = N3.frac (3183900870861517364277109615477860886963328638555868189779560986133753799897274254796324360275203232324678515436677918690584924701708588868071424169) (((5005 * 2 ^ 481 : Nat) : Int)) := root158SharedFracBridge_3711f25cf23d74e7
  have hBridge5 : q11EdgeS002G001082P06AtanSeries.hi = N3.frac (3183900870890579341862249676369034353849090684371581966108384095930122324843093852181042752357676770908460948516153811554098856172810023596956745559) (((5005 * 2 ^ 481 : Nat) : Int)) := root158SharedFracBridge_35f79bcd16744a70
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (((5005 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt8 : (((5005 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt9 : ((0 : Int) * ((5005 * 2 ^ 481 : Nat) : Int) + (3183900870861517364277109615477860886963328638555868189779560986133753799897274254796324360275203232324678515436677918690584924701708588868071424169 : Int) * 1) * (((5005 * 2 ^ 481 : Nat) : Int) : Int) = (3183900870861517364277109615477860886963328638555868189779560986133753799897274254796324360275203232324678515436677918690584924701708588868071424169 : Int) * 1 * ((5005 * 2 ^ 481 : Nat) : Int) := rfl
  have hBridge10 : ((0 : Rat) + q11EdgeS002G001082P06AtanSeries.lo) = N3.frac (3183900870861517364277109615477860886963328638555868189779560986133753799897274254796324360275203232324678515436677918690584924701708588868071424169) (((5005 * 2 ^ 481 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge4).trans (N3.add hInt6 hInt7 hInt8 hInt9)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((5005 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt13 : (((5005 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt14 : ((0 : Int) * ((5005 * 2 ^ 481 : Nat) : Int) + (3183900870890579341862249676369034353849090684371581966108384095930122324843093852181042752357676770908460948516153811554098856172810023596956745559 : Int) * 1) * (((5005 * 2 ^ 481 : Nat) : Int) : Int) = (3183900870890579341862249676369034353849090684371581966108384095930122324843093852181042752357676770908460948516153811554098856172810023596956745559 : Int) * 1 * ((5005 * 2 ^ 481 : Nat) : Int) := rfl
  have hBridge15 : ((0 : Rat) + q11EdgeS002G001082P06AtanSeries.hi) = N3.frac (3183900870890579341862249676369034353849090684371581966108384095930122324843093852181042752357676770908460948516153811554098856172810023596956745559) (((5005 * 2 ^ 481 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge5).trans (N3.add hInt11 hInt12 hInt13 hInt14)
  have hBridge16 : q11EdgeS002G001082P06AtanShifted.lo = N3.frac (3183900870861517364277109615477860886963328638555868189779560986133753799897274254796324360275203232324678515436677918690584924701708588868071424169) (((5005 * 2 ^ 481 : Nat) : Int)) := root158SharedFracBridge_f9cd7df3c4ff8042
  have hBridge17 : q11EdgeS002G001082P06AtanShifted.hi = N3.frac (3183900870890579341862249676369034353849090684371581966108384095930122324843093852181042752357676770908460948516153811554098856172810023596956745559) (((5005 * 2 ^ 481 : Nat) : Int)) := root158SharedFracBridge_703fe98c05f00f18
  have hInt18 : (((5005 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt19 : (((5005 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt20 : (3183900870861517364277109615477860886963328638555868189779560986133753799897274254796324360275203232324678515436677918690584924701708588868071424169 : Int) * ((5005 * 2 ^ 481 : Nat) : Int) = (3183900870861517364277109615477860886963328638555868189779560986133753799897274254796324360275203232324678515436677918690584924701708588868071424169 : Int) * ((5005 * 2 ^ 481 : Nat) : Int) := rfl
  have hBridge21 : ((0 : Rat) + q11EdgeS002G001082P06AtanSeries.lo) = q11EdgeS002G001082P06AtanShifted.lo := by simpa only [hBridge10, hBridge16] using N3.eq hInt18 hInt19 hInt20
  have hInt22 : (((5005 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt23 : (((5005 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt24 : (3183900870890579341862249676369034353849090684371581966108384095930122324843093852181042752357676770908460948516153811554098856172810023596956745559 : Int) * ((5005 * 2 ^ 481 : Nat) : Int) = (3183900870890579341862249676369034353849090684371581966108384095930122324843093852181042752357676770908460948516153811554098856172810023596956745559 : Int) * ((5005 * 2 ^ 481 : Nat) : Int) := rfl
  have hBridge25 : ((0 : Rat) + q11EdgeS002G001082P06AtanSeries.hi) = q11EdgeS002G001082P06AtanShifted.hi := by simpa only [hBridge15, hBridge17] using N3.eq hInt22 hInt23 hInt24
  simp only [q11QIFields082, q11EdgeS002G001082P06AtanIndex, atTab, add, pt]
  exact ⟨hBridge21, hBridge25⟩
private theorem root158SharedFracBridge_35785881ea31ce97 : q11EdgeS002G001082P06AtanPositive.lo = N3.frac (875500621811029400777758928006678494742408736091395718323047957361846637491790787235753703676754144564750667777834863138938145310430219005690767904506746116202821) (((95462799072265625 * 2 ^ 481 : Nat) : Int)) := by simp only [q11EdgeS002G001082P06AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_e7177291f4d055cf : q11EdgeS002G001082P06AtanPositive.hi = N3.frac (875500621811583714012877480707379042496055796240910140738429206729307848334806847172543564356579027222198554312293093463112325710777505920607807634058984173903547) (((95462799072265625 * 2 ^ 481 : Nat) : Int)) := by simp only [q11EdgeS002G001082P06AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G001082P06AtanPositive_exact : atanP q11EdgeS002G001082P06AtanMagnitude = q11EdgeS002G001082P06AtanPositive := by
  refine q11AtanP082_exact q11EdgeS002G001082P06AtanMagnitude q11EdgeS002G001082P06AtanReduced q11EdgeS002G001082P06AtanShifted q11EdgeS002G001082P06AtanPositive
    q11EdgeS002G001082P06AtanReduced_exact q11EdgeS002G001082P06AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G001082P06AtanMagnitude = N3.frac (7009469501661168843081) (716669961350000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (716669961350000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 716669961349999999999 rfl
  have hInt7 : (1 : Int) * 716669961350000000000 < (7009469501661168843081 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 6292799540311168843080 rfl
  have hBridge8 : (1 : Rat) < q11EdgeS002G001082P06AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS002G001082P06AtanShifted.lo = N3.frac (3183900870861517364277109615477860886963328638555868189779560986133753799897274254796324360275203232324678515436677918690584924701708588868071424169) (((5005 * 2 ^ 481 : Nat) : Int)) := root158SharedFracBridge_f9cd7df3c4ff8042
  have hBridge24 : q11EdgeS002G001082P06AtanShifted.hi = N3.frac (3183900870890579341862249676369034353849090684371581966108384095930122324843093852181042752357676770908460948516153811554098856172810023596956745559) (((5005 * 2 ^ 481 : Nat) : Int)) := root158SharedFracBridge_703fe98c05f00f18
  have hInt25 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (((5005 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt32 : (((95462799072265625 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt33 : ((157079632679489661923 : Int) * ((5005 * 2 ^ 481 : Nat) : Int) - (3183900870890579341862249676369034353849090684371581966108384095930122324843093852181042752357676770908460948516153811554098856172810023596956745559 : Int) * 100000000000000000000) * (((95462799072265625 * 2 ^ 481 : Nat) : Int) : Int) = (875500621811029400777758928006678494742408736091395718323047957361846637491790787235753703676754144564750667777834863138938145310430219005690767904506746116202821 : Int) * 100000000000000000000 * ((5005 * 2 ^ 481 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS002G001082P06AtanShifted.hi) = N3.frac (875500621811029400777758928006678494742408736091395718323047957361846637491790787235753703676754144564750667777834863138938145310430219005690767904506746116202821) (((95462799072265625 * 2 ^ 481 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (((5005 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt42 : (((95462799072265625 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt43 : ((314159265358979323847 : Int) * ((5005 * 2 ^ 481 : Nat) : Int) - (3183900870861517364277109615477860886963328638555868189779560986133753799897274254796324360275203232324678515436677918690584924701708588868071424169 : Int) * 200000000000000000000) * (((95462799072265625 * 2 ^ 481 : Nat) : Int) : Int) = (875500621811583714012877480707379042496055796240910140738429206729307848334806847172543564356579027222198554312293093463112325710777505920607807634058984173903547 : Int) * 200000000000000000000 * ((5005 * 2 ^ 481 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS002G001082P06AtanShifted.lo) = N3.frac (875500621811583714012877480707379042496055796240910140738429206729307848334806847172543564356579027222198554312293093463112325710777505920607807634058984173903547) (((95462799072265625 * 2 ^ 481 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS002G001082P06AtanPositive.lo = N3.frac (875500621811029400777758928006678494742408736091395718323047957361846637491790787235753703676754144564750667777834863138938145310430219005690767904506746116202821) (((95462799072265625 * 2 ^ 481 : Nat) : Int)) := root158SharedFracBridge_35785881ea31ce97
  have hBridge46 : q11EdgeS002G001082P06AtanPositive.hi = N3.frac (875500621811583714012877480707379042496055796240910140738429206729307848334806847172543564356579027222198554312293093463112325710777505920607807634058984173903547) (((95462799072265625 * 2 ^ 481 : Nat) : Int)) := root158SharedFracBridge_e7177291f4d055cf
  have hInt47 : (((95462799072265625 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt48 : (((95462799072265625 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt49 : (875500621811029400777758928006678494742408736091395718323047957361846637491790787235753703676754144564750667777834863138938145310430219005690767904506746116202821 : Int) * ((95462799072265625 * 2 ^ 481 : Nat) : Int) = (875500621811029400777758928006678494742408736091395718323047957361846637491790787235753703676754144564750667777834863138938145310430219005690767904506746116202821 : Int) * ((95462799072265625 * 2 ^ 481 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS002G001082P06AtanShifted.hi) = q11EdgeS002G001082P06AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((95462799072265625 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt52 : (((95462799072265625 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt53 : (875500621811583714012877480707379042496055796240910140738429206729307848334806847172543564356579027222198554312293093463112325710777505920607807634058984173903547 : Int) * ((95462799072265625 * 2 ^ 481 : Nat) : Int) = (875500621811583714012877480707379042496055796240910140738429206729307848334806847172543564356579027222198554312293093463112325710777505920607807634058984173903547 : Int) * ((95462799072265625 * 2 ^ 481 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS002G001082P06AtanShifted.lo) = q11EdgeS002G001082P06AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS002G001082P06AtanValue_exact : atanI q11EdgeS002G001082P06AtanArgument = q11EdgeS002G001082P06AtanValue := by
  refine q11AtanI082_exact q11EdgeS002G001082P06AtanArgument q11EdgeS002G001082P06AtanMagnitude q11EdgeS002G001082P06AtanPositive q11EdgeS002G001082P06AtanValue
    q11EdgeS002G001082P06AtanMagnitude_exact q11EdgeS002G001082P06AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G001082P06AtanArgument = N3.frac (7009469501661168843081) (716669961350000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (716669961350000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 716669961349999999999 rfl
  have hInt7 : (0 : Int) * 716669961350000000000 ≤ (7009469501661168843081 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 7009469501661168843081 rfl
  have hBridge8 : (0 : Rat) ≤ q11EdgeS002G001082P06AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS002G001082P06AtanPositive.lo = N3.frac (875500621811029400777758928006678494742408736091395718323047957361846637491790787235753703676754144564750667777834863138938145310430219005690767904506746116202821) (((95462799072265625 * 2 ^ 481 : Nat) : Int)) := root158SharedFracBridge_35785881ea31ce97
  have hBridge10 : q11EdgeS002G001082P06AtanPositive.hi = N3.frac (875500621811583714012877480707379042496055796240910140738429206729307848334806847172543564356579027222198554312293093463112325710777505920607807634058984173903547) (((95462799072265625 * 2 ^ 481 : Nat) : Int)) := root158SharedFracBridge_e7177291f4d055cf
  have hInt11 : 0 < ((95462799072265625 * 2 ^ 481) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 95462799072265625 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt12 : (1615080623584 : Int) * ((95462799072265625 * 2 ^ 481 : Nat) : Int) ≤ (875500621811029400777758928006678494742408736091395718323047957361846637491790787235753703676754144564750667777834863138938145310430219005690767904506746116202821 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 170343930145260668903822744931958961126975952371876464691263170654427278079236393255029797249695348994051494897349175304538033152139785075232148599329765873156096 rfl
  have hInt13 : (875500621811029400777758928006678494742408736091395718323047957361846637491790787235753703676754144564750667777834863138938145310430219005690767904506746116202821 : Int) * 1099511627776 < ((1615080623584 : Int)+1) * ((95462799072265625 * 2 ^ 481 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 425677779080643456998921324553316206730069553305849541246316197285521206448081681112574727203764479026232539460203930911576664047675502246163051400670234126843903 rfl
  have hBridge14 : (rdn q11EdgeS002G001082P06AtanPositive.lo) = N3.frac (1615080623584) 1099511627776 := root129_rdn_cert (1615080623584 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((95462799072265625 * 2 ^ 481) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 95462799072265625 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt16 : ((1615080623586 : Int)-1) * ((95462799072265625 * 2 ^ 481 : Nat) : Int) < (875500621811583714012877480707379042496055796240910140738429206729307848334806847172543564356579027222198554312293093463112325710777505920607807634058984173903547 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 183796068362337031285578871593983138859514972618449570399530105259008055961717703013939966114953854366887798552873324024944127478064066793081027045711621990121471 rfl
  have hInt17 : (875500621811583714012877480707379042496055796240910140738429206729307848334806847172543564356579027222198554312293093463112325710777505920607807634058984173903547 : Int) * 1099511627776 ≤ (1615080623586 : Int) * ((95462799072265625 * 2 ^ 481 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 412225640863567094617165197891292028997530533059276435538049262680940428565600371353664558338505973653396235804679782191170569721751220528314172954288378009878528 rfl
  have hBridge18 : (rup q11EdgeS002G001082P06AtanPositive.hi) = N3.frac (1615080623586) 1099511627776 := root129_rup_cert (1615080623586 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS002G001082P06AtanValue.lo = N3.frac (50471269487) (34359738368) := rfl
  have hBridge20 : q11EdgeS002G001082P06AtanValue.hi = N3.frac (807540311793) (549755813888) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1615080623584 : Int) * 34359738368 = (50471269487 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn q11EdgeS002G001082P06AtanPositive.lo) = q11EdgeS002G001082P06AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1615080623586 : Int) * 549755813888 = (807540311793 : Int) * 1099511627776 := rfl
  have hBridge28 : (rup q11EdgeS002G001082P06AtanPositive.hi) = q11EdgeS002G001082P06AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS002G001082P06 : EV := ⟨⟨((-784121225889 : Rat) / 1099511627776), ((-784121225887 : Rat) / 1099511627776)⟩, ⟨((23303722355 : Rat) / 68719476736), ((372859557681 : Rat) / 1099511627776)⟩, ⟨((50471269487 : Rat) / 34359738368), ((807540311793 : Rat) / 549755813888)⟩⟩
theorem q11EdgeS002G001082P06AtU_exact : edge q11EdgeS002G001082P06U q11EdgeS002G001082Y = q11EdgeS002G001082P06 := by
  refine q11Edge082_exact q11EdgeS002G001082P06U q11EdgeS002G001082Y q11EdgeS002G001082P06LogArgument q11EdgeS002G001082P06AtanArgument q11EdgeS002G001082P06LogValue q11EdgeS002G001082P06AtanValue q11EdgeS002G001082P06
    q11EdgeS002G001082P06LogArgument_exact q11EdgeS002G001082P06AtanArgument_exact q11EdgeS002G001082P06LogValue_exact q11EdgeS002G001082P06AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G001082P06U = N3.frac (7009469501661168843081) (5019588331019675845000) := rfl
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
  have hInt18 : (0 : Int) * 5019588331019675845000 ≤ (7009469501661168843081 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 7009469501661168843081 rfl
  have hBridge19 : (0 : Rat) ≤ q11EdgeS002G001082P06U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt21 : 0 < (1003917666203935169 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1003917666203935168 rfl
  have hInt22 : (0 : Int) * 1003917666203935169 ≤ (143333992270000000 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 143333992270000000 rfl
  have hBridge23 : (0 : Rat) ≤ q11EdgeS002G001082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS002G001082P06LogValue.lo = N3.frac (23303722355) (34359738368) := rfl
  have hBridge25 : q11EdgeS002G001082P06LogValue.hi = N3.frac (372859557681) (549755813888) := rfl
  have hInt26 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) * (23303722355 : Int) * (68719476736 : Int) = (23303722355 : Int) * 2 * 34359738368 := rfl
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS002G001082P06LogValue.lo) = N3.frac (23303722355) (68719476736) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1 : Int) * (372859557681 : Int) * (1099511627776 : Int) = (372859557681 : Int) * 2 * 549755813888 := rfl
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS002G001082P06LogValue.hi) = N3.frac (372859557681) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS002G001082P06AtanValue.lo = N3.frac (50471269487) (34359738368) := rfl
  have hBridge37 : q11EdgeS002G001082P06AtanValue.hi = N3.frac (807540311793) (549755813888) := rfl
  have hInt38 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : ((23303722355 : Int) * 1 - (1 : Int) * 68719476736) * (68719476736 : Int) = (-45415754381 : Int) * 68719476736 * 1 := rfl
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G001082P06LogValue.lo) - (1 : Rat)) = N3.frac (-45415754381) (68719476736) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (5019588331019675845000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt44 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (344943483537803681388738641920000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (7009469501661168843081 : Int) * (-45415754381 : Int) * (344943483537803681388738641920000 : Int) = (-318340345228554115662736627287861 : Int) * 5019588331019675845000 * 68719476736 := rfl
  have hBridge47 : (q11EdgeS002G001082P06U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G001082P06LogValue.lo) - (1 : Rat))) = N3.frac (-318340345228554115662736627287861) (344943483537803681388738641920000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (1003917666203935169 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt50 : (269487096513909126084952064 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (143333992270000000 : Int) * (50471269487 : Int) * (269487096513909126084952064 : Int) = (56517566800833944261640625 : Int) * 1003917666203935169 * 34359738368 := rfl
  have hBridge52 : (q11EdgeS002G001082Y * q11EdgeS002G001082P06AtanValue.lo) = N3.frac (56517566800833944261640625) (269487096513909126084952064) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (344943483537803681388738641920000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (269487096513909126084952064 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt55 : (344943483537803681388738641920000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt56 : ((-318340345228554115662736627287861 : Int) * 269487096513909126084952064 + (56517566800833944261640625 : Int) * 344943483537803681388738641920000) * (344943483537803681388738641920000 : Int) = (-245997859723486667007836627287861 : Int) * 344943483537803681388738641920000 * 269487096513909126084952064 := rfl
  have hBridge57 : ((q11EdgeS002G001082P06U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G001082P06LogValue.lo) - (1 : Rat))) + (q11EdgeS002G001082Y * q11EdgeS002G001082P06AtanValue.lo)) = N3.frac (-245997859723486667007836627287861) (344943483537803681388738641920000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt59 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt60 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt61 : ((372859557681 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (-726652070095 : Int) * 1099511627776 * 1 := rfl
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G001082P06LogValue.hi) - (1 : Rat)) = N3.frac (-726652070095) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (5019588331019675845000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt64 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt65 : (1103819147320971780443963654144000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt66 : (7009469501661168843081 : Int) * (-726652070095 : Int) * (1103819147320971780443963654144000 : Int) = (-1018689104729971276220424973552539 : Int) * 5019588331019675845000 * 1099511627776 := rfl
  have hBridge67 : (q11EdgeS002G001082P06U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G001082P06LogValue.hi) - (1 : Rat))) = N3.frac (-1018689104729971276220424973552539) (1103819147320971780443963654144000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (1003917666203935169 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : (4311793544222546017359233024 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt71 : (143333992270000000 : Int) * (807540311793 : Int) * (4311793544222546017359233024 : Int) = (904281068814462905000859375 : Int) * 1003917666203935169 * 549755813888 := rfl
  have hBridge72 : (q11EdgeS002G001082Y * q11EdgeS002G001082P06AtanValue.hi) = N3.frac (904281068814462905000859375) (4311793544222546017359233024) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (1103819147320971780443963654144000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (4311793544222546017359233024 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (1103819147320971780443963654144000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : ((-1018689104729971276220424973552539 : Int) * 4311793544222546017359233024 + (904281068814462905000859375 : Int) * 1103819147320971780443963654144000) * (1103819147320971780443963654144000 : Int) = (-787193151113468772540204973552539 : Int) * 1103819147320971780443963654144000 * 4311793544222546017359233024 := rfl
  have hBridge77 : ((q11EdgeS002G001082P06U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G001082P06LogValue.hi) - (1 : Rat))) + (q11EdgeS002G001082Y * q11EdgeS002G001082P06AtanValue.hi)) = N3.frac (-787193151113468772540204973552539) (1103819147320971780443963654144000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (344943483537803681388738641920000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt79 : (-784121225889 : Int) * 344943483537803681388738641920000 ≤ (-245997859723486667007836627287861 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 101778825135592444185536431652864 rfl
  have hInt80 : (-245997859723486667007836627287861 : Int) * 1099511627776 < ((-784121225889 : Int)+1) * 344943483537803681388738641920000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 243164658402211237203202210267135 rfl
  have hBridge81 : (rdn ((q11EdgeS002G001082P06U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G001082P06LogValue.lo) - (1 : Rat))) + (q11EdgeS002G001082Y * q11EdgeS002G001082P06AtanValue.lo))) = N3.frac (-784121225889) 1099511627776 := root129_rdn_cert (-784121225889 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (1103819147320971780443963654144000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt83 : ((-784121225887 : Int)-1) * 1103819147320971780443963654144000 < (-787193151113468772540204973552539 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1078466519749304501666145932148735 rfl
  have hInt84 : (-787193151113468772540204973552539 : Int) * 1099511627776 ≤ (-784121225887 : Int) * 1103819147320971780443963654144000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 25352627571667278777817721995264 rfl
  have hBridge85 : (rup ((q11EdgeS002G001082P06U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G001082P06LogValue.hi) - (1 : Rat))) + (q11EdgeS002G001082Y * q11EdgeS002G001082P06AtanValue.hi))) = N3.frac (-784121225887) 1099511627776 := root129_rup_cert (-784121225887 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS002G001082P06.g.lo = N3.frac (-784121225889) (1099511627776) := rfl
  have hInt87 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (-784121225889 : Int) * 1099511627776 = (-784121225889 : Int) * 1099511627776 := rfl
  have hBridge90 : (rdn ((q11EdgeS002G001082P06U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G001082P06LogValue.lo) - (1 : Rat))) + (q11EdgeS002G001082Y * q11EdgeS002G001082P06AtanValue.lo))) = q11EdgeS002G001082P06.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS002G001082P06.g.hi = N3.frac (-784121225887) (1099511627776) := rfl
  have hInt92 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (-784121225887 : Int) * 1099511627776 = (-784121225887 : Int) * 1099511627776 := rfl
  have hBridge95 : (rup ((q11EdgeS002G001082P06U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G001082P06LogValue.hi) - (1 : Rat))) + (q11EdgeS002G001082Y * q11EdgeS002G001082P06AtanValue.hi))) = q11EdgeS002G001082P06.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS002G001082P06.l.lo = N3.frac (23303722355) (68719476736) := rfl
  have hInt97 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (23303722355 : Int) * 68719476736 = (23303722355 : Int) * 68719476736 := rfl
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS002G001082P06LogValue.lo) = q11EdgeS002G001082P06.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS002G001082P06.l.hi = N3.frac (372859557681) (1099511627776) := rfl
  have hInt102 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (372859557681 : Int) * 1099511627776 = (372859557681 : Int) * 1099511627776 := rfl
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS002G001082P06LogValue.hi) = q11EdgeS002G001082P06.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS002G001082P06.a.lo = N3.frac (50471269487) (34359738368) := rfl
  have hInt107 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (50471269487 : Int) * 34359738368 = (50471269487 : Int) * 34359738368 := rfl
  have hBridge110 : q11EdgeS002G001082P06AtanValue.lo = q11EdgeS002G001082P06.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS002G001082P06.a.hi = N3.frac (807540311793) (549755813888) := rfl
  have hInt112 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt113 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt114 : (807540311793 : Int) * 549755813888 = (807540311793 : Int) * 549755813888 := rfl
  have hBridge115 : q11EdgeS002G001082P06AtanValue.hi = q11EdgeS002G001082P06.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS002G001082P06_exact : edge (q11EdgeS002G001082X - pinnedEdge 6) q11EdgeS002G001082Y = q11EdgeS002G001082P06 := by
  rw [q11EdgeS002G001082P06U_exact]
  exact q11EdgeS002G001082P06AtU_exact

end Li2Lean.P0.Q11Data
end
