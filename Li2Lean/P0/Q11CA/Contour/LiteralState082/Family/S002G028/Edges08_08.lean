/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
import N3IntBridge
public import Li2Lean.P0.Q11CA.Contour.LiteralState082.S002G028.Coordinates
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
def q11EdgeS002G028082P08U : Rat := ((89582674469337743231 : Rat) / 78668547729368845000)
def q11EdgeS002G028082P08LogArgument : Rat := ((8247744521921770695833739109168086319361 : Rat) / 6188740401847984058415342056634025000000)
def q11EdgeS002G028082P08AtanArgument : Rat := ((89582674469337743231 : Rat) / 14922766393750000000)
theorem q11EdgeS002G028082P08U_exact : q11EdgeS002G028082X - pinnedEdge 8 = q11EdgeS002G028082P08U := by
  have hBridge1 : q11EdgeS002G028082X = N3.frac (187918359131048799481) (78668547729368845000) := rfl
  have hBridge2 : pinnedEdge 8 = N3.frac (40) (32) := by simp only [pinnedEdge, pinnedEdge32Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (78668547729368845000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (32 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (78668547729368845000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((187918359131048799481 : Int) * 32 - (40 : Int) * 78668547729368845000) * (78668547729368845000 : Int) = (89582674469337743231 : Int) * 78668547729368845000 * 32 := rfl
  have hBridge7 : (q11EdgeS002G028082X - pinnedEdge 8) = N3.frac (89582674469337743231) (78668547729368845000) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS002G028082P08U = N3.frac (89582674469337743231) (78668547729368845000) := rfl
  have hInt9 : (78668547729368845000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (78668547729368845000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (89582674469337743231 : Int) * 78668547729368845000 = (89582674469337743231 : Int) * 78668547729368845000 := rfl
  have hBridge12 : (q11EdgeS002G028082X - pinnedEdge 8) = q11EdgeS002G028082P08U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS002G028082P08LogArgument_exact : q11EdgeS002G028082P08U ^ 2 + q11EdgeS002G028082Y ^ 2 = q11EdgeS002G028082P08LogArgument := by
  have hBridge1 : q11EdgeS002G028082P08U = N3.frac (89582674469337743231) (78668547729368845000) := rfl
  have hInt2 : (78668547729368845000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (78668547729368845000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (6188740401847984058415342056634025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (89582674469337743231 : Int) * (89582674469337743231 : Int) * (6188740401847984058415342056634025000000 : Int) = (8025055565079336315794676609168086319361 : Int) * 78668547729368845000 * 78668547729368845000 := rfl
  have hBridge6 : (q11EdgeS002G028082P08U * q11EdgeS002G028082P08U) = N3.frac (8025055565079336315794676609168086319361) (6188740401847984058415342056634025000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G028082P08U ^ 2) = (q11EdgeS002G028082P08U * q11EdgeS002G028082P08U) := pow_two q11EdgeS002G028082P08U
  have hBridge8 : (q11EdgeS002G028082P08U ^ 2) = N3.frac (8025055565079336315794676609168086319361) (6188740401847984058415342056634025000000) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G028082Y = N3.frac (2984553278750000) (15733709545873769) := rfl
  have hInt10 : (15733709545873769 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (15733709545873769 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (247549616073919362336613682265361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2984553278750000 : Int) * (2984553278750000 : Int) * (247549616073919362336613682265361 : Int) = (8907558273697375201562500000000 : Int) * 15733709545873769 * 15733709545873769 := rfl
  have hBridge14 : (q11EdgeS002G028082Y * q11EdgeS002G028082Y) = N3.frac (8907558273697375201562500000000) (247549616073919362336613682265361) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge9).trans (N3.mul hInt10 hInt11 hInt12 hInt13)
  have hBridge15 : (q11EdgeS002G028082Y ^ 2) = (q11EdgeS002G028082Y * q11EdgeS002G028082Y) := pow_two q11EdgeS002G028082Y
  have hBridge16 : (q11EdgeS002G028082Y ^ 2) = N3.frac (8907558273697375201562500000000) (247549616073919362336613682265361) := hBridge15.trans hBridge14
  have hInt17 : (6188740401847984058415342056634025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (247549616073919362336613682265361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (6188740401847984058415342056634025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : ((8025055565079336315794676609168086319361 : Int) * 247549616073919362336613682265361 + (8907558273697375201562500000000 : Int) * 6188740401847984058415342056634025000000) * (6188740401847984058415342056634025000000 : Int) = (8247744521921770695833739109168086319361 : Int) * 6188740401847984058415342056634025000000 * 247549616073919362336613682265361 := rfl
  have hBridge21 : ((q11EdgeS002G028082P08U ^ 2) + (q11EdgeS002G028082Y ^ 2)) = N3.frac (8247744521921770695833739109168086319361) (6188740401847984058415342056634025000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS002G028082P08LogArgument = N3.frac (8247744521921770695833739109168086319361) (6188740401847984058415342056634025000000) := rfl
  have hInt23 : (6188740401847984058415342056634025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (6188740401847984058415342056634025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (8247744521921770695833739109168086319361 : Int) * 6188740401847984058415342056634025000000 = (8247744521921770695833739109168086319361 : Int) * 6188740401847984058415342056634025000000 := rfl
  have hBridge26 : ((q11EdgeS002G028082P08U ^ 2) + (q11EdgeS002G028082Y ^ 2)) = q11EdgeS002G028082P08LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS002G028082P08AtanArgument_exact : q11EdgeS002G028082P08U / q11EdgeS002G028082Y = q11EdgeS002G028082P08AtanArgument := by
  have hBridge1 : q11EdgeS002G028082P08U = N3.frac (89582674469337743231) (78668547729368845000) := rfl
  have hBridge2 : q11EdgeS002G028082Y = N3.frac (2984553278750000) (15733709545873769) := rfl
  have hInt3 : (78668547729368845000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (15733709545873769 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (14922766393750000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (2984553278750000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (89582674469337743231 : Int) * 15733709545873769 * (14922766393750000000 : Int) = (89582674469337743231 : Int) * 78668547729368845000 * (2984553278750000 : Int) := rfl
  have hBridge8 : (q11EdgeS002G028082P08U / q11EdgeS002G028082Y) = N3.frac (89582674469337743231) (14922766393750000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS002G028082P08AtanArgument = N3.frac (89582674469337743231) (14922766393750000000) := rfl
  have hInt10 : (14922766393750000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (14922766393750000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (89582674469337743231 : Int) * 14922766393750000000 = (89582674469337743231 : Int) * 14922766393750000000 := rfl
  have hBridge13 : (q11EdgeS002G028082P08U / q11EdgeS002G028082Y) = q11EdgeS002G028082P08AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS002G028082P08LogK : Int := 0
def q11EdgeS002G028082P08LogDown : Rat := ((1465320956437 : Rat) / 1099511627776)
def q11EdgeS002G028082P08LogUp : Rat := ((732660478219 : Rat) / 549755813888)
def q11EdgeS002G028082P08LogY : Rat := ((365809328661 : Rat) / 2564832584213)
theorem q11EdgeS002G028082P08LogK_exact : logRed q11EdgeS002G028082P08LogArgument = q11EdgeS002G028082P08LogK := by
  have hBridge1 : q11EdgeS002G028082P08LogArgument = N3.frac (8247744521921770695833739109168086319361) (6188740401847984058415342056634025000000) := rfl
  have hInt2 : (6188740401847984058415342056634025000000 : Nat) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.natNe0 _ rfl
  have hInt3 : (1141984734894500939369633724947131194241 : Int) * 8247744521921770695833739109168086319361 + (-1521924936216732031480453584180105491602 : Int) * 6188740401847984058415342056634025000000 = 1 := rfl
  have hBridge4 : q11EdgeS002G028082P08LogArgument.num = (8247744521921770695833739109168086319361 : Int) ∧ q11EdgeS002G028082P08LogArgument.den = (6188740401847984058415342056634025000000 : Nat) := N3.canonical hInt2 (1141984734894500939369633724947131194241) (-1521924936216732031480453584180105491602) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 132 ≤ 8247744521921770695833739109168086319361 := Nat.le_of_ble_eq_true rfl
  have hInt6 : (8247744521921770695833739109168086319361 : Nat) < 2 ^ (132 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge7 : Nat.log2 8247744521921770695833739109168086319361 = 132 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 132 ≤ 6188740401847984058415342056634025000000 := Nat.le_of_ble_eq_true rfl
  have hInt9 : (6188740401847984058415342056634025000000 : Nat) < 2 ^ (132 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge10 : Nat.log2 6188740401847984058415342056634025000000 = 132 := N3.log2 hInt8 hInt9
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : 0 ≤ (0 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 0 rfl
  have hInt13 : ((2 : Int) ^ 0) = 1 := rfl
  have hBridge14 : pow2z (0 : Int) = (1 : Rat) := by rw [root129_pow2z_nonneg _ hInt12]; exact_mod_cast hInt13
  have hBridge15 : pow2z (0 : Int) = (1 : Rat) := hBridge14
  have hBridge16 : pow2z (0 : Int) = N3.frac (1) (1) := hBridge15.trans hBridge11
  have hInt17 : (6188740401847984058415342056634025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (6188740401847984058415342056634025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (8247744521921770695833739109168086319361 : Int) * 1 * (6188740401847984058415342056634025000000 : Int) = (8247744521921770695833739109168086319361 : Int) * 6188740401847984058415342056634025000000 * (1 : Int) := rfl
  have hBridge22 : (q11EdgeS002G028082P08LogArgument / pow2z (0 : Int)) = N3.frac (8247744521921770695833739109168086319361) (6188740401847984058415342056634025000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt39 : 0 < (6188740401847984058415342056634025000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 6188740401847984058415342056634024999999 rfl
  have hInt40 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt41 : (8247744521921770695833739109168086319361 : Int) * 3 ≤ (4 : Int) * 6188740401847984058415342056634025000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 11728041626624146160150899031841041917 rfl
  have hBridge42 : (q11EdgeS002G028082P08LogArgument / pow2z (0 : Int)) ≤ ((4 : Rat) / (3 : Rat)) := by simpa only [hBridge22, hBridge30] using N3.le hInt39 hInt40 hInt41
  have hInt43 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt44 : 0 < (6188740401847984058415342056634025000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 6188740401847984058415342056634024999999 rfl
  have hInt45 : (2 : Int) * 6188740401847984058415342056634025000000 ≤ (8247744521921770695833739109168086319361 : Int) * 3 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 12365752762069343970670533214236208958083 rfl
  have hBridge46 : ((2 : Rat) / (3 : Rat)) ≤ (q11EdgeS002G028082P08LogArgument / pow2z (0 : Int)) := by simpa only [hBridge38, hBridge22] using N3.le hInt43 hInt44 hInt45
  have hInt47 : (132 : Int) - 132 = 0 := rfl
  have he : (Nat.log2 q11EdgeS002G028082P08LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS002G028082P08LogArgument.den : Int) = 0 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 8247744521921770695833739109168086319361 : Int) - (Nat.log2 6188740401847984058415342056634025000000 : Int)) = 0
    rw [hBridge7, hBridge10]
    exact hInt47
  exact root129_logRed_middle q11EdgeS002G028082P08LogArgument (0) he hBridge42 hBridge46
theorem q11EdgeS002G028082P08LogDown_exact : rdn (q11EdgeS002G028082P08LogArgument / pow2z q11EdgeS002G028082P08LogK) = q11EdgeS002G028082P08LogDown := by
  have hBridge1 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt2 : 0 ≤ (0 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 0 rfl
  have hInt3 : ((2 : Int) ^ 0) = 1 := rfl
  have hBridge4 : pow2z (0 : Int) = (1 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (0 : Int) = (1 : Rat) := hBridge4
  have hBridge6 : pow2z (0 : Int) = N3.frac (1) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS002G028082P08LogK = pow2z (0 : Int) := by simp only [q11EdgeS002G028082P08LogK]
  have hBridge8 : pow2z q11EdgeS002G028082P08LogK = N3.frac (1) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G028082P08LogArgument = N3.frac (8247744521921770695833739109168086319361) (6188740401847984058415342056634025000000) := rfl
  have hInt10 : (6188740401847984058415342056634025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (6188740401847984058415342056634025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (8247744521921770695833739109168086319361 : Int) * 1 * (6188740401847984058415342056634025000000 : Int) = (8247744521921770695833739109168086319361 : Int) * 6188740401847984058415342056634025000000 * (1 : Int) := rfl
  have hBridge15 : (q11EdgeS002G028082P08LogArgument / pow2z q11EdgeS002G028082P08LogK) = N3.frac (8247744521921770695833739109168086319361) (6188740401847984058415342056634025000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (6188740401847984058415342056634025000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : (1465320956437 : Int) * 6188740401847984058415342056634025000000 ≤ (8247744521921770695833739109168086319361 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2601290750872768360434620314520769171136 rfl
  have hInt18 : (8247744521921770695833739109168086319361 : Int) * 1099511627776 < ((1465320956437 : Int)+1) * 6188740401847984058415342056634025000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 3587449650975215697980721742113255828863 rfl
  have hBridge19 : (rdn (q11EdgeS002G028082P08LogArgument / pow2z q11EdgeS002G028082P08LogK)) = N3.frac (1465320956437) 1099511627776 := root129_rdn_cert (1465320956437 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS002G028082P08LogDown = N3.frac (1465320956437) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1465320956437 : Int) * 1099511627776 = (1465320956437 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn (q11EdgeS002G028082P08LogArgument / pow2z q11EdgeS002G028082P08LogK)) = q11EdgeS002G028082P08LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS002G028082P08LogUp_exact : rup (q11EdgeS002G028082P08LogArgument / pow2z q11EdgeS002G028082P08LogK) = q11EdgeS002G028082P08LogUp := by
  have hBridge1 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt2 : 0 ≤ (0 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 0 rfl
  have hInt3 : ((2 : Int) ^ 0) = 1 := rfl
  have hBridge4 : pow2z (0 : Int) = (1 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (0 : Int) = (1 : Rat) := hBridge4
  have hBridge6 : pow2z (0 : Int) = N3.frac (1) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS002G028082P08LogK = pow2z (0 : Int) := by simp only [q11EdgeS002G028082P08LogK]
  have hBridge8 : pow2z q11EdgeS002G028082P08LogK = N3.frac (1) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G028082P08LogArgument = N3.frac (8247744521921770695833739109168086319361) (6188740401847984058415342056634025000000) := rfl
  have hInt10 : (6188740401847984058415342056634025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (6188740401847984058415342056634025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (8247744521921770695833739109168086319361 : Int) * 1 * (6188740401847984058415342056634025000000 : Int) = (8247744521921770695833739109168086319361 : Int) * 6188740401847984058415342056634025000000 * (1 : Int) := rfl
  have hBridge15 : (q11EdgeS002G028082P08LogArgument / pow2z q11EdgeS002G028082P08LogK) = N3.frac (8247744521921770695833739109168086319361) (6188740401847984058415342056634025000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (6188740401847984058415342056634025000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : ((1465320956438 : Int)-1) * 6188740401847984058415342056634025000000 < (8247744521921770695833739109168086319361 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2601290750872768360434620314520769171135 rfl
  have hInt18 : (8247744521921770695833739109168086319361 : Int) * 1099511627776 ≤ (1465320956438 : Int) * 6188740401847984058415342056634025000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3587449650975215697980721742113255828864 rfl
  have hBridge19 : (rup (q11EdgeS002G028082P08LogArgument / pow2z q11EdgeS002G028082P08LogK)) = N3.frac (1465320956438) 1099511627776 := root129_rup_cert (1465320956438 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS002G028082P08LogUp = N3.frac (732660478219) (549755813888) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1465320956438 : Int) * 549755813888 = (732660478219 : Int) * 1099511627776 := rfl
  have hBridge24 : (rup (q11EdgeS002G028082P08LogArgument / pow2z q11EdgeS002G028082P08LogK)) = q11EdgeS002G028082P08LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS002G028082P08LogY_exact : logCoordinate q11EdgeS002G028082P08LogDown = q11EdgeS002G028082P08LogY := by
  have hBridge1 : q11EdgeS002G028082P08LogDown = N3.frac (1465320956437) (1099511627776) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((1465320956437 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (365809328661 : Int) * 1099511627776 * 1 := rfl
  have hBridge7 : (q11EdgeS002G028082P08LogDown - (1 : Rat)) = N3.frac (365809328661) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : ((1465320956437 : Int) * 1 + (1 : Int) * 1099511627776) * (1099511627776 : Int) = (2564832584213 : Int) * 1099511627776 * 1 := rfl
  have hBridge13 : (q11EdgeS002G028082P08LogDown + (1 : Rat)) = N3.frac (2564832584213) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (2564832584213 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (2564832584213 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (365809328661 : Int) * 1099511627776 * (2564832584213 : Int) = (365809328661 : Int) * 1099511627776 * (2564832584213 : Int) := rfl
  have hBridge19 : ((q11EdgeS002G028082P08LogDown - (1 : Rat)) / (q11EdgeS002G028082P08LogDown + (1 : Rat))) = N3.frac (365809328661) (2564832584213) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS002G028082P08LogDown = ((q11EdgeS002G028082P08LogDown - (1 : Rat)) / (q11EdgeS002G028082P08LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS002G028082P08LogDown = N3.frac (365809328661) (2564832584213) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS002G028082P08LogY = N3.frac (365809328661) (2564832584213) := rfl
  have hInt23 : (2564832584213 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (2564832584213 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (365809328661 : Int) * 2564832584213 = (365809328661 : Int) * 2564832584213 := rfl
  have hBridge26 : logCoordinate q11EdgeS002G028082P08LogDown = q11EdgeS002G028082P08LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS002G028082P08LogH0 : Rat := ((682219284359471405388344991224567377680410719088655659791378996182434652180839517905261974260115847720054137092975071238741364 : Rat) / 677568041554365501754727112335507497874121978454520866699271375449300121794777101815382672943503649282133305019001654494681695)
def q11EdgeS002G028082P08LogH1 : Rat := ((104275123558619509526717897580751388520170397640875092984620564256323150689181956089983726862169117367 : Rat) / 308998323821724015332275615122721773052737872021686144835818496944352890791918022180422387456700216965)
def q11EdgeS002G028082P08LogH2 : Rat := ((3177691388293738052897309886892134755656300649255451074772898725782611857824 : Rat) / 15657298237384484173451572750143789279920312291270680198248421460237670772495)
def q11EdgeS002G028082P08LogH3 : Rat := ((483680667956801179493373798602994676464165875394055 : Rat) / 3332167428165530062751752316070676243966074612238397)
def q11EdgeS002G028082P08LogH4 : Rat := ((73566376219866796749599348 : Rat) / 651258252319032837946107531)
def q11EdgeS002G028082P08LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS002G028082P08LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS002G028082P08LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS002G028082P08LogP1 : Rat := ((133816464935411516052921 : Rat) / 6578366185040735736829369)
def q11EdgeS002G028082P08LogP2 : Rat := ((17906846287810219801156954547112081679272632241 : Rat) / 43274901664487403412360419689229561609949020938161)
def q11EdgeS002G028082P08LogP3 : Rat := ((2396230868376560150660785003393910230953678675574973000413074326825961 : Rat) / 284678149770626984971846777275341623271278405295830549059062208367957650409)
def q11EdgeS002G028082P08LogP4 : Rat := ((320655143975262649245659035798550307747526745626545872839505440950596072853715953616832682081 : Rat) / 1872717114071054638377427970440738018501441648616279665671627254208199338132836498063165984586061921)
def q11EdgeS002G028082P08LogP5 : Rat := ((42908937830125065549394451623584468265035569651047452450556765278417008507955679225679941573314225829090647164408601 : Rat) / 12319418937352100031904129315191045415893126880991288485441297735441820396268674578461503144427339077856969182163666445357849)
def q11EdgeS002G028082P08LogP6 : Rat := ((5741922374560683537486004791553618017692587353151409629405477027052040680268675446609574249620009239533872054170186947588720843436783573521 : Rat) / 81041648956827528896338265299517992019164386489464126218579329119551187817587468522287744862503052024021968691781191205789135784688118638511857867281)
theorem q11EdgeS002G028082P08LogH6_exact : hsum (q11EdgeS002G028082P08LogY ^ 2) 6 0 = q11EdgeS002G028082P08LogH6 := by
  have hBridge1 : q11EdgeS002G028082P08LogY = N3.frac (365809328661) (2564832584213) := rfl
  have hInt2 : (2564832584213 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2564832584213 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (6578366185040735736829369 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (365809328661 : Int) * (365809328661 : Int) * (6578366185040735736829369 : Int) = (133816464935411516052921 : Int) * 2564832584213 * 2564832584213 := rfl
  have hBridge6 : (q11EdgeS002G028082P08LogY * q11EdgeS002G028082P08LogY) = N3.frac (133816464935411516052921) (6578366185040735736829369) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G028082P08LogY ^ 2) = (q11EdgeS002G028082P08LogY * q11EdgeS002G028082P08LogY) := pow_two q11EdgeS002G028082P08LogY
  have hBridge8 : (q11EdgeS002G028082P08LogY ^ 2) = N3.frac (133816464935411516052921) (6578366185040735736829369) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G028082P08LogH6 = N3.frac (0) (1) := rfl
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge14 : (0 : Rat) = q11EdgeS002G028082P08LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS002G028082P08LogH5_exact : hsum (q11EdgeS002G028082P08LogY ^ 2) 5 1 = q11EdgeS002G028082P08LogH5 := by
  have hBridge1 : q11EdgeS002G028082P08LogY = N3.frac (365809328661) (2564832584213) := rfl
  have hInt2 : (2564832584213 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2564832584213 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (6578366185040735736829369 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (365809328661 : Int) * (365809328661 : Int) * (6578366185040735736829369 : Int) = (133816464935411516052921 : Int) * 2564832584213 * 2564832584213 := rfl
  have hBridge6 : (q11EdgeS002G028082P08LogY * q11EdgeS002G028082P08LogY) = N3.frac (133816464935411516052921) (6578366185040735736829369) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G028082P08LogY ^ 2) = (q11EdgeS002G028082P08LogY * q11EdgeS002G028082P08LogY) := pow_two q11EdgeS002G028082P08LogY
  have hBridge8 : (q11EdgeS002G028082P08LogY ^ 2) = N3.frac (133816464935411516052921) (6578366185040735736829369) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G028082P08LogH5 = N3.frac (1) (11) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G028082P08LogH6 = N3.frac (0) (1) := rfl
  have hInt19 : (6578366185040735736829369 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (133816464935411516052921 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 6578366185040735736829369 * 1 := rfl
  have hBridge23 : ((q11EdgeS002G028082P08LogY ^ 2) * q11EdgeS002G028082P08LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS002G028082P08LogY ^ 2) * q11EdgeS002G028082P08LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS002G028082P08LogY ^ 2) * q11EdgeS002G028082P08LogH6)) = q11EdgeS002G028082P08LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G028082P08LogY ^ 2) 5 0 q11EdgeS002G028082P08LogH6 q11EdgeS002G028082P08LogH5 q11EdgeS002G028082P08LogH6_exact hBridge32
theorem q11EdgeS002G028082P08LogH4_exact : hsum (q11EdgeS002G028082P08LogY ^ 2) 4 2 = q11EdgeS002G028082P08LogH4 := by
  have hBridge1 : q11EdgeS002G028082P08LogY = N3.frac (365809328661) (2564832584213) := rfl
  have hInt2 : (2564832584213 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2564832584213 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (6578366185040735736829369 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (365809328661 : Int) * (365809328661 : Int) * (6578366185040735736829369 : Int) = (133816464935411516052921 : Int) * 2564832584213 * 2564832584213 := rfl
  have hBridge6 : (q11EdgeS002G028082P08LogY * q11EdgeS002G028082P08LogY) = N3.frac (133816464935411516052921) (6578366185040735736829369) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G028082P08LogY ^ 2) = (q11EdgeS002G028082P08LogY * q11EdgeS002G028082P08LogY) := pow_two q11EdgeS002G028082P08LogY
  have hBridge8 : (q11EdgeS002G028082P08LogY ^ 2) = N3.frac (133816464935411516052921) (6578366185040735736829369) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G028082P08LogH4 = N3.frac (73566376219866796749599348) (651258252319032837946107531) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G028082P08LogH5 = N3.frac (1) (11) := rfl
  have hInt19 : (6578366185040735736829369 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (72362028035448093105123059 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (133816464935411516052921 : Int) * (1 : Int) * (72362028035448093105123059 : Int) = (133816464935411516052921 : Int) * 6578366185040735736829369 * 11 := rfl
  have hBridge23 : ((q11EdgeS002G028082P08LogY ^ 2) * q11EdgeS002G028082P08LogH5) = N3.frac (133816464935411516052921) (72362028035448093105123059) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (72362028035448093105123059 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (651258252319032837946107531 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 72362028035448093105123059 + (133816464935411516052921 : Int) * 9) * (651258252319032837946107531 : Int) = (73566376219866796749599348 : Int) * 9 * 72362028035448093105123059 := rfl
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS002G028082P08LogY ^ 2) * q11EdgeS002G028082P08LogH5)) = N3.frac (73566376219866796749599348) (651258252319032837946107531) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (651258252319032837946107531 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (651258252319032837946107531 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (73566376219866796749599348 : Int) * 651258252319032837946107531 = (73566376219866796749599348 : Int) * 651258252319032837946107531 := rfl
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS002G028082P08LogY ^ 2) * q11EdgeS002G028082P08LogH5)) = q11EdgeS002G028082P08LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G028082P08LogY ^ 2) 4 1 q11EdgeS002G028082P08LogH5 q11EdgeS002G028082P08LogH4 q11EdgeS002G028082P08LogH5_exact hBridge32
theorem q11EdgeS002G028082P08LogH3_exact : hsum (q11EdgeS002G028082P08LogY ^ 2) 3 3 = q11EdgeS002G028082P08LogH3 := by
  have hBridge1 : q11EdgeS002G028082P08LogY = N3.frac (365809328661) (2564832584213) := rfl
  have hInt2 : (2564832584213 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2564832584213 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (6578366185040735736829369 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (365809328661 : Int) * (365809328661 : Int) * (6578366185040735736829369 : Int) = (133816464935411516052921 : Int) * 2564832584213 * 2564832584213 := rfl
  have hBridge6 : (q11EdgeS002G028082P08LogY * q11EdgeS002G028082P08LogY) = N3.frac (133816464935411516052921) (6578366185040735736829369) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G028082P08LogY ^ 2) = (q11EdgeS002G028082P08LogY * q11EdgeS002G028082P08LogY) := pow_two q11EdgeS002G028082P08LogY
  have hBridge8 : (q11EdgeS002G028082P08LogY ^ 2) = N3.frac (133816464935411516052921) (6578366185040735736829369) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G028082P08LogH3 = N3.frac (483680667956801179493373798602994676464165875394055) (3332167428165530062751752316070676243966074612238397) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G028082P08LogH4 = N3.frac (73566376219866796749599348) (651258252319032837946107531) := rfl
  have hInt19 : (6578366185040735736829369 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (651258252319032837946107531 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (476023918309361437535964616581525177709439230319771 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (133816464935411516052921 : Int) * (73566376219866796749599348 : Int) * (476023918309361437535964616581525177709439230319771 : Int) = (1093821378205677422487026003067071250675235010612 : Int) * 6578366185040735736829369 * 651258252319032837946107531 := rfl
  have hBridge23 : ((q11EdgeS002G028082P08LogY ^ 2) * q11EdgeS002G028082P08LogH4) = N3.frac (1093821378205677422487026003067071250675235010612) (476023918309361437535964616581525177709439230319771) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (476023918309361437535964616581525177709439230319771 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (3332167428165530062751752316070676243966074612238397 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 476023918309361437535964616581525177709439230319771 + (1093821378205677422487026003067071250675235010612 : Int) * 7) * (3332167428165530062751752316070676243966074612238397 : Int) = (483680667956801179493373798602994676464165875394055 : Int) * 7 * 476023918309361437535964616581525177709439230319771 := rfl
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS002G028082P08LogY ^ 2) * q11EdgeS002G028082P08LogH4)) = N3.frac (483680667956801179493373798602994676464165875394055) (3332167428165530062751752316070676243966074612238397) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (3332167428165530062751752316070676243966074612238397 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (3332167428165530062751752316070676243966074612238397 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (483680667956801179493373798602994676464165875394055 : Int) * 3332167428165530062751752316070676243966074612238397 = (483680667956801179493373798602994676464165875394055 : Int) * 3332167428165530062751752316070676243966074612238397 := rfl
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS002G028082P08LogY ^ 2) * q11EdgeS002G028082P08LogH4)) = q11EdgeS002G028082P08LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G028082P08LogY ^ 2) 3 2 q11EdgeS002G028082P08LogH4 q11EdgeS002G028082P08LogH3 q11EdgeS002G028082P08LogH4_exact hBridge32
theorem q11EdgeS002G028082P08LogH2_exact : hsum (q11EdgeS002G028082P08LogY ^ 2) 2 4 = q11EdgeS002G028082P08LogH2 := by
  have hBridge1 : q11EdgeS002G028082P08LogY = N3.frac (365809328661) (2564832584213) := rfl
  have hInt2 : (2564832584213 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2564832584213 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (6578366185040735736829369 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (365809328661 : Int) * (365809328661 : Int) * (6578366185040735736829369 : Int) = (133816464935411516052921 : Int) * 2564832584213 * 2564832584213 := rfl
  have hBridge6 : (q11EdgeS002G028082P08LogY * q11EdgeS002G028082P08LogY) = N3.frac (133816464935411516052921) (6578366185040735736829369) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G028082P08LogY ^ 2) = (q11EdgeS002G028082P08LogY * q11EdgeS002G028082P08LogY) := pow_two q11EdgeS002G028082P08LogY
  have hBridge8 : (q11EdgeS002G028082P08LogY ^ 2) = N3.frac (133816464935411516052921) (6578366185040735736829369) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G028082P08LogH2 = N3.frac (3177691388293738052897309886892134755656300649255451074772898725782611857824) (15657298237384484173451572750143789279920312291270680198248421460237670772495) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G028082P08LogH3 = N3.frac (483680667956801179493373798602994676464165875394055) (3332167428165530062751752316070676243966074612238397) := rfl
  have hInt19 : (6578366185040735736829369 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (3332167428165530062751752316070676243966074612238397 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (3131459647476896834690314550028757855984062458254136039649684292047534154499 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (133816464935411516052921 : Int) * (483680667956801179493373798602994676464165875394055 : Int) * (3131459647476896834690314550028757855984062458254136039649684292047534154499 : Int) = (9246348163368243641399067372675379934447638200263007024642886747015540665 : Int) * 6578366185040735736829369 * 3332167428165530062751752316070676243966074612238397 := rfl
  have hBridge23 : ((q11EdgeS002G028082P08LogY ^ 2) * q11EdgeS002G028082P08LogH3) = N3.frac (9246348163368243641399067372675379934447638200263007024642886747015540665) (3131459647476896834690314550028757855984062458254136039649684292047534154499) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (3131459647476896834690314550028757855984062458254136039649684292047534154499 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (15657298237384484173451572750143789279920312291270680198248421460237670772495 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 3131459647476896834690314550028757855984062458254136039649684292047534154499 + (9246348163368243641399067372675379934447638200263007024642886747015540665 : Int) * 5) * (15657298237384484173451572750143789279920312291270680198248421460237670772495 : Int) = (3177691388293738052897309886892134755656300649255451074772898725782611857824 : Int) * 5 * 3131459647476896834690314550028757855984062458254136039649684292047534154499 := rfl
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS002G028082P08LogY ^ 2) * q11EdgeS002G028082P08LogH3)) = N3.frac (3177691388293738052897309886892134755656300649255451074772898725782611857824) (15657298237384484173451572750143789279920312291270680198248421460237670772495) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (15657298237384484173451572750143789279920312291270680198248421460237670772495 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (15657298237384484173451572750143789279920312291270680198248421460237670772495 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (3177691388293738052897309886892134755656300649255451074772898725782611857824 : Int) * 15657298237384484173451572750143789279920312291270680198248421460237670772495 = (3177691388293738052897309886892134755656300649255451074772898725782611857824 : Int) * 15657298237384484173451572750143789279920312291270680198248421460237670772495 := rfl
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS002G028082P08LogY ^ 2) * q11EdgeS002G028082P08LogH3)) = q11EdgeS002G028082P08LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G028082P08LogY ^ 2) 2 3 q11EdgeS002G028082P08LogH3 q11EdgeS002G028082P08LogH2 q11EdgeS002G028082P08LogH3_exact hBridge32
theorem q11EdgeS002G028082P08LogH1_exact : hsum (q11EdgeS002G028082P08LogY ^ 2) 1 5 = q11EdgeS002G028082P08LogH1 := by
  have hBridge1 : q11EdgeS002G028082P08LogY = N3.frac (365809328661) (2564832584213) := rfl
  have hInt2 : (2564832584213 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2564832584213 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (6578366185040735736829369 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (365809328661 : Int) * (365809328661 : Int) * (6578366185040735736829369 : Int) = (133816464935411516052921 : Int) * 2564832584213 * 2564832584213 := rfl
  have hBridge6 : (q11EdgeS002G028082P08LogY * q11EdgeS002G028082P08LogY) = N3.frac (133816464935411516052921) (6578366185040735736829369) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G028082P08LogY ^ 2) = (q11EdgeS002G028082P08LogY * q11EdgeS002G028082P08LogY) := pow_two q11EdgeS002G028082P08LogY
  have hBridge8 : (q11EdgeS002G028082P08LogY ^ 2) = N3.frac (133816464935411516052921) (6578366185040735736829369) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G028082P08LogH1 = N3.frac (104275123558619509526717897580751388520170397640875092984620564256323150689181956089983726862169117367) (308998323821724015332275615122721773052737872021686144835818496944352890791918022180422387456700216965) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G028082P08LogH2 = N3.frac (3177691388293738052897309886892134755656300649255451074772898725782611857824) (15657298237384484173451572750143789279920312291270680198248421460237670772495) := rfl
  have hInt19 : (6578366185040735736829369 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (15657298237384484173451572750143789279920312291270680198248421460237670772495 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (102999441273908005110758538374240591017579290673895381611939498981450963597306007393474129152233405655 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (133816464935411516052921 : Int) * (3177691388293738052897309886892134755656300649255451074772898725782611857824 : Int) * (102999441273908005110758538374240591017579290673895381611939498981450963597306007393474129152233405655 : Int) = (425227428237168138653119735503599167530368988993237124227021758290729030625316232169865903311903904 : Int) * 6578366185040735736829369 * 15657298237384484173451572750143789279920312291270680198248421460237670772495 := rfl
  have hBridge23 : ((q11EdgeS002G028082P08LogY ^ 2) * q11EdgeS002G028082P08LogH2) = N3.frac (425227428237168138653119735503599167530368988993237124227021758290729030625316232169865903311903904) (102999441273908005110758538374240591017579290673895381611939498981450963597306007393474129152233405655) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (102999441273908005110758538374240591017579290673895381611939498981450963597306007393474129152233405655 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (308998323821724015332275615122721773052737872021686144835818496944352890791918022180422387456700216965 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 102999441273908005110758538374240591017579290673895381611939498981450963597306007393474129152233405655 + (425227428237168138653119735503599167530368988993237124227021758290729030625316232169865903311903904 : Int) * 3) * (308998323821724015332275615122721773052737872021686144835818496944352890791918022180422387456700216965 : Int) = (104275123558619509526717897580751388520170397640875092984620564256323150689181956089983726862169117367 : Int) * 3 * 102999441273908005110758538374240591017579290673895381611939498981450963597306007393474129152233405655 := rfl
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS002G028082P08LogY ^ 2) * q11EdgeS002G028082P08LogH2)) = N3.frac (104275123558619509526717897580751388520170397640875092984620564256323150689181956089983726862169117367) (308998323821724015332275615122721773052737872021686144835818496944352890791918022180422387456700216965) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (308998323821724015332275615122721773052737872021686144835818496944352890791918022180422387456700216965 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (308998323821724015332275615122721773052737872021686144835818496944352890791918022180422387456700216965 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (104275123558619509526717897580751388520170397640875092984620564256323150689181956089983726862169117367 : Int) * 308998323821724015332275615122721773052737872021686144835818496944352890791918022180422387456700216965 = (104275123558619509526717897580751388520170397640875092984620564256323150689181956089983726862169117367 : Int) * 308998323821724015332275615122721773052737872021686144835818496944352890791918022180422387456700216965 := rfl
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS002G028082P08LogY ^ 2) * q11EdgeS002G028082P08LogH2)) = q11EdgeS002G028082P08LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G028082P08LogY ^ 2) 1 4 q11EdgeS002G028082P08LogH2 q11EdgeS002G028082P08LogH1 q11EdgeS002G028082P08LogH2_exact hBridge32
theorem q11EdgeS002G028082P08LogH0_exact : hsum (q11EdgeS002G028082P08LogY ^ 2) 0 6 = q11EdgeS002G028082P08LogH0 := by
  have hBridge1 : q11EdgeS002G028082P08LogY = N3.frac (365809328661) (2564832584213) := rfl
  have hInt2 : (2564832584213 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2564832584213 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (6578366185040735736829369 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (365809328661 : Int) * (365809328661 : Int) * (6578366185040735736829369 : Int) = (133816464935411516052921 : Int) * 2564832584213 * 2564832584213 := rfl
  have hBridge6 : (q11EdgeS002G028082P08LogY * q11EdgeS002G028082P08LogY) = N3.frac (133816464935411516052921) (6578366185040735736829369) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G028082P08LogY ^ 2) = (q11EdgeS002G028082P08LogY * q11EdgeS002G028082P08LogY) := pow_two q11EdgeS002G028082P08LogY
  have hBridge8 : (q11EdgeS002G028082P08LogY ^ 2) = N3.frac (133816464935411516052921) (6578366185040735736829369) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G028082P08LogH0 = N3.frac (682219284359471405388344991224567377680410719088655659791378996182434652180839517905261974260115847720054137092975071238741364) (677568041554365501754727112335507497874121978454520866699271375449300121794777101815382672943503649282133305019001654494681695) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G028082P08LogH1 = N3.frac (104275123558619509526717897580751388520170397640875092984620564256323150689181956089983726862169117367) (308998323821724015332275615122721773052737872021686144835818496944352890791918022180422387456700216965) := rfl
  have hInt19 : (6578366185040735736829369 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (308998323821724015332275615122721773052737872021686144835818496944352890791918022180422387456700216965 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (677568041554365501754727112335507497874121978454520866699271375449300121794777101815382672943503649282133305019001654494681695 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (133816464935411516052921 : Int) * (104275123558619509526717897580751388520170397640875092984620564256323150689181956089983726862169117367 : Int) * (677568041554365501754727112335507497874121978454520866699271375449300121794777101815382672943503649282133305019001654494681695 : Int) = (4651242805105903633617878889059879806288740634134793092107620733134530386062416089879301316612198437920832073973416744059669 : Int) * 6578366185040735736829369 * 308998323821724015332275615122721773052737872021686144835818496944352890791918022180422387456700216965 := rfl
  have hBridge23 : ((q11EdgeS002G028082P08LogY ^ 2) * q11EdgeS002G028082P08LogH1) = N3.frac (4651242805105903633617878889059879806288740634134793092107620733134530386062416089879301316612198437920832073973416744059669) (677568041554365501754727112335507497874121978454520866699271375449300121794777101815382672943503649282133305019001654494681695) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (677568041554365501754727112335507497874121978454520866699271375449300121794777101815382672943503649282133305019001654494681695 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (677568041554365501754727112335507497874121978454520866699271375449300121794777101815382672943503649282133305019001654494681695 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 677568041554365501754727112335507497874121978454520866699271375449300121794777101815382672943503649282133305019001654494681695 + (4651242805105903633617878889059879806288740634134793092107620733134530386062416089879301316612198437920832073973416744059669 : Int) * 1) * (677568041554365501754727112335507497874121978454520866699271375449300121794777101815382672943503649282133305019001654494681695 : Int) = (682219284359471405388344991224567377680410719088655659791378996182434652180839517905261974260115847720054137092975071238741364 : Int) * 1 * 677568041554365501754727112335507497874121978454520866699271375449300121794777101815382672943503649282133305019001654494681695 := rfl
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS002G028082P08LogY ^ 2) * q11EdgeS002G028082P08LogH1)) = N3.frac (682219284359471405388344991224567377680410719088655659791378996182434652180839517905261974260115847720054137092975071238741364) (677568041554365501754727112335507497874121978454520866699271375449300121794777101815382672943503649282133305019001654494681695) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (677568041554365501754727112335507497874121978454520866699271375449300121794777101815382672943503649282133305019001654494681695 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (677568041554365501754727112335507497874121978454520866699271375449300121794777101815382672943503649282133305019001654494681695 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (682219284359471405388344991224567377680410719088655659791378996182434652180839517905261974260115847720054137092975071238741364 : Int) * 677568041554365501754727112335507497874121978454520866699271375449300121794777101815382672943503649282133305019001654494681695 = (682219284359471405388344991224567377680410719088655659791378996182434652180839517905261974260115847720054137092975071238741364 : Int) * 677568041554365501754727112335507497874121978454520866699271375449300121794777101815382672943503649282133305019001654494681695 := rfl
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS002G028082P08LogY ^ 2) * q11EdgeS002G028082P08LogH1)) = q11EdgeS002G028082P08LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G028082P08LogY ^ 2) 0 5 q11EdgeS002G028082P08LogH1 q11EdgeS002G028082P08LogH0 q11EdgeS002G028082P08LogH1_exact hBridge32
theorem q11EdgeS002G028082P08LogP0_exact : (q11EdgeS002G028082P08LogY ^ 2) ^ (0 : Nat) = q11EdgeS002G028082P08LogP0 := by
  have hBridge1 : q11EdgeS002G028082P08LogP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS002G028082P08LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS002G028082P08LogP1_exact : (q11EdgeS002G028082P08LogY ^ 2) ^ (1 : Nat) = q11EdgeS002G028082P08LogP1 := by
  have hBridge1 : q11EdgeS002G028082P08LogP1 = N3.frac (133816464935411516052921) (6578366185040735736829369) := rfl
  have hBridge2 : q11EdgeS002G028082P08LogP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS002G028082P08LogY = N3.frac (365809328661) (2564832584213) := rfl
  have hInt4 : (2564832584213 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2564832584213 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (6578366185040735736829369 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (365809328661 : Int) * (365809328661 : Int) * (6578366185040735736829369 : Int) = (133816464935411516052921 : Int) * 2564832584213 * 2564832584213 := rfl
  have hBridge8 : (q11EdgeS002G028082P08LogY * q11EdgeS002G028082P08LogY) = N3.frac (133816464935411516052921) (6578366185040735736829369) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G028082P08LogY ^ 2) = (q11EdgeS002G028082P08LogY * q11EdgeS002G028082P08LogY) := pow_two q11EdgeS002G028082P08LogY
  have hBridge10 : (q11EdgeS002G028082P08LogY ^ 2) = N3.frac (133816464935411516052921) (6578366185040735736829369) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (6578366185040735736829369 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (6578366185040735736829369 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) * (133816464935411516052921 : Int) * (6578366185040735736829369 : Int) = (133816464935411516052921 : Int) * 1 * 6578366185040735736829369 := rfl
  have hBridge15 : (q11EdgeS002G028082P08LogP0 * (q11EdgeS002G028082P08LogY ^ 2)) = N3.frac (133816464935411516052921) (6578366185040735736829369) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (6578366185040735736829369 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (6578366185040735736829369 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (133816464935411516052921 : Int) * 6578366185040735736829369 = (133816464935411516052921 : Int) * 6578366185040735736829369 := rfl
  have hBridge19 : (q11EdgeS002G028082P08LogP0 * (q11EdgeS002G028082P08LogY ^ 2)) = q11EdgeS002G028082P08LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G028082P08LogY ^ 2) 0 q11EdgeS002G028082P08LogP0 q11EdgeS002G028082P08LogP1 q11EdgeS002G028082P08LogP0_exact hBridge19
theorem q11EdgeS002G028082P08LogP2_exact : (q11EdgeS002G028082P08LogY ^ 2) ^ (2 : Nat) = q11EdgeS002G028082P08LogP2 := by
  have hBridge1 : q11EdgeS002G028082P08LogP2 = N3.frac (17906846287810219801156954547112081679272632241) (43274901664487403412360419689229561609949020938161) := rfl
  have hBridge2 : q11EdgeS002G028082P08LogP1 = N3.frac (133816464935411516052921) (6578366185040735736829369) := rfl
  have hBridge3 : q11EdgeS002G028082P08LogY = N3.frac (365809328661) (2564832584213) := rfl
  have hInt4 : (2564832584213 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2564832584213 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (6578366185040735736829369 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (365809328661 : Int) * (365809328661 : Int) * (6578366185040735736829369 : Int) = (133816464935411516052921 : Int) * 2564832584213 * 2564832584213 := rfl
  have hBridge8 : (q11EdgeS002G028082P08LogY * q11EdgeS002G028082P08LogY) = N3.frac (133816464935411516052921) (6578366185040735736829369) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G028082P08LogY ^ 2) = (q11EdgeS002G028082P08LogY * q11EdgeS002G028082P08LogY) := pow_two q11EdgeS002G028082P08LogY
  have hBridge10 : (q11EdgeS002G028082P08LogY ^ 2) = N3.frac (133816464935411516052921) (6578366185040735736829369) := hBridge9.trans hBridge8
  have hInt11 : (6578366185040735736829369 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (6578366185040735736829369 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (43274901664487403412360419689229561609949020938161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (133816464935411516052921 : Int) * (133816464935411516052921 : Int) * (43274901664487403412360419689229561609949020938161 : Int) = (17906846287810219801156954547112081679272632241 : Int) * 6578366185040735736829369 * 6578366185040735736829369 := rfl
  have hBridge15 : (q11EdgeS002G028082P08LogP1 * (q11EdgeS002G028082P08LogY ^ 2)) = N3.frac (17906846287810219801156954547112081679272632241) (43274901664487403412360419689229561609949020938161) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (43274901664487403412360419689229561609949020938161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (43274901664487403412360419689229561609949020938161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (17906846287810219801156954547112081679272632241 : Int) * 43274901664487403412360419689229561609949020938161 = (17906846287810219801156954547112081679272632241 : Int) * 43274901664487403412360419689229561609949020938161 := rfl
  have hBridge19 : (q11EdgeS002G028082P08LogP1 * (q11EdgeS002G028082P08LogY ^ 2)) = q11EdgeS002G028082P08LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G028082P08LogY ^ 2) 1 q11EdgeS002G028082P08LogP1 q11EdgeS002G028082P08LogP2 q11EdgeS002G028082P08LogP1_exact hBridge19
theorem q11EdgeS002G028082P08LogP3_exact : (q11EdgeS002G028082P08LogY ^ 2) ^ (3 : Nat) = q11EdgeS002G028082P08LogP3 := by
  have hBridge1 : q11EdgeS002G028082P08LogP3 = N3.frac (2396230868376560150660785003393910230953678675574973000413074326825961) (284678149770626984971846777275341623271278405295830549059062208367957650409) := rfl
  have hBridge2 : q11EdgeS002G028082P08LogP2 = N3.frac (17906846287810219801156954547112081679272632241) (43274901664487403412360419689229561609949020938161) := rfl
  have hBridge3 : q11EdgeS002G028082P08LogY = N3.frac (365809328661) (2564832584213) := rfl
  have hInt4 : (2564832584213 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2564832584213 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (6578366185040735736829369 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (365809328661 : Int) * (365809328661 : Int) * (6578366185040735736829369 : Int) = (133816464935411516052921 : Int) * 2564832584213 * 2564832584213 := rfl
  have hBridge8 : (q11EdgeS002G028082P08LogY * q11EdgeS002G028082P08LogY) = N3.frac (133816464935411516052921) (6578366185040735736829369) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G028082P08LogY ^ 2) = (q11EdgeS002G028082P08LogY * q11EdgeS002G028082P08LogY) := pow_two q11EdgeS002G028082P08LogY
  have hBridge10 : (q11EdgeS002G028082P08LogY ^ 2) = N3.frac (133816464935411516052921) (6578366185040735736829369) := hBridge9.trans hBridge8
  have hInt11 : (43274901664487403412360419689229561609949020938161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (6578366185040735736829369 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (284678149770626984971846777275341623271278405295830549059062208367957650409 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (17906846287810219801156954547112081679272632241 : Int) * (133816464935411516052921 : Int) * (284678149770626984971846777275341623271278405295830549059062208367957650409 : Int) = (2396230868376560150660785003393910230953678675574973000413074326825961 : Int) * 43274901664487403412360419689229561609949020938161 * 6578366185040735736829369 := rfl
  have hBridge15 : (q11EdgeS002G028082P08LogP2 * (q11EdgeS002G028082P08LogY ^ 2)) = N3.frac (2396230868376560150660785003393910230953678675574973000413074326825961) (284678149770626984971846777275341623271278405295830549059062208367957650409) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (284678149770626984971846777275341623271278405295830549059062208367957650409 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (284678149770626984971846777275341623271278405295830549059062208367957650409 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (2396230868376560150660785003393910230953678675574973000413074326825961 : Int) * 284678149770626984971846777275341623271278405295830549059062208367957650409 = (2396230868376560150660785003393910230953678675574973000413074326825961 : Int) * 284678149770626984971846777275341623271278405295830549059062208367957650409 := rfl
  have hBridge19 : (q11EdgeS002G028082P08LogP2 * (q11EdgeS002G028082P08LogY ^ 2)) = q11EdgeS002G028082P08LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G028082P08LogY ^ 2) 2 q11EdgeS002G028082P08LogP2 q11EdgeS002G028082P08LogP3 q11EdgeS002G028082P08LogP2_exact hBridge19
theorem q11EdgeS002G028082P08LogP4_exact : (q11EdgeS002G028082P08LogY ^ 2) ^ (4 : Nat) = q11EdgeS002G028082P08LogP4 := by
  have hBridge1 : q11EdgeS002G028082P08LogP4 = N3.frac (320655143975262649245659035798550307747526745626545872839505440950596072853715953616832682081) (1872717114071054638377427970440738018501441648616279665671627254208199338132836498063165984586061921) := rfl
  have hBridge2 : q11EdgeS002G028082P08LogP3 = N3.frac (2396230868376560150660785003393910230953678675574973000413074326825961) (284678149770626984971846777275341623271278405295830549059062208367957650409) := rfl
  have hBridge3 : q11EdgeS002G028082P08LogY = N3.frac (365809328661) (2564832584213) := rfl
  have hInt4 : (2564832584213 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2564832584213 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (6578366185040735736829369 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (365809328661 : Int) * (365809328661 : Int) * (6578366185040735736829369 : Int) = (133816464935411516052921 : Int) * 2564832584213 * 2564832584213 := rfl
  have hBridge8 : (q11EdgeS002G028082P08LogY * q11EdgeS002G028082P08LogY) = N3.frac (133816464935411516052921) (6578366185040735736829369) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G028082P08LogY ^ 2) = (q11EdgeS002G028082P08LogY * q11EdgeS002G028082P08LogY) := pow_two q11EdgeS002G028082P08LogY
  have hBridge10 : (q11EdgeS002G028082P08LogY ^ 2) = N3.frac (133816464935411516052921) (6578366185040735736829369) := hBridge9.trans hBridge8
  have hInt11 : (284678149770626984971846777275341623271278405295830549059062208367957650409 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (6578366185040735736829369 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1872717114071054638377427970440738018501441648616279665671627254208199338132836498063165984586061921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (2396230868376560150660785003393910230953678675574973000413074326825961 : Int) * (133816464935411516052921 : Int) * (1872717114071054638377427970440738018501441648616279665671627254208199338132836498063165984586061921 : Int) = (320655143975262649245659035798550307747526745626545872839505440950596072853715953616832682081 : Int) * 284678149770626984971846777275341623271278405295830549059062208367957650409 * 6578366185040735736829369 := rfl
  have hBridge15 : (q11EdgeS002G028082P08LogP3 * (q11EdgeS002G028082P08LogY ^ 2)) = N3.frac (320655143975262649245659035798550307747526745626545872839505440950596072853715953616832682081) (1872717114071054638377427970440738018501441648616279665671627254208199338132836498063165984586061921) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1872717114071054638377427970440738018501441648616279665671627254208199338132836498063165984586061921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1872717114071054638377427970440738018501441648616279665671627254208199338132836498063165984586061921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (320655143975262649245659035798550307747526745626545872839505440950596072853715953616832682081 : Int) * 1872717114071054638377427970440738018501441648616279665671627254208199338132836498063165984586061921 = (320655143975262649245659035798550307747526745626545872839505440950596072853715953616832682081 : Int) * 1872717114071054638377427970440738018501441648616279665671627254208199338132836498063165984586061921 := rfl
  have hBridge19 : (q11EdgeS002G028082P08LogP3 * (q11EdgeS002G028082P08LogY ^ 2)) = q11EdgeS002G028082P08LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G028082P08LogY ^ 2) 3 q11EdgeS002G028082P08LogP3 q11EdgeS002G028082P08LogP4 q11EdgeS002G028082P08LogP3_exact hBridge19
theorem q11EdgeS002G028082P08LogP5_exact : (q11EdgeS002G028082P08LogY ^ 2) ^ (5 : Nat) = q11EdgeS002G028082P08LogP5 := by
  have hBridge1 : q11EdgeS002G028082P08LogP5 = N3.frac (42908937830125065549394451623584468265035569651047452450556765278417008507955679225679941573314225829090647164408601) (12319418937352100031904129315191045415893126880991288485441297735441820396268674578461503144427339077856969182163666445357849) := rfl
  have hBridge2 : q11EdgeS002G028082P08LogP4 = N3.frac (320655143975262649245659035798550307747526745626545872839505440950596072853715953616832682081) (1872717114071054638377427970440738018501441648616279665671627254208199338132836498063165984586061921) := rfl
  have hBridge3 : q11EdgeS002G028082P08LogY = N3.frac (365809328661) (2564832584213) := rfl
  have hInt4 : (2564832584213 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2564832584213 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (6578366185040735736829369 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (365809328661 : Int) * (365809328661 : Int) * (6578366185040735736829369 : Int) = (133816464935411516052921 : Int) * 2564832584213 * 2564832584213 := rfl
  have hBridge8 : (q11EdgeS002G028082P08LogY * q11EdgeS002G028082P08LogY) = N3.frac (133816464935411516052921) (6578366185040735736829369) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G028082P08LogY ^ 2) = (q11EdgeS002G028082P08LogY * q11EdgeS002G028082P08LogY) := pow_two q11EdgeS002G028082P08LogY
  have hBridge10 : (q11EdgeS002G028082P08LogY ^ 2) = N3.frac (133816464935411516052921) (6578366185040735736829369) := hBridge9.trans hBridge8
  have hInt11 : (1872717114071054638377427970440738018501441648616279665671627254208199338132836498063165984586061921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (6578366185040735736829369 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (12319418937352100031904129315191045415893126880991288485441297735441820396268674578461503144427339077856969182163666445357849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (320655143975262649245659035798550307747526745626545872839505440950596072853715953616832682081 : Int) * (133816464935411516052921 : Int) * (12319418937352100031904129315191045415893126880991288485441297735441820396268674578461503144427339077856969182163666445357849 : Int) = (42908937830125065549394451623584468265035569651047452450556765278417008507955679225679941573314225829090647164408601 : Int) * 1872717114071054638377427970440738018501441648616279665671627254208199338132836498063165984586061921 * 6578366185040735736829369 := rfl
  have hBridge15 : (q11EdgeS002G028082P08LogP4 * (q11EdgeS002G028082P08LogY ^ 2)) = N3.frac (42908937830125065549394451623584468265035569651047452450556765278417008507955679225679941573314225829090647164408601) (12319418937352100031904129315191045415893126880991288485441297735441820396268674578461503144427339077856969182163666445357849) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (12319418937352100031904129315191045415893126880991288485441297735441820396268674578461503144427339077856969182163666445357849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (12319418937352100031904129315191045415893126880991288485441297735441820396268674578461503144427339077856969182163666445357849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (42908937830125065549394451623584468265035569651047452450556765278417008507955679225679941573314225829090647164408601 : Int) * 12319418937352100031904129315191045415893126880991288485441297735441820396268674578461503144427339077856969182163666445357849 = (42908937830125065549394451623584468265035569651047452450556765278417008507955679225679941573314225829090647164408601 : Int) * 12319418937352100031904129315191045415893126880991288485441297735441820396268674578461503144427339077856969182163666445357849 := rfl
  have hBridge19 : (q11EdgeS002G028082P08LogP4 * (q11EdgeS002G028082P08LogY ^ 2)) = q11EdgeS002G028082P08LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G028082P08LogY ^ 2) 4 q11EdgeS002G028082P08LogP4 q11EdgeS002G028082P08LogP5 q11EdgeS002G028082P08LogP4_exact hBridge19
theorem q11EdgeS002G028082P08LogP6_exact : (q11EdgeS002G028082P08LogY ^ 2) ^ (6 : Nat) = q11EdgeS002G028082P08LogP6 := by
  have hBridge1 : q11EdgeS002G028082P08LogP6 = N3.frac (5741922374560683537486004791553618017692587353151409629405477027052040680268675446609574249620009239533872054170186947588720843436783573521) (81041648956827528896338265299517992019164386489464126218579329119551187817587468522287744862503052024021968691781191205789135784688118638511857867281) := rfl
  have hBridge2 : q11EdgeS002G028082P08LogP5 = N3.frac (42908937830125065549394451623584468265035569651047452450556765278417008507955679225679941573314225829090647164408601) (12319418937352100031904129315191045415893126880991288485441297735441820396268674578461503144427339077856969182163666445357849) := rfl
  have hBridge3 : q11EdgeS002G028082P08LogY = N3.frac (365809328661) (2564832584213) := rfl
  have hInt4 : (2564832584213 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2564832584213 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (6578366185040735736829369 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (365809328661 : Int) * (365809328661 : Int) * (6578366185040735736829369 : Int) = (133816464935411516052921 : Int) * 2564832584213 * 2564832584213 := rfl
  have hBridge8 : (q11EdgeS002G028082P08LogY * q11EdgeS002G028082P08LogY) = N3.frac (133816464935411516052921) (6578366185040735736829369) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G028082P08LogY ^ 2) = (q11EdgeS002G028082P08LogY * q11EdgeS002G028082P08LogY) := pow_two q11EdgeS002G028082P08LogY
  have hBridge10 : (q11EdgeS002G028082P08LogY ^ 2) = N3.frac (133816464935411516052921) (6578366185040735736829369) := hBridge9.trans hBridge8
  have hInt11 : (12319418937352100031904129315191045415893126880991288485441297735441820396268674578461503144427339077856969182163666445357849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (6578366185040735736829369 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (81041648956827528896338265299517992019164386489464126218579329119551187817587468522287744862503052024021968691781191205789135784688118638511857867281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (42908937830125065549394451623584468265035569651047452450556765278417008507955679225679941573314225829090647164408601 : Int) * (133816464935411516052921 : Int) * (81041648956827528896338265299517992019164386489464126218579329119551187817587468522287744862503052024021968691781191205789135784688118638511857867281 : Int) = (5741922374560683537486004791553618017692587353151409629405477027052040680268675446609574249620009239533872054170186947588720843436783573521 : Int) * 12319418937352100031904129315191045415893126880991288485441297735441820396268674578461503144427339077856969182163666445357849 * 6578366185040735736829369 := rfl
  have hBridge15 : (q11EdgeS002G028082P08LogP5 * (q11EdgeS002G028082P08LogY ^ 2)) = N3.frac (5741922374560683537486004791553618017692587353151409629405477027052040680268675446609574249620009239533872054170186947588720843436783573521) (81041648956827528896338265299517992019164386489464126218579329119551187817587468522287744862503052024021968691781191205789135784688118638511857867281) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (81041648956827528896338265299517992019164386489464126218579329119551187817587468522287744862503052024021968691781191205789135784688118638511857867281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (81041648956827528896338265299517992019164386489464126218579329119551187817587468522287744862503052024021968691781191205789135784688118638511857867281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (5741922374560683537486004791553618017692587353151409629405477027052040680268675446609574249620009239533872054170186947588720843436783573521 : Int) * 81041648956827528896338265299517992019164386489464126218579329119551187817587468522287744862503052024021968691781191205789135784688118638511857867281 = (5741922374560683537486004791553618017692587353151409629405477027052040680268675446609574249620009239533872054170186947588720843436783573521 : Int) * 81041648956827528896338265299517992019164386489464126218579329119551187817587468522287744862503052024021968691781191205789135784688118638511857867281 := rfl
  have hBridge19 : (q11EdgeS002G028082P08LogP5 * (q11EdgeS002G028082P08LogY ^ 2)) = q11EdgeS002G028082P08LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G028082P08LogY ^ 2) 5 q11EdgeS002G028082P08LogP5 q11EdgeS002G028082P08LogP6 q11EdgeS002G028082P08LogP5_exact hBridge19
def q11EdgeS002G028082P08LogPositive : QI := ⟨((315788749857 : Rat) / 1099511627776), ((19736796869 : Rat) / 68719476736)⟩
theorem q11EdgeS002G028082P08LogPositive_exact : logPos q11EdgeS002G028082P08LogArgument q11EdgeS002G028082P08LogK = q11EdgeS002G028082P08LogPositive := by
  refine q11LogPos082_exact q11EdgeS002G028082P08LogArgument q11EdgeS002G028082P08LogK q11EdgeS002G028082P08LogDown q11EdgeS002G028082P08LogUp q11EdgeS002G028082P08LogY q11EdgeS002G028082P08LogH0 q11EdgeS002G028082P08LogP6 q11EdgeS002G028082P08LogPositive
    q11EdgeS002G028082P08LogDown_exact q11EdgeS002G028082P08LogUp_exact q11EdgeS002G028082P08LogY_exact q11EdgeS002G028082P08LogH0_exact q11EdgeS002G028082P08LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G028082P08LogDown = N3.frac (1465320956437) (1099511627776) := rfl
  have hBridge5 : q11EdgeS002G028082P08LogUp = N3.frac (732660478219) (549755813888) := rfl
  have hBridge6 : q11EdgeS002G028082P08LogY = N3.frac (365809328661) (2564832584213) := rfl
  have hBridge7 : q11EdgeS002G028082P08LogH0 = N3.frac (682219284359471405388344991224567377680410719088655659791378996182434652180839517905261974260115847720054137092975071238741364) (677568041554365501754727112335507497874121978454520866699271375449300121794777101815382672943503649282133305019001654494681695) := rfl
  have hBridge8 : q11EdgeS002G028082P08LogP6 = N3.frac (5741922374560683537486004791553618017692587353151409629405477027052040680268675446609574249620009239533872054170186947588720843436783573521) (81041648956827528896338265299517992019164386489464126218579329119551187817587468522287744862503052024021968691781191205789135784688118638511857867281) := rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt11 : (0 : Int) * 1099511627776 < (1465320956437 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1465320956436 rfl
  have hBridge12 : (0 : Rat) < q11EdgeS002G028082P08LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt14 : 0 < (2564832584213 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2564832584212 rfl
  have hInt15 : (0 : Int) * 2564832584213 ≤ (365809328661 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 365809328661 rfl
  have hBridge16 : (0 : Rat) ≤ q11EdgeS002G028082P08LogY := by simpa only [hBridge1, hBridge6] using N3.le hInt13 hInt14 hInt15
  have hInt17 : (2564832584213 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (677568041554365501754727112335507497874121978454520866699271375449300121794777101815382672943503649282133305019001654494681695 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1737848591000024639197113125620094845651321877777889062429024697417807395345113797695466554681189860138689987041440576566917018451717081035 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (365809328661 : Int) * (682219284359471405388344991224567377680410719088655659791378996182434652180839517905261974260115847720054137092975071238741364 : Int) * (1737848591000024639197113125620094845651321877777889062429024697417807395345113797695466554681189860138689987041440576566917018451717081035 : Int) = (249562178411126092201936659233720928719432280560569384649282361908912501994775943612302771803424440442559911356556868949052628019451433604 : Int) * 2564832584213 * 677568041554365501754727112335507497874121978454520866699271375449300121794777101815382672943503649282133305019001654494681695 := rfl
  have hBridge21 : (q11EdgeS002G028082P08LogY * q11EdgeS002G028082P08LogH0) = N3.frac (249562178411126092201936659233720928719432280560569384649282361908912501994775943612302771803424440442559911356556868949052628019451433604) (1737848591000024639197113125620094845651321877777889062429024697417807395345113797695466554681189860138689987041440576566917018451717081035) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1737848591000024639197113125620094845651321877777889062429024697417807395345113797695466554681189860138689987041440576566917018451717081035 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1737848591000024639197113125620094845651321877777889062429024697417807395345113797695466554681189860138689987041440576566917018451717081035 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (2 : Int) * (249562178411126092201936659233720928719432280560569384649282361908912501994775943612302771803424440442559911356556868949052628019451433604 : Int) * (1737848591000024639197113125620094845651321877777889062429024697417807395345113797695466554681189860138689987041440576566917018451717081035 : Int) = (499124356822252184403873318467441857438864561121138769298564723817825003989551887224605543606848880885119822713113737898105256038902867208 : Int) * 1 * 1737848591000024639197113125620094845651321877777889062429024697417807395345113797695466554681189860138689987041440576566917018451717081035 := rfl
  have hBridge26 : ((2 : Rat) * (q11EdgeS002G028082P08LogY * q11EdgeS002G028082P08LogH0)) = N3.frac (499124356822252184403873318467441857438864561121138769298564723817825003989551887224605543606848880885119822713113737898105256038902867208) (1737848591000024639197113125620094845651321877777889062429024697417807395345113797695466554681189860138689987041440576566917018451717081035) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge21).trans (N3.mul hInt22 hInt23 hInt24 hInt25)
  have hInt27 : (2564832584213 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (81041648956827528896338265299517992019164386489464126218579329119551187817587468522287744862503052024021968691781191205789135784688118638511857867281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (207858261922822726609334204781160315933802103220628977946756828399242315072916590541184069042473717286371846113624931534291618620601580883851499598382082009834853 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (365809328661 : Int) * (5741922374560683537486004791553618017692587353151409629405477027052040680268675446609574249620009239533872054170186947588720843436783573521 : Int) * (207858261922822726609334204781160315933802103220628977946756828399242315072916590541184069042473717286371846113624931534291618620601580883851499598382082009834853 : Int) = (2100448769061618629653030040481258250237758999932416079218628355822365137159145914231942704828528414266502876705865112738294764473347487022869545985381 : Int) * 2564832584213 * 81041648956827528896338265299517992019164386489464126218579329119551187817587468522287744862503052024021968691781191205789135784688118638511857867281 := rfl
  have hBridge31 : (q11EdgeS002G028082P08LogY * q11EdgeS002G028082P08LogP6) = N3.frac (2100448769061618629653030040481258250237758999932416079218628355822365137159145914231942704828528414266502876705865112738294764473347487022869545985381) (207858261922822726609334204781160315933802103220628977946756828399242315072916590541184069042473717286371846113624931534291618620601580883851499598382082009834853) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge8).trans (N3.mul hInt27 hInt28 hInt29 hInt30)
  have hInt32 : (2564832584213 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (2564832584213 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (6578366185040735736829369 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (365809328661 : Int) * (365809328661 : Int) * (6578366185040735736829369 : Int) = (133816464935411516052921 : Int) * 2564832584213 * 2564832584213 := rfl
  have hBridge36 : (q11EdgeS002G028082P08LogY * q11EdgeS002G028082P08LogY) = N3.frac (133816464935411516052921) (6578366185040735736829369) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt32 hInt33 hInt34 hInt35)
  have hBridge37 : (q11EdgeS002G028082P08LogY ^ 2) = (q11EdgeS002G028082P08LogY * q11EdgeS002G028082P08LogY) := pow_two q11EdgeS002G028082P08LogY
  have hBridge38 : (q11EdgeS002G028082P08LogY ^ 2) = N3.frac (133816464935411516052921) (6578366185040735736829369) := hBridge37.trans hBridge36
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (6578366185040735736829369 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (6578366185040735736829369 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((1 : Int) * 6578366185040735736829369 - (133816464935411516052921 : Int) * 1) * (6578366185040735736829369 : Int) = (6444549720105324220776448 : Int) * 1 * 6578366185040735736829369 := rfl
  have hBridge43 : ((1 : Rat) - (q11EdgeS002G028082P08LogY ^ 2)) = N3.frac (6444549720105324220776448) (6578366185040735736829369) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge38).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (207858261922822726609334204781160315933802103220628977946756828399242315072916590541184069042473717286371846113624931534291618620601580883851499598382082009834853 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (6578366185040735736829369 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (203630030012993470131006947207496573839612513148528844562367321849468547473571643174401328878081136960446672787178847551688709672506571157649251901154308942462976 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (6444549720105324220776448 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt48 : (2100448769061618629653030040481258250237758999932416079218628355822365137159145914231942704828528414266502876705865112738294764473347487022869545985381 : Int) * 6578366185040735736829369 * (203630030012993470131006947207496573839612513148528844562367321849468547473571643174401328878081136960446672787178847551688709672506571157649251901154308942462976 : Int) = (2100448769061618629653030040481258250237758999932416079218628355822365137159145914231942704828528414266502876705865112738294764473347487022869545985381 : Int) * 207858261922822726609334204781160315933802103220628977946756828399242315072916590541184069042473717286371846113624931534291618620601580883851499598382082009834853 * (6444549720105324220776448 : Int) := rfl
  have hBridge49 : ((q11EdgeS002G028082P08LogY * q11EdgeS002G028082P08LogP6) / ((1 : Rat) - (q11EdgeS002G028082P08LogY ^ 2))) = N3.frac (2100448769061618629653030040481258250237758999932416079218628355822365137159145914231942704828528414266502876705865112738294764473347487022869545985381) (203630030012993470131006947207496573839612513148528844562367321849468547473571643174401328878081136960446672787178847551688709672506571157649251901154308942462976) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge31 hBridge43).trans (N3.div hInt44 hInt47 hInt45 hInt46 hInt48)
  have hInt50 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (203630030012993470131006947207496573839612513148528844562367321849468547473571643174401328878081136960446672787178847551688709672506571157649251901154308942462976 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt52 : (101815015006496735065503473603748286919806256574264422281183660924734273736785821587200664439040568480223336393589423775844354836253285578824625950577154471231488 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt53 : (2 : Int) * (2100448769061618629653030040481258250237758999932416079218628355822365137159145914231942704828528414266502876705865112738294764473347487022869545985381 : Int) * (101815015006496735065503473603748286919806256574264422281183660924734273736785821587200664439040568480223336393589423775844354836253285578824625950577154471231488 : Int) = (2100448769061618629653030040481258250237758999932416079218628355822365137159145914231942704828528414266502876705865112738294764473347487022869545985381 : Int) * 1 * 203630030012993470131006947207496573839612513148528844562367321849468547473571643174401328878081136960446672787178847551688709672506571157649251901154308942462976 := rfl
  have hBridge54 : ((2 : Rat) * ((q11EdgeS002G028082P08LogY * q11EdgeS002G028082P08LogP6) / ((1 : Rat) - (q11EdgeS002G028082P08LogY ^ 2)))) = N3.frac (2100448769061618629653030040481258250237758999932416079218628355822365137159145914231942704828528414266502876705865112738294764473347487022869545985381) (101815015006496735065503473603748286919806256574264422281183660924734273736785821587200664439040568480223336393589423775844354836253285578824625950577154471231488) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge49).trans (N3.mul hInt50 hInt51 hInt52 hInt53)
  have hInt55 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge56 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt55
  have hBridge57 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge56, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge58 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge56, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge60 : (q11EdgeS002G028082P08LogK : Rat) = (0 : Rat) := by simp only [q11EdgeS002G028082P08LogK, Int.cast_ofNat, Int.cast_zero]
  have hBridge61 : (q11EdgeS002G028082P08LogK : Rat) = N3.frac (0) (1) := hBridge60.trans hBridge59
  have hInt62 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt63 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt64 : (0 : Int) * 1 ≤ (0 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 0 rfl
  have hBridge65 : (0 : Rat) ≤ (q11EdgeS002G028082P08LogK : Rat) := by simpa only [hBridge1, hBridge61] using N3.le hInt62 hInt63 hInt64
  have hInt66 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt67 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt68 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : ((732660478219 : Int) * 1099511627776 - (1465320956437 : Int) * 549755813888) * (1099511627776 : Int) = (1 : Int) * 549755813888 * 1099511627776 := rfl
  have hBridge70 : (q11EdgeS002G028082P08LogUp - q11EdgeS002G028082P08LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt66 hInt67 hInt68 hInt69)
  have hInt71 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt72 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt73 : (1465320956437 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (1465320956437 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (1 : Int) * 1099511627776 * (1465320956437 : Int) = (1 : Int) * 1099511627776 * (1465320956437 : Int) := rfl
  have hBridge76 : ((q11EdgeS002G028082P08LogUp - q11EdgeS002G028082P08LogDown) / q11EdgeS002G028082P08LogDown) = N3.frac (1) (1465320956437) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge70 hBridge4).trans (N3.div hInt71 hInt74 hInt72 hInt73 hInt75)
  have hInt77 : (1737848591000024639197113125620094845651321877777889062429024697417807395345113797695466554681189860138689987041440576566917018451717081035 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt78 : (101815015006496735065503473603748286919806256574264422281183660924734273736785821587200664439040568480223336393589423775844354836253285578824625950577154471231488 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt79 : (5599825825357320428602691048206155780589344111584543225465101350860385055523220187296036544147231266412283501647418307671439515993930706835354427281743495917731840 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt80 : ((499124356822252184403873318467441857438864561121138769298564723817825003989551887224605543606848880885119822713113737898105256038902867208 : Int) * 101815015006496735065503473603748286919806256574264422281183660924734273736785821587200664439040568480223336393589423775844354836253285578824625950577154471231488 - (2100448769061618629653030040481258250237758999932416079218628355822365137159145914231942704828528414266502876705865112738294764473347487022869545985381 : Int) * 1737848591000024639197113125620094845651321877777889062429024697417807395345113797695466554681189860138689987041440576566917018451717081035) * (5599825825357320428602691048206155780589344111584543225465101350860385055523220187296036544147231266412283501647418307671439515993930706835354427281743495917731840 : Int) = (1608315866912772962062720805377274066671694828186256077341030947854754786564682577985948105982795587639606025111240109130514479128090734507075561086412290569762637 : Int) * 1737848591000024639197113125620094845651321877777889062429024697417807395345113797695466554681189860138689987041440576566917018451717081035 * 101815015006496735065503473603748286919806256574264422281183660924734273736785821587200664439040568480223336393589423775844354836253285578824625950577154471231488 := rfl
  have hBridge81 : (((2 : Rat) * (q11EdgeS002G028082P08LogY * q11EdgeS002G028082P08LogH0)) - ((2 : Rat) * ((q11EdgeS002G028082P08LogY * q11EdgeS002G028082P08LogP6) / ((1 : Rat) - (q11EdgeS002G028082P08LogY ^ 2))))) = N3.frac (1608315866912772962062720805377274066671694828186256077341030947854754786564682577985948105982795587639606025111240109130514479128090734507075561086412290569762637) (5599825825357320428602691048206155780589344111584543225465101350860385055523220187296036544147231266412283501647418307671439515993930706835354427281743495917731840) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge26 hBridge54).trans (N3.sub hInt77 hInt78 hInt79 hInt80)
  have hInt82 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt83 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt84 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt85 : (0 : Int) * (693147180559945309417 : Int) * (1 : Int) = (0 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge86 : ((q11EdgeS002G028082P08LogK : Rat) * L2.lo) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge61 hBridge57).trans (N3.mul hInt82 hInt83 hInt84 hInt85)
  have hInt87 : (5599825825357320428602691048206155780589344111584543225465101350860385055523220187296036544147231266412283501647418307671439515993930706835354427281743495917731840 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (5599825825357320428602691048206155780589344111584543225465101350860385055523220187296036544147231266412283501647418307671439515993930706835354427281743495917731840 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt90 : ((1608315866912772962062720805377274066671694828186256077341030947854754786564682577985948105982795587639606025111240109130514479128090734507075561086412290569762637 : Int) * 1 + (0 : Int) * 5599825825357320428602691048206155780589344111584543225465101350860385055523220187296036544147231266412283501647418307671439515993930706835354427281743495917731840) * (5599825825357320428602691048206155780589344111584543225465101350860385055523220187296036544147231266412283501647418307671439515993930706835354427281743495917731840 : Int) = (1608315866912772962062720805377274066671694828186256077341030947854754786564682577985948105982795587639606025111240109130514479128090734507075561086412290569762637 : Int) * 5599825825357320428602691048206155780589344111584543225465101350860385055523220187296036544147231266412283501647418307671439515993930706835354427281743495917731840 * 1 := rfl
  have hBridge91 : ((((2 : Rat) * (q11EdgeS002G028082P08LogY * q11EdgeS002G028082P08LogH0)) - ((2 : Rat) * ((q11EdgeS002G028082P08LogY * q11EdgeS002G028082P08LogP6) / ((1 : Rat) - (q11EdgeS002G028082P08LogY ^ 2))))) + ((q11EdgeS002G028082P08LogK : Rat) * L2.lo)) = N3.frac (1608315866912772962062720805377274066671694828186256077341030947854754786564682577985948105982795587639606025111240109130514479128090734507075561086412290569762637) (5599825825357320428602691048206155780589344111584543225465101350860385055523220187296036544147231266412283501647418307671439515993930706835354427281743495917731840) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge81 hBridge86).trans (N3.add hInt87 hInt88 hInt89 hInt90)
  have hInt92 : (1737848591000024639197113125620094845651321877777889062429024697417807395345113797695466554681189860138689987041440576566917018451717081035 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (101815015006496735065503473603748286919806256574264422281183660924734273736785821587200664439040568480223336393589423775844354836253285578824625950577154471231488 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (5599825825357320428602691048206155780589344111584543225465101350860385055523220187296036544147231266412283501647418307671439515993930706835354427281743495917731840 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt95 : ((499124356822252184403873318467441857438864561121138769298564723817825003989551887224605543606848880885119822713113737898105256038902867208 : Int) * 101815015006496735065503473603748286919806256574264422281183660924734273736785821587200664439040568480223336393589423775844354836253285578824625950577154471231488 + (2100448769061618629653030040481258250237758999932416079218628355822365137159145914231942704828528414266502876705865112738294764473347487022869545985381 : Int) * 1737848591000024639197113125620094845651321877777889062429024697417807395345113797695466554681189860138689987041440576566917018451717081035) * (5599825825357320428602691048206155780589344111584543225465101350860385055523220187296036544147231266412283501647418307671439515993930706835354427281743495917731840 : Int) = (1608315867143822326659498854639107371124633235712409567333596716568803905705142743073454156548309285170744150680555425568159641529303158599143784658927940628154547 : Int) * 1737848591000024639197113125620094845651321877777889062429024697417807395345113797695466554681189860138689987041440576566917018451717081035 * 101815015006496735065503473603748286919806256574264422281183660924734273736785821587200664439040568480223336393589423775844354836253285578824625950577154471231488 := rfl
  have hBridge96 : (((2 : Rat) * (q11EdgeS002G028082P08LogY * q11EdgeS002G028082P08LogH0)) + ((2 : Rat) * ((q11EdgeS002G028082P08LogY * q11EdgeS002G028082P08LogP6) / ((1 : Rat) - (q11EdgeS002G028082P08LogY ^ 2))))) = N3.frac (1608315867143822326659498854639107371124633235712409567333596716568803905705142743073454156548309285170744150680555425568159641529303158599143784658927940628154547) (5599825825357320428602691048206155780589344111584543225465101350860385055523220187296036544147231266412283501647418307671439515993930706835354427281743495917731840) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge26 hBridge54).trans (N3.add hInt92 hInt93 hInt94 hInt95)
  have hInt97 : (5599825825357320428602691048206155780589344111584543225465101350860385055523220187296036544147231266412283501647418307671439515993930706835354427281743495917731840 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (1465320956437 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (5599825825357320428602691048206155780589344111584543225465101350860385055523220187296036544147231266412283501647418307671439515993930706835354427281743495917731840 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt100 : ((1608315867143822326659498854639107371124633235712409567333596716568803905705142743073454156548309285170744150680555425568159641529303158599143784658927940628154547 : Int) * 1465320956437 + (1 : Int) * 5599825825357320428602691048206155780589344111584543225465101350860385055523220187296036544147231266412283501647418307671439515993930706835354427281743495917731840) * (5599825825357320428602691048206155780589344111584543225465101350860385055523220187296036544147231266412283501647418307671439515993930706835354427281743495917731840 : Int) = (1608315867147643896125736184948506821017574367018644752119120092018428872564194661619903670222293484348890713832254619177695974878721292384639312808989972925810867 : Int) * 5599825825357320428602691048206155780589344111584543225465101350860385055523220187296036544147231266412283501647418307671439515993930706835354427281743495917731840 * 1465320956437 := rfl
  have hBridge101 : ((((2 : Rat) * (q11EdgeS002G028082P08LogY * q11EdgeS002G028082P08LogH0)) + ((2 : Rat) * ((q11EdgeS002G028082P08LogY * q11EdgeS002G028082P08LogP6) / ((1 : Rat) - (q11EdgeS002G028082P08LogY ^ 2))))) + ((q11EdgeS002G028082P08LogUp - q11EdgeS002G028082P08LogDown) / q11EdgeS002G028082P08LogDown)) = N3.frac (1608315867147643896125736184948506821017574367018644752119120092018428872564194661619903670222293484348890713832254619177695974878721292384639312808989972925810867) (5599825825357320428602691048206155780589344111584543225465101350860385055523220187296036544147231266412283501647418307671439515993930706835354427281743495917731840) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge96 hBridge76).trans (N3.add hInt97 hInt98 hInt99 hInt100)
  have hInt102 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt105 : (0 : Int) * (693147180559945309418 : Int) * (1 : Int) = (0 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge106 : ((q11EdgeS002G028082P08LogK : Rat) * L2.hi) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge61 hBridge58).trans (N3.mul hInt102 hInt103 hInt104 hInt105)
  have hInt107 : (5599825825357320428602691048206155780589344111584543225465101350860385055523220187296036544147231266412283501647418307671439515993930706835354427281743495917731840 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (5599825825357320428602691048206155780589344111584543225465101350860385055523220187296036544147231266412283501647418307671439515993930706835354427281743495917731840 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt110 : ((1608315867147643896125736184948506821017574367018644752119120092018428872564194661619903670222293484348890713832254619177695974878721292384639312808989972925810867 : Int) * 1 + (0 : Int) * 5599825825357320428602691048206155780589344111584543225465101350860385055523220187296036544147231266412283501647418307671439515993930706835354427281743495917731840) * (5599825825357320428602691048206155780589344111584543225465101350860385055523220187296036544147231266412283501647418307671439515993930706835354427281743495917731840 : Int) = (1608315867147643896125736184948506821017574367018644752119120092018428872564194661619903670222293484348890713832254619177695974878721292384639312808989972925810867 : Int) * 5599825825357320428602691048206155780589344111584543225465101350860385055523220187296036544147231266412283501647418307671439515993930706835354427281743495917731840 * 1 := rfl
  have hBridge111 : (((((2 : Rat) * (q11EdgeS002G028082P08LogY * q11EdgeS002G028082P08LogH0)) + ((2 : Rat) * ((q11EdgeS002G028082P08LogY * q11EdgeS002G028082P08LogP6) / ((1 : Rat) - (q11EdgeS002G028082P08LogY ^ 2))))) + ((q11EdgeS002G028082P08LogUp - q11EdgeS002G028082P08LogDown) / q11EdgeS002G028082P08LogDown)) + ((q11EdgeS002G028082P08LogK : Rat) * L2.hi)) = N3.frac (1608315867147643896125736184948506821017574367018644752119120092018428872564194661619903670222293484348890713832254619177695974878721292384639312808989972925810867) (5599825825357320428602691048206155780589344111584543225465101350860385055523220187296036544147231266412283501647418307671439515993930706835354427281743495917731840) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge101 hBridge106).trans (N3.add hInt107 hInt108 hInt109 hInt110)
  have hInt112 : 0 < (5599825825357320428602691048206155780589344111584543225465101350860385055523220187296036544147231266412283501647418307671439515993930706835354427281743495917731840 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt113 : (315788749857 : Int) * 5599825825357320428602691048206155780589344111584543225465101350860385055523220187296036544147231266412283501647418307671439515993930706835354427281743495917731840 ≤ (1608315866912772962062720805377274066671694828186256077341030947854754786564682577985948105982795587639606025111240109130514479128090734507075561086412290569762637 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 700150851692015868761446479763367430923848774406644379770682567738360452917092216566989048495765783492116492973377519151285993877163838737707305011090821251858432 rfl
  have hInt114 : (1608315866912772962062720805377274066671694828186256077341030947854754786564682577985948105982795587639606025111240109130514479128090734507075561086412290569762637 : Int) * 1099511627776 < ((315788749857 : Int)+1) * 5599825825357320428602691048206155780589344111584543225465101350860385055523220187296036544147231266412283501647418307671439515993930706835354427281743495917731840 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 4899674973665304559841244568442788349665495337177898845694418783122024602606127970729047495651465482920167008674040788520153522116766868097647122270652674665873407 rfl
  have hBridge115 : (rdn ((((2 : Rat) * (q11EdgeS002G028082P08LogY * q11EdgeS002G028082P08LogH0)) - ((2 : Rat) * ((q11EdgeS002G028082P08LogY * q11EdgeS002G028082P08LogP6) / ((1 : Rat) - (q11EdgeS002G028082P08LogY ^ 2))))) + ((q11EdgeS002G028082P08LogK : Rat) * L2.lo))) = N3.frac (315788749857) 1099511627776 := root129_rdn_cert (315788749857 : Int) hInt112 hBridge91 hInt113 hInt114
  have hInt116 : 0 < (5599825825357320428602691048206155780589344111584543225465101350860385055523220187296036544147231266412283501647418307671439515993930706835354427281743495917731840 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt117 : ((315788749904 : Int)-1) * 5599825825357320428602691048206155780589344111584543225465101350860385055523220187296036544147231266412283501647418307671439515993930706835354427281743495917731840 < (1608315867147643896125736184948506821017574367018644752119120092018428872564194661619903670222293484348890713832254619177695974878721292384639312808989972925810867 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1351485914150881504326280936086151383825893877081926486612044894233190917000895383572175941477049476763206897283768319947299928523451690016315147958954175099830271 rfl
  have hInt118 : (1608315867147643896125736184948506821017574367018644752119120092018428872564194661619903670222293484348890713832254619177695974878721292384639312808989972925810867 : Int) * 1099511627776 ≤ (315788749904 : Int) * 5599825825357320428602691048206155780589344111584543225465101350860385055523220187296036544147231266412283501647418307671439515993930706835354427281743495917731840 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 4248339911206438924276410112120004396763450234502616738853056456627194138522324803723860602670181789649076604363649987724139587470479016819039279322789320817901568 rfl
  have hBridge119 : (rup (((((2 : Rat) * (q11EdgeS002G028082P08LogY * q11EdgeS002G028082P08LogH0)) + ((2 : Rat) * ((q11EdgeS002G028082P08LogY * q11EdgeS002G028082P08LogP6) / ((1 : Rat) - (q11EdgeS002G028082P08LogY ^ 2))))) + ((q11EdgeS002G028082P08LogUp - q11EdgeS002G028082P08LogDown) / q11EdgeS002G028082P08LogDown)) + ((q11EdgeS002G028082P08LogK : Rat) * L2.hi))) = N3.frac (315788749904) 1099511627776 := root129_rup_cert (315788749904 : Int) hInt116 hBridge111 hInt117 hInt118
  have hBridge120 : q11EdgeS002G028082P08LogPositive.lo = N3.frac (315788749857) (1099511627776) := rfl
  have hBridge121 : q11EdgeS002G028082P08LogPositive.hi = N3.frac (19736796869) (68719476736) := rfl
  have hInt122 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt123 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt124 : (315788749857 : Int) * 1099511627776 = (315788749857 : Int) * 1099511627776 := rfl
  have hBridge125 : (rdn ((((2 : Rat) * (q11EdgeS002G028082P08LogY * q11EdgeS002G028082P08LogH0)) - ((2 : Rat) * ((q11EdgeS002G028082P08LogY * q11EdgeS002G028082P08LogP6) / ((1 : Rat) - (q11EdgeS002G028082P08LogY ^ 2))))) + ((q11EdgeS002G028082P08LogK : Rat) * L2.lo))) = q11EdgeS002G028082P08LogPositive.lo := by simpa only [hBridge115, hBridge120] using N3.eq hInt122 hInt123 hInt124
  have hInt126 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt127 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt128 : (315788749904 : Int) * 68719476736 = (19736796869 : Int) * 1099511627776 := rfl
  have hBridge129 : (rup (((((2 : Rat) * (q11EdgeS002G028082P08LogY * q11EdgeS002G028082P08LogH0)) + ((2 : Rat) * ((q11EdgeS002G028082P08LogY * q11EdgeS002G028082P08LogP6) / ((1 : Rat) - (q11EdgeS002G028082P08LogY ^ 2))))) + ((q11EdgeS002G028082P08LogUp - q11EdgeS002G028082P08LogDown) / q11EdgeS002G028082P08LogDown)) + ((q11EdgeS002G028082P08LogK : Rat) * L2.hi))) = q11EdgeS002G028082P08LogPositive.hi := by simpa only [hBridge119, hBridge121] using N3.eq hInt126 hInt127 hInt128
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge65, abs_of_nonneg hBridge16]
  exact ⟨hBridge125, hBridge129⟩
def q11EdgeS002G028082P08LogValue : QI := ⟨((315788749857 : Rat) / 1099511627776), ((19736796869 : Rat) / 68719476736)⟩
theorem q11EdgeS002G028082P08LogValue_exact : logI q11EdgeS002G028082P08LogArgument = q11EdgeS002G028082P08LogValue := by
  refine q11LogI082_exact q11EdgeS002G028082P08LogArgument q11EdgeS002G028082P08LogK q11EdgeS002G028082P08LogPositive q11EdgeS002G028082P08LogValue q11EdgeS002G028082P08LogK_exact q11EdgeS002G028082P08LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G028082P08LogArgument = N3.frac (8247744521921770695833739109168086319361) (6188740401847984058415342056634025000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (6188740401847984058415342056634025000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 6188740401847984058415342056634024999999 rfl
  have hInt7 : (0 : Int) * 6188740401847984058415342056634025000000 < (8247744521921770695833739109168086319361 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 8247744521921770695833739109168086319360 rfl
  have hBridge8 : (0 : Rat) < q11EdgeS002G028082P08LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS002G028082P08LogPositive.lo = N3.frac (315788749857) (1099511627776) := rfl
  have hBridge10 : q11EdgeS002G028082P08LogPositive.hi = N3.frac (19736796869) (68719476736) := rfl
  have hBridge11 : q11EdgeS002G028082P08LogValue.lo = N3.frac (315788749857) (1099511627776) := rfl
  have hBridge12 : q11EdgeS002G028082P08LogValue.hi = N3.frac (19736796869) (68719476736) := rfl
  have hInt13 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (315788749857 : Int) * 1099511627776 = (315788749857 : Int) * 1099511627776 := rfl
  have hBridge16 : q11EdgeS002G028082P08LogPositive.lo = q11EdgeS002G028082P08LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (19736796869 : Int) * 68719476736 = (19736796869 : Int) * 68719476736 := rfl
  have hBridge20 : q11EdgeS002G028082P08LogPositive.hi = q11EdgeS002G028082P08LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS002G028082P08AtanMagnitude : Rat := ((89582674469337743231 : Rat) / 14922766393750000000)
def q11EdgeS002G028082P08AtanReduced : Rat := ((14922766393750000000 : Rat) / 89582674469337743231)
def q11EdgeS002G028082P08AtanRatio : Rat := ((-29891608894337743231 : Rat) / 373253464271100972924)
def q11EdgeS002G028082P08AtanDown : Rat := ((-88053225753 : Rat) / 1099511627776)
def q11EdgeS002G028082P08AtanUp : Rat := ((-11006653219 : Rat) / 137438953472)
def q11EdgeS002G028082P08AtanIndex : Nat := 1
theorem q11EdgeS002G028082P08AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS002G028082P08AtanArgument = q11EdgeS002G028082P08AtanMagnitude := by
  have hBridge1 : q11EdgeS002G028082P08AtanArgument = N3.frac (89582674469337743231) (14922766393750000000) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (14922766393750000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 14922766393749999999 rfl
  have hInt5 : (0 : Int) * 14922766393750000000 ≤ (89582674469337743231 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 89582674469337743231 rfl
  have hBridge6 : (0 : Rat) ≤ q11EdgeS002G028082P08AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS002G028082P08AtanMagnitude = N3.frac (89582674469337743231) (14922766393750000000) := rfl
  have hInt8 : (14922766393750000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (14922766393750000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (89582674469337743231 : Int) * 14922766393750000000 = (89582674469337743231 : Int) * 14922766393750000000 := rfl
  have hBridge11 : q11EdgeS002G028082P08AtanArgument = q11EdgeS002G028082P08AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS002G028082P08AtanReduced_exact : q11AtanPArg082 q11EdgeS002G028082P08AtanMagnitude = q11EdgeS002G028082P08AtanReduced := by
  have hBridge1 : q11EdgeS002G028082P08AtanMagnitude = N3.frac (89582674469337743231) (14922766393750000000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (14922766393750000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 14922766393749999999 rfl
  have hInt5 : (1 : Int) * 14922766393750000000 < (89582674469337743231 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 74659908075587743230 rfl
  have hBridge6 : (1 : Rat) < q11EdgeS002G028082P08AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (14922766393750000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (89582674469337743231 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (89582674469337743231 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) * 14922766393750000000 * (89582674469337743231 : Int) = (14922766393750000000 : Int) * 1 * (89582674469337743231 : Int) := rfl
  have hBridge12 : ((1 : Rat) / q11EdgeS002G028082P08AtanMagnitude) = N3.frac (14922766393750000000) (89582674469337743231) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS002G028082P08AtanReduced = N3.frac (14922766393750000000) (89582674469337743231) := rfl
  have hInt14 : (89582674469337743231 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (89582674469337743231 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (14922766393750000000 : Int) * 89582674469337743231 = (14922766393750000000 : Int) * 89582674469337743231 := rfl
  have hBridge17 : ((1 : Rat) / q11EdgeS002G028082P08AtanMagnitude) = q11EdgeS002G028082P08AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS002G028082P08AtanIndex_exact : atIdx q11EdgeS002G028082P08AtanReduced = q11EdgeS002G028082P08AtanIndex := by
  have hBridge1 : q11EdgeS002G028082P08AtanReduced = N3.frac (14922766393750000000) (89582674469337743231) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt11 : 0 < (89582674469337743231 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 89582674469337743230 rfl
  have hInt12 : (1 : Int) * 89582674469337743231 ≤ (14922766393750000000 : Int) * 8 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 29799456680662256769 rfl
  have hBridge13 : ((1 : Rat) / (8 : Rat)) ≤ q11EdgeS002G028082P08AtanReduced := by simpa only [hBridge9, hBridge1] using N3.le hInt10 hInt11 hInt12
  have hBridge14 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hBridge15 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (3 : Int) * 1 * (8 : Int) = (3 : Int) * 1 * (8 : Int) := rfl
  have hBridge21 : ((3 : Rat) / (8 : Rat)) = N3.frac (3) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge14 hBridge15).trans (N3.div hInt16 hInt19 hInt17 hInt18 hInt20)
  have hInt22 : 0 < (89582674469337743231 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 89582674469337743230 rfl
  have hInt23 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt24 : (14922766393750000000 : Int) * 8 < (3 : Int) * 89582674469337743231 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 149365892258013229692 rfl
  have hBridge25 : q11EdgeS002G028082P08AtanReduced < ((3 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge21] using N3.lt hInt22 hInt23 hInt24
  simp only [atIdx, if_neg (not_lt_of_ge hBridge13), if_pos hBridge25, q11EdgeS002G028082P08AtanIndex]
theorem q11EdgeS002G028082P08AtanRatio_exact : (q11EdgeS002G028082P08AtanReduced - (q11EdgeS002G028082P08AtanIndex : Rat) / 4) / (1 + q11EdgeS002G028082P08AtanReduced * ((q11EdgeS002G028082P08AtanIndex : Rat) / 4)) = q11EdgeS002G028082P08AtanRatio := by
  have hBridge1 : q11EdgeS002G028082P08AtanReduced = N3.frac (14922766393750000000) (89582674469337743231) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (q11EdgeS002G028082P08AtanIndex : Rat) = (1 : Rat) := by simp only [q11EdgeS002G028082P08AtanIndex, Nat.cast_one]
  have hBridge4 : (q11EdgeS002G028082P08AtanIndex : Rat) = N3.frac (1) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) * 1 * (4 : Int) = (1 : Int) * 1 * (4 : Int) := rfl
  have hBridge11 : ((q11EdgeS002G028082P08AtanIndex : Rat) / (4 : Rat)) = N3.frac (1) (4) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (89582674469337743231 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (358330697877350972924 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : ((14922766393750000000 : Int) * 4 - (1 : Int) * 89582674469337743231) * (358330697877350972924 : Int) = (-29891608894337743231 : Int) * 89582674469337743231 * 4 := rfl
  have hBridge16 : (q11EdgeS002G028082P08AtanReduced - ((q11EdgeS002G028082P08AtanIndex : Rat) / (4 : Rat))) = N3.frac (-29891608894337743231) (358330697877350972924) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (89582674469337743231 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (89582674469337743231 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (14922766393750000000 : Int) * (1 : Int) * (89582674469337743231 : Int) = (3730691598437500000 : Int) * 89582674469337743231 * 4 := rfl
  have hBridge22 : (q11EdgeS002G028082P08AtanReduced * ((q11EdgeS002G028082P08AtanIndex : Rat) / (4 : Rat))) = N3.frac (3730691598437500000) (89582674469337743231) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (89582674469337743231 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (89582674469337743231 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : ((1 : Int) * 89582674469337743231 + (3730691598437500000 : Int) * 1) * (89582674469337743231 : Int) = (93313366067775243231 : Int) * 1 * 89582674469337743231 := rfl
  have hBridge27 : ((1 : Rat) + (q11EdgeS002G028082P08AtanReduced * ((q11EdgeS002G028082P08AtanIndex : Rat) / (4 : Rat)))) = N3.frac (93313366067775243231) (89582674469337743231) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (358330697877350972924 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (89582674469337743231 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (373253464271100972924 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (93313366067775243231 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (-29891608894337743231 : Int) * 89582674469337743231 * (373253464271100972924 : Int) = (-29891608894337743231 : Int) * 358330697877350972924 * (93313366067775243231 : Int) := rfl
  have hBridge33 : ((q11EdgeS002G028082P08AtanReduced - ((q11EdgeS002G028082P08AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS002G028082P08AtanReduced * ((q11EdgeS002G028082P08AtanIndex : Rat) / (4 : Rat))))) = N3.frac (-29891608894337743231) (373253464271100972924) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS002G028082P08AtanRatio = N3.frac (-29891608894337743231) (373253464271100972924) := rfl
  have hInt35 : (373253464271100972924 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (373253464271100972924 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (-29891608894337743231 : Int) * 373253464271100972924 = (-29891608894337743231 : Int) * 373253464271100972924 := rfl
  have hBridge38 : ((q11EdgeS002G028082P08AtanReduced - ((q11EdgeS002G028082P08AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS002G028082P08AtanReduced * ((q11EdgeS002G028082P08AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS002G028082P08AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS002G028082P08AtanDown_exact : rdn q11EdgeS002G028082P08AtanRatio = q11EdgeS002G028082P08AtanDown := by
  have hBridge1 : q11EdgeS002G028082P08AtanRatio = N3.frac (-29891608894337743231) (373253464271100972924) := rfl
  have hInt2 : 0 < (373253464271100972924 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : (-88053225753 : Int) * 373253464271100972924 ≤ (-29891608894337743231 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 295721913303776927516 rfl
  have hInt4 : (-29891608894337743231 : Int) * 1099511627776 < ((-88053225753 : Int)+1) * 373253464271100972924 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 77531550967324045407 rfl
  have hBridge5 : (rdn q11EdgeS002G028082P08AtanRatio) = N3.frac (-88053225753) 1099511627776 := root129_rdn_cert (-88053225753 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS002G028082P08AtanDown = N3.frac (-88053225753) (1099511627776) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (-88053225753 : Int) * 1099511627776 = (-88053225753 : Int) * 1099511627776 := rfl
  have hBridge10 : (rdn q11EdgeS002G028082P08AtanRatio) = q11EdgeS002G028082P08AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS002G028082P08AtanUp_exact : rup q11EdgeS002G028082P08AtanRatio = q11EdgeS002G028082P08AtanUp := by
  have hBridge1 : q11EdgeS002G028082P08AtanRatio = N3.frac (-29891608894337743231) (373253464271100972924) := rfl
  have hInt2 : 0 < (373253464271100972924 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : ((-88053225752 : Int)-1) * 373253464271100972924 < (-29891608894337743231 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 295721913303776927515 rfl
  have hInt4 : (-29891608894337743231 : Int) * 1099511627776 ≤ (-88053225752 : Int) * 373253464271100972924 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 77531550967324045408 rfl
  have hBridge5 : (rup q11EdgeS002G028082P08AtanRatio) = N3.frac (-88053225752) 1099511627776 := root129_rup_cert (-88053225752 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS002G028082P08AtanUp = N3.frac (-11006653219) (137438953472) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (-88053225752 : Int) * 137438953472 = (-11006653219 : Int) * 1099511627776 := rfl
  have hBridge10 : (rup q11EdgeS002G028082P08AtanRatio) = q11EdgeS002G028082P08AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS002G028082P08AtanH0 : Rat := ((992049003189289596686718195956298993276528463159911063167795274811727147710220244002134174489722202992355028718360761841997 : Rat) / (385 * 2 ^ 400))
def q11EdgeS002G028082P08AtanH1 : Rat := ((819204959810125354553345730739081564420461826815487995373858261797709456155682362166967648834362921 : Rat) / (1155 * 2 ^ 320))
def q11EdgeS002G028082P08AtanH2 : Rat := ((135427080511202094495563023709007704835638466867193677377119719961455518957 : Rat) / (385 * 2 ^ 240))
def q11EdgeS002G028082P08AtanH3 : Rat := ((15996745453963854706308791872145722683659916563751 : Rat) / (77 * 2 ^ 160))
def q11EdgeS002G028082P08AtanH4 : Rat := ((13228403680671341880014855 : Rat) / (99 * 2 ^ 80))
def q11EdgeS002G028082P08AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS002G028082P08AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS002G028082P08AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS002G028082P08AtanP1 : Rat := ((7753370565508782417009 : Rat) / (1 * 2 ^ 80))
def q11EdgeS002G028082P08AtanP2 : Rat := ((60114755126097976457313131428027519972506081 : Rat) / (1 * 2 ^ 160))
def q11EdgeS002G028082P08AtanP3 : Rat := ((466091972947456244381154913238940743486684579045885430118130331729 : Rat) / (1 * 2 ^ 240))
def q11EdgeS002G028082P08AtanP4 : Rat := ((3613783783870722937354993374786445744537439648823866732375249491113314071454155581978561 : Rat) / (1 * 2 ^ 320))
def q11EdgeS002G028082P08AtanP5 : Rat := ((28019004819976214635864220673498891219345123778773106295502067019152384788870985835817595126793146307999744049 : Rat) / (1 * 2 ^ 400))
def q11EdgeS002G028082P08AtanP6 : Rat := ((217241727246052283552326161314896337750014352990080953419464378752585807314745895389328251102985303520443236330810392214403584129441 : Rat) / (1 * 2 ^ 480))
theorem q11EdgeS002G028082P08AtanH6_exact : hsum (-q11EdgeS002G028082P08AtanDown ^ 2) 6 0 = q11EdgeS002G028082P08AtanH6 := by
  have hBridge1 : q11EdgeS002G028082P08AtanDown = N3.frac (-88053225753) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-88053225753 : Int) * (-88053225753 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (7753370565508782417009 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS002G028082P08AtanDown * q11EdgeS002G028082P08AtanDown) = N3.frac (7753370565508782417009) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G028082P08AtanDown ^ 2) = (q11EdgeS002G028082P08AtanDown * q11EdgeS002G028082P08AtanDown) := pow_two q11EdgeS002G028082P08AtanDown
  have hBridge8 : (q11EdgeS002G028082P08AtanDown ^ 2) = N3.frac (7753370565508782417009) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G028082P08AtanDown ^ 2)) = N3.frac (-7753370565508782417009) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (7753370565508782417009) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G028082P08AtanH6 = N3.frac (0) (1) := rfl
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge15 : (0 : Rat) = q11EdgeS002G028082P08AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS002G028082P08AtanH5_exact : hsum (-q11EdgeS002G028082P08AtanDown ^ 2) 5 1 = q11EdgeS002G028082P08AtanH5 := by
  have hBridge1 : q11EdgeS002G028082P08AtanDown = N3.frac (-88053225753) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-88053225753 : Int) * (-88053225753 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (7753370565508782417009 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS002G028082P08AtanDown * q11EdgeS002G028082P08AtanDown) = N3.frac (7753370565508782417009) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G028082P08AtanDown ^ 2) = (q11EdgeS002G028082P08AtanDown * q11EdgeS002G028082P08AtanDown) := pow_two q11EdgeS002G028082P08AtanDown
  have hBridge8 : (q11EdgeS002G028082P08AtanDown ^ 2) = N3.frac (7753370565508782417009) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G028082P08AtanDown ^ 2)) = N3.frac (-7753370565508782417009) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (7753370565508782417009) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G028082P08AtanH5 = N3.frac (1) (11) := rfl
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G028082P08AtanH6 = N3.frac (0) (1) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (-7753370565508782417009 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS002G028082P08AtanDown ^ 2)) * q11EdgeS002G028082P08AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS002G028082P08AtanDown ^ 2)) * q11EdgeS002G028082P08AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS002G028082P08AtanDown ^ 2)) * q11EdgeS002G028082P08AtanH6)) = q11EdgeS002G028082P08AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G028082P08AtanDown ^ 2) 5 0 q11EdgeS002G028082P08AtanH6 q11EdgeS002G028082P08AtanH5 q11EdgeS002G028082P08AtanH6_exact hBridge33
private theorem root158SharedFracBridge_f0e49aa88e7daca0 : q11EdgeS002G028082P08AtanH4 = N3.frac (13228403680671341880014855) (((99 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS002G028082P08AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G028082P08AtanH4_exact : hsum (-q11EdgeS002G028082P08AtanDown ^ 2) 4 2 = q11EdgeS002G028082P08AtanH4 := by
  have hBridge1 : q11EdgeS002G028082P08AtanDown = N3.frac (-88053225753) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-88053225753 : Int) * (-88053225753 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (7753370565508782417009 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS002G028082P08AtanDown * q11EdgeS002G028082P08AtanDown) = N3.frac (7753370565508782417009) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G028082P08AtanDown ^ 2) = (q11EdgeS002G028082P08AtanDown * q11EdgeS002G028082P08AtanDown) := pow_two q11EdgeS002G028082P08AtanDown
  have hBridge8 : (q11EdgeS002G028082P08AtanDown ^ 2) = N3.frac (7753370565508782417009) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G028082P08AtanDown ^ 2)) = N3.frac (-7753370565508782417009) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (7753370565508782417009) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G028082P08AtanH4 = N3.frac (13228403680671341880014855) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_f0e49aa88e7daca0
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G028082P08AtanH5 = N3.frac (1) (11) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-7753370565508782417009 : Int) * (1 : Int) * (((11 * 2 ^ 80 : Nat) : Int) : Int) = (-7753370565508782417009 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS002G028082P08AtanDown ^ 2)) * q11EdgeS002G028082P08AtanH5) = N3.frac (-7753370565508782417009) (((11 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 80 : Nat) : Int) + (-7753370565508782417009 : Int) * 9) * (((99 * 2 ^ 80 : Nat) : Int) : Int) = (13228403680671341880014855 : Int) * 9 * ((11 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS002G028082P08AtanDown ^ 2)) * q11EdgeS002G028082P08AtanH5)) = N3.frac (13228403680671341880014855) (((99 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (13228403680671341880014855 : Int) * ((99 * 2 ^ 80 : Nat) : Int) = (13228403680671341880014855 : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS002G028082P08AtanDown ^ 2)) * q11EdgeS002G028082P08AtanH5)) = q11EdgeS002G028082P08AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G028082P08AtanDown ^ 2) 4 1 q11EdgeS002G028082P08AtanH5 q11EdgeS002G028082P08AtanH4 q11EdgeS002G028082P08AtanH5_exact hBridge33
private theorem root158SharedFracBridge_24337d9826ee9710 : q11EdgeS002G028082P08AtanH3 = N3.frac (15996745453963854706308791872145722683659916563751) (((77 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS002G028082P08AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G028082P08AtanH3_exact : hsum (-q11EdgeS002G028082P08AtanDown ^ 2) 3 3 = q11EdgeS002G028082P08AtanH3 := by
  have hBridge1 : q11EdgeS002G028082P08AtanDown = N3.frac (-88053225753) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-88053225753 : Int) * (-88053225753 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (7753370565508782417009 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS002G028082P08AtanDown * q11EdgeS002G028082P08AtanDown) = N3.frac (7753370565508782417009) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G028082P08AtanDown ^ 2) = (q11EdgeS002G028082P08AtanDown * q11EdgeS002G028082P08AtanDown) := pow_two q11EdgeS002G028082P08AtanDown
  have hBridge8 : (q11EdgeS002G028082P08AtanDown ^ 2) = N3.frac (7753370565508782417009) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G028082P08AtanDown ^ 2)) = N3.frac (-7753370565508782417009) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (7753370565508782417009) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G028082P08AtanH3 = N3.frac (15996745453963854706308791872145722683659916563751) (((77 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_24337d9826ee9710
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G028082P08AtanH4 = N3.frac (13228403680671341880014855) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_f0e49aa88e7daca0
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((11 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-7753370565508782417009 : Int) * (13228403680671341880014855 : Int) * (((11 * 2 ^ 160 : Nat) : Int) : Int) = (-11396079525153913418820183961912933222191629855 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS002G028082P08AtanDown ^ 2)) * q11EdgeS002G028082P08AtanH4) = N3.frac (-11396079525153913418820183961912933222191629855) (((11 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((77 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 160 : Nat) : Int) + (-11396079525153913418820183961912933222191629855 : Int) * 7) * (((77 * 2 ^ 160 : Nat) : Int) : Int) = (15996745453963854706308791872145722683659916563751 : Int) * 7 * ((11 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS002G028082P08AtanDown ^ 2)) * q11EdgeS002G028082P08AtanH4)) = N3.frac (15996745453963854706308791872145722683659916563751) (((77 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((77 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt31 : (((77 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt32 : (15996745453963854706308791872145722683659916563751 : Int) * ((77 * 2 ^ 160 : Nat) : Int) = (15996745453963854706308791872145722683659916563751 : Int) * ((77 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS002G028082P08AtanDown ^ 2)) * q11EdgeS002G028082P08AtanH4)) = q11EdgeS002G028082P08AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G028082P08AtanDown ^ 2) 3 2 q11EdgeS002G028082P08AtanH4 q11EdgeS002G028082P08AtanH3 q11EdgeS002G028082P08AtanH4_exact hBridge33
private theorem root158SharedFracBridge_b49d68157cfe4a8e : q11EdgeS002G028082P08AtanH2 = N3.frac (135427080511202094495563023709007704835638466867193677377119719961455518957) (((385 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS002G028082P08AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G028082P08AtanH2_exact : hsum (-q11EdgeS002G028082P08AtanDown ^ 2) 2 4 = q11EdgeS002G028082P08AtanH2 := by
  have hBridge1 : q11EdgeS002G028082P08AtanDown = N3.frac (-88053225753) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-88053225753 : Int) * (-88053225753 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (7753370565508782417009 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS002G028082P08AtanDown * q11EdgeS002G028082P08AtanDown) = N3.frac (7753370565508782417009) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G028082P08AtanDown ^ 2) = (q11EdgeS002G028082P08AtanDown * q11EdgeS002G028082P08AtanDown) := pow_two q11EdgeS002G028082P08AtanDown
  have hBridge8 : (q11EdgeS002G028082P08AtanDown ^ 2) = N3.frac (7753370565508782417009) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G028082P08AtanDown ^ 2)) = N3.frac (-7753370565508782417009) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (7753370565508782417009) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G028082P08AtanH2 = N3.frac (135427080511202094495563023709007704835638466867193677377119719961455518957) (((385 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_b49d68157cfe4a8e
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G028082P08AtanH3 = N3.frac (15996745453963854706308791872145722683659916563751) (((77 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_24337d9826ee9710
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((77 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt22 : (((77 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt23 : (-7753370565508782417009 : Int) * (15996745453963854706308791872145722683659916563751 : Int) * (((77 * 2 ^ 240 : Nat) : Int) : Int) = (-124028695346699776470176769639404176615558638445796479648791507615240759 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((77 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS002G028082P08AtanDown ^ 2)) * q11EdgeS002G028082P08AtanH3) = N3.frac (-124028695346699776470176769639404176615558638445796479648791507615240759) (((77 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((77 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt27 : (((385 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt28 : ((1 : Int) * ((77 * 2 ^ 240 : Nat) : Int) + (-124028695346699776470176769639404176615558638445796479648791507615240759 : Int) * 5) * (((385 * 2 ^ 240 : Nat) : Int) : Int) = (135427080511202094495563023709007704835638466867193677377119719961455518957 : Int) * 5 * ((77 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS002G028082P08AtanDown ^ 2)) * q11EdgeS002G028082P08AtanH3)) = N3.frac (135427080511202094495563023709007704835638466867193677377119719961455518957) (((385 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((385 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt31 : (((385 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt32 : (135427080511202094495563023709007704835638466867193677377119719961455518957 : Int) * ((385 * 2 ^ 240 : Nat) : Int) = (135427080511202094495563023709007704835638466867193677377119719961455518957 : Int) * ((385 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS002G028082P08AtanDown ^ 2)) * q11EdgeS002G028082P08AtanH3)) = q11EdgeS002G028082P08AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G028082P08AtanDown ^ 2) 2 3 q11EdgeS002G028082P08AtanH3 q11EdgeS002G028082P08AtanH2 q11EdgeS002G028082P08AtanH3_exact hBridge33
private theorem root158SharedFracBridge_8c923d71d70d973b : q11EdgeS002G028082P08AtanH1 = N3.frac (819204959810125354553345730739081564420461826815487995373858261797709456155682362166967648834362921) (((1155 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS002G028082P08AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G028082P08AtanH1_exact : hsum (-q11EdgeS002G028082P08AtanDown ^ 2) 1 5 = q11EdgeS002G028082P08AtanH1 := by
  have hBridge1 : q11EdgeS002G028082P08AtanDown = N3.frac (-88053225753) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-88053225753 : Int) * (-88053225753 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (7753370565508782417009 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS002G028082P08AtanDown * q11EdgeS002G028082P08AtanDown) = N3.frac (7753370565508782417009) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G028082P08AtanDown ^ 2) = (q11EdgeS002G028082P08AtanDown * q11EdgeS002G028082P08AtanDown) := pow_two q11EdgeS002G028082P08AtanDown
  have hBridge8 : (q11EdgeS002G028082P08AtanDown ^ 2) = N3.frac (7753370565508782417009) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G028082P08AtanDown ^ 2)) = N3.frac (-7753370565508782417009) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (7753370565508782417009) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G028082P08AtanH1 = N3.frac (819204959810125354553345730739081564420461826815487995373858261797709456155682362166967648834362921) (((1155 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_8c923d71d70d973b
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G028082P08AtanH2 = N3.frac (135427080511202094495563023709007704835638466867193677377119719961455518957) (((385 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_b49d68157cfe4a8e
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((385 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt22 : (((385 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt23 : (-7753370565508782417009 : Int) * (135427080511202094495563023709007704835638466867193677377119719961455518957 : Int) * (((385 * 2 ^ 320 : Nat) : Int) : Int) = (-1050016339808342389579208712065333233859804763941107018584252404615046089954749863957584878739613 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((385 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS002G028082P08AtanDown ^ 2)) * q11EdgeS002G028082P08AtanH2) = N3.frac (-1050016339808342389579208712065333233859804763941107018584252404615046089954749863957584878739613) (((385 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((385 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt27 : (((1155 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt28 : ((1 : Int) * ((385 * 2 ^ 320 : Nat) : Int) + (-1050016339808342389579208712065333233859804763941107018584252404615046089954749863957584878739613 : Int) * 3) * (((1155 * 2 ^ 320 : Nat) : Int) : Int) = (819204959810125354553345730739081564420461826815487995373858261797709456155682362166967648834362921 : Int) * 3 * ((385 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS002G028082P08AtanDown ^ 2)) * q11EdgeS002G028082P08AtanH2)) = N3.frac (819204959810125354553345730739081564420461826815487995373858261797709456155682362166967648834362921) (((1155 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((1155 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt31 : (((1155 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt32 : (819204959810125354553345730739081564420461826815487995373858261797709456155682362166967648834362921 : Int) * ((1155 * 2 ^ 320 : Nat) : Int) = (819204959810125354553345730739081564420461826815487995373858261797709456155682362166967648834362921 : Int) * ((1155 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS002G028082P08AtanDown ^ 2)) * q11EdgeS002G028082P08AtanH2)) = q11EdgeS002G028082P08AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G028082P08AtanDown ^ 2) 1 4 q11EdgeS002G028082P08AtanH2 q11EdgeS002G028082P08AtanH1 q11EdgeS002G028082P08AtanH2_exact hBridge33
private theorem root158SharedFracBridge_02f67c0e14eb257f : q11EdgeS002G028082P08AtanH0 = N3.frac (992049003189289596686718195956298993276528463159911063167795274811727147710220244002134174489722202992355028718360761841997) (((385 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS002G028082P08AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G028082P08AtanH0_exact : hsum (-q11EdgeS002G028082P08AtanDown ^ 2) 0 6 = q11EdgeS002G028082P08AtanH0 := by
  have hBridge1 : q11EdgeS002G028082P08AtanDown = N3.frac (-88053225753) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-88053225753 : Int) * (-88053225753 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (7753370565508782417009 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS002G028082P08AtanDown * q11EdgeS002G028082P08AtanDown) = N3.frac (7753370565508782417009) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G028082P08AtanDown ^ 2) = (q11EdgeS002G028082P08AtanDown * q11EdgeS002G028082P08AtanDown) := pow_two q11EdgeS002G028082P08AtanDown
  have hBridge8 : (q11EdgeS002G028082P08AtanDown ^ 2) = N3.frac (7753370565508782417009) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G028082P08AtanDown ^ 2)) = N3.frac (-7753370565508782417009) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (7753370565508782417009) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G028082P08AtanH0 = N3.frac (992049003189289596686718195956298993276528463159911063167795274811727147710220244002134174489722202992355028718360761841997) (((385 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_02f67c0e14eb257f
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G028082P08AtanH1 = N3.frac (819204959810125354553345730739081564420461826815487995373858261797709456155682362166967648834362921) (((1155 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_8c923d71d70d973b
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((1155 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt22 : (((385 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt23 : (-7753370565508782417009 : Int) * (819204959810125354553345730739081564420461826815487995373858261797709456155682362166967648834362921 : Int) * (((385 * 2 ^ 400 : Nat) : Int) : Int) = (-2117199874170210330810685264860578340408267079339989272008577456422186766263615930279286523130862110467692491147023107763 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((1155 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS002G028082P08AtanDown ^ 2)) * q11EdgeS002G028082P08AtanH1) = N3.frac (-2117199874170210330810685264860578340408267079339989272008577456422186766263615930279286523130862110467692491147023107763) (((385 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((385 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt27 : (((385 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt28 : ((1 : Int) * ((385 * 2 ^ 400 : Nat) : Int) + (-2117199874170210330810685264860578340408267079339989272008577456422186766263615930279286523130862110467692491147023107763 : Int) * 1) * (((385 * 2 ^ 400 : Nat) : Int) : Int) = (992049003189289596686718195956298993276528463159911063167795274811727147710220244002134174489722202992355028718360761841997 : Int) * 1 * ((385 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS002G028082P08AtanDown ^ 2)) * q11EdgeS002G028082P08AtanH1)) = N3.frac (992049003189289596686718195956298993276528463159911063167795274811727147710220244002134174489722202992355028718360761841997) (((385 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((385 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt31 : (((385 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt32 : (992049003189289596686718195956298993276528463159911063167795274811727147710220244002134174489722202992355028718360761841997 : Int) * ((385 * 2 ^ 400 : Nat) : Int) = (992049003189289596686718195956298993276528463159911063167795274811727147710220244002134174489722202992355028718360761841997 : Int) * ((385 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS002G028082P08AtanDown ^ 2)) * q11EdgeS002G028082P08AtanH1)) = q11EdgeS002G028082P08AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G028082P08AtanDown ^ 2) 0 5 q11EdgeS002G028082P08AtanH1 q11EdgeS002G028082P08AtanH0 q11EdgeS002G028082P08AtanH1_exact hBridge33
theorem q11EdgeS002G028082P08AtanP0_exact : (q11EdgeS002G028082P08AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS002G028082P08AtanP0 := by
  have hBridge1 : q11EdgeS002G028082P08AtanP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS002G028082P08AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_cbd33eb5d935a789 : q11EdgeS002G028082P08AtanP1 = N3.frac (7753370565508782417009) (((1 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS002G028082P08AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G028082P08AtanP1_exact : (q11EdgeS002G028082P08AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS002G028082P08AtanP1 := by
  have hBridge1 : q11EdgeS002G028082P08AtanP1 = N3.frac (7753370565508782417009) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_cbd33eb5d935a789
  have hBridge2 : q11EdgeS002G028082P08AtanP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS002G028082P08AtanDown = N3.frac (-88053225753) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-88053225753 : Int) * (-88053225753 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (7753370565508782417009 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS002G028082P08AtanDown * q11EdgeS002G028082P08AtanDown) = N3.frac (7753370565508782417009) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G028082P08AtanDown ^ 2) = (q11EdgeS002G028082P08AtanDown * q11EdgeS002G028082P08AtanDown) := pow_two q11EdgeS002G028082P08AtanDown
  have hBridge10 : (q11EdgeS002G028082P08AtanDown ^ 2) = N3.frac (7753370565508782417009) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (7753370565508782417009 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (7753370565508782417009 : Int) * 1 * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G028082P08AtanP0 * (q11EdgeS002G028082P08AtanDown ^ 2)) = N3.frac (7753370565508782417009) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (7753370565508782417009 : Int) * ((1 * 2 ^ 80 : Nat) : Int) = (7753370565508782417009 : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G028082P08AtanP0 * (q11EdgeS002G028082P08AtanDown ^ 2)) = q11EdgeS002G028082P08AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G028082P08AtanDown ^ 2) 0 q11EdgeS002G028082P08AtanP0 q11EdgeS002G028082P08AtanP1 q11EdgeS002G028082P08AtanP0_exact hBridge19
private theorem root158SharedFracBridge_6f1be0d316b6edb8 : q11EdgeS002G028082P08AtanP2 = N3.frac (60114755126097976457313131428027519972506081) (((1 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS002G028082P08AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G028082P08AtanP2_exact : (q11EdgeS002G028082P08AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS002G028082P08AtanP2 := by
  have hBridge1 : q11EdgeS002G028082P08AtanP2 = N3.frac (60114755126097976457313131428027519972506081) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_6f1be0d316b6edb8
  have hBridge2 : q11EdgeS002G028082P08AtanP1 = N3.frac (7753370565508782417009) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_cbd33eb5d935a789
  have hBridge3 : q11EdgeS002G028082P08AtanDown = N3.frac (-88053225753) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-88053225753 : Int) * (-88053225753 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (7753370565508782417009 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS002G028082P08AtanDown * q11EdgeS002G028082P08AtanDown) = N3.frac (7753370565508782417009) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G028082P08AtanDown ^ 2) = (q11EdgeS002G028082P08AtanDown * q11EdgeS002G028082P08AtanDown) := pow_two q11EdgeS002G028082P08AtanDown
  have hBridge10 : (q11EdgeS002G028082P08AtanDown ^ 2) = N3.frac (7753370565508782417009) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (7753370565508782417009 : Int) * (7753370565508782417009 : Int) * (((1 * 2 ^ 160 : Nat) : Int) : Int) = (60114755126097976457313131428027519972506081 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G028082P08AtanP1 * (q11EdgeS002G028082P08AtanDown ^ 2)) = N3.frac (60114755126097976457313131428027519972506081) (((1 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (60114755126097976457313131428027519972506081 : Int) * ((1 * 2 ^ 160 : Nat) : Int) = (60114755126097976457313131428027519972506081 : Int) * ((1 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G028082P08AtanP1 * (q11EdgeS002G028082P08AtanDown ^ 2)) = q11EdgeS002G028082P08AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G028082P08AtanDown ^ 2) 1 q11EdgeS002G028082P08AtanP1 q11EdgeS002G028082P08AtanP2 q11EdgeS002G028082P08AtanP1_exact hBridge19
private theorem root158SharedFracBridge_90e32aea1f5b8fa4 : q11EdgeS002G028082P08AtanP3 = N3.frac (466091972947456244381154913238940743486684579045885430118130331729) (((1 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS002G028082P08AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G028082P08AtanP3_exact : (q11EdgeS002G028082P08AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS002G028082P08AtanP3 := by
  have hBridge1 : q11EdgeS002G028082P08AtanP3 = N3.frac (466091972947456244381154913238940743486684579045885430118130331729) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_90e32aea1f5b8fa4
  have hBridge2 : q11EdgeS002G028082P08AtanP2 = N3.frac (60114755126097976457313131428027519972506081) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_6f1be0d316b6edb8
  have hBridge3 : q11EdgeS002G028082P08AtanDown = N3.frac (-88053225753) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-88053225753 : Int) * (-88053225753 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (7753370565508782417009 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS002G028082P08AtanDown * q11EdgeS002G028082P08AtanDown) = N3.frac (7753370565508782417009) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G028082P08AtanDown ^ 2) = (q11EdgeS002G028082P08AtanDown * q11EdgeS002G028082P08AtanDown) := pow_two q11EdgeS002G028082P08AtanDown
  have hBridge10 : (q11EdgeS002G028082P08AtanDown ^ 2) = N3.frac (7753370565508782417009) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (60114755126097976457313131428027519972506081 : Int) * (7753370565508782417009 : Int) * (((1 * 2 ^ 240 : Nat) : Int) : Int) = (466091972947456244381154913238940743486684579045885430118130331729 : Int) * ((1 * 2 ^ 160 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G028082P08AtanP2 * (q11EdgeS002G028082P08AtanDown ^ 2)) = N3.frac (466091972947456244381154913238940743486684579045885430118130331729) (((1 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (466091972947456244381154913238940743486684579045885430118130331729 : Int) * ((1 * 2 ^ 240 : Nat) : Int) = (466091972947456244381154913238940743486684579045885430118130331729 : Int) * ((1 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G028082P08AtanP2 * (q11EdgeS002G028082P08AtanDown ^ 2)) = q11EdgeS002G028082P08AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G028082P08AtanDown ^ 2) 2 q11EdgeS002G028082P08AtanP2 q11EdgeS002G028082P08AtanP3 q11EdgeS002G028082P08AtanP2_exact hBridge19
private theorem root158SharedFracBridge_fc7ed9b8ce583af3 : q11EdgeS002G028082P08AtanP4 = N3.frac (3613783783870722937354993374786445744537439648823866732375249491113314071454155581978561) (((1 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS002G028082P08AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G028082P08AtanP4_exact : (q11EdgeS002G028082P08AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS002G028082P08AtanP4 := by
  have hBridge1 : q11EdgeS002G028082P08AtanP4 = N3.frac (3613783783870722937354993374786445744537439648823866732375249491113314071454155581978561) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_fc7ed9b8ce583af3
  have hBridge2 : q11EdgeS002G028082P08AtanP3 = N3.frac (466091972947456244381154913238940743486684579045885430118130331729) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_90e32aea1f5b8fa4
  have hBridge3 : q11EdgeS002G028082P08AtanDown = N3.frac (-88053225753) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-88053225753 : Int) * (-88053225753 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (7753370565508782417009 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS002G028082P08AtanDown * q11EdgeS002G028082P08AtanDown) = N3.frac (7753370565508782417009) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G028082P08AtanDown ^ 2) = (q11EdgeS002G028082P08AtanDown * q11EdgeS002G028082P08AtanDown) := pow_two q11EdgeS002G028082P08AtanDown
  have hBridge10 : (q11EdgeS002G028082P08AtanDown ^ 2) = N3.frac (7753370565508782417009) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (466091972947456244381154913238940743486684579045885430118130331729 : Int) * (7753370565508782417009 : Int) * (((1 * 2 ^ 320 : Nat) : Int) : Int) = (3613783783870722937354993374786445744537439648823866732375249491113314071454155581978561 : Int) * ((1 * 2 ^ 240 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G028082P08AtanP3 * (q11EdgeS002G028082P08AtanDown ^ 2)) = N3.frac (3613783783870722937354993374786445744537439648823866732375249491113314071454155581978561) (((1 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (3613783783870722937354993374786445744537439648823866732375249491113314071454155581978561 : Int) * ((1 * 2 ^ 320 : Nat) : Int) = (3613783783870722937354993374786445744537439648823866732375249491113314071454155581978561 : Int) * ((1 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G028082P08AtanP3 * (q11EdgeS002G028082P08AtanDown ^ 2)) = q11EdgeS002G028082P08AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G028082P08AtanDown ^ 2) 3 q11EdgeS002G028082P08AtanP3 q11EdgeS002G028082P08AtanP4 q11EdgeS002G028082P08AtanP3_exact hBridge19
private theorem root158SharedFracBridge_d8fb1a9554fdb9ca : q11EdgeS002G028082P08AtanP5 = N3.frac (28019004819976214635864220673498891219345123778773106295502067019152384788870985835817595126793146307999744049) (((1 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS002G028082P08AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G028082P08AtanP5_exact : (q11EdgeS002G028082P08AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS002G028082P08AtanP5 := by
  have hBridge1 : q11EdgeS002G028082P08AtanP5 = N3.frac (28019004819976214635864220673498891219345123778773106295502067019152384788870985835817595126793146307999744049) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_d8fb1a9554fdb9ca
  have hBridge2 : q11EdgeS002G028082P08AtanP4 = N3.frac (3613783783870722937354993374786445744537439648823866732375249491113314071454155581978561) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_fc7ed9b8ce583af3
  have hBridge3 : q11EdgeS002G028082P08AtanDown = N3.frac (-88053225753) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-88053225753 : Int) * (-88053225753 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (7753370565508782417009 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS002G028082P08AtanDown * q11EdgeS002G028082P08AtanDown) = N3.frac (7753370565508782417009) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G028082P08AtanDown ^ 2) = (q11EdgeS002G028082P08AtanDown * q11EdgeS002G028082P08AtanDown) := pow_two q11EdgeS002G028082P08AtanDown
  have hBridge10 : (q11EdgeS002G028082P08AtanDown ^ 2) = N3.frac (7753370565508782417009) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (3613783783870722937354993374786445744537439648823866732375249491113314071454155581978561 : Int) * (7753370565508782417009 : Int) * (((1 * 2 ^ 400 : Nat) : Int) : Int) = (28019004819976214635864220673498891219345123778773106295502067019152384788870985835817595126793146307999744049 : Int) * ((1 * 2 ^ 320 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G028082P08AtanP4 * (q11EdgeS002G028082P08AtanDown ^ 2)) = N3.frac (28019004819976214635864220673498891219345123778773106295502067019152384788870985835817595126793146307999744049) (((1 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (28019004819976214635864220673498891219345123778773106295502067019152384788870985835817595126793146307999744049 : Int) * ((1 * 2 ^ 400 : Nat) : Int) = (28019004819976214635864220673498891219345123778773106295502067019152384788870985835817595126793146307999744049 : Int) * ((1 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G028082P08AtanP4 * (q11EdgeS002G028082P08AtanDown ^ 2)) = q11EdgeS002G028082P08AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G028082P08AtanDown ^ 2) 4 q11EdgeS002G028082P08AtanP4 q11EdgeS002G028082P08AtanP5 q11EdgeS002G028082P08AtanP4_exact hBridge19
private theorem root158SharedFracBridge_d45b8a69a7950216 : q11EdgeS002G028082P08AtanP6 = N3.frac (217241727246052283552326161314896337750014352990080953419464378752585807314745895389328251102985303520443236330810392214403584129441) (((1 * 2 ^ 480 : Nat) : Int)) := by simp only [q11EdgeS002G028082P08AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G028082P08AtanP6_exact : (q11EdgeS002G028082P08AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS002G028082P08AtanP6 := by
  have hBridge1 : q11EdgeS002G028082P08AtanP6 = N3.frac (217241727246052283552326161314896337750014352990080953419464378752585807314745895389328251102985303520443236330810392214403584129441) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_d45b8a69a7950216
  have hBridge2 : q11EdgeS002G028082P08AtanP5 = N3.frac (28019004819976214635864220673498891219345123778773106295502067019152384788870985835817595126793146307999744049) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_d8fb1a9554fdb9ca
  have hBridge3 : q11EdgeS002G028082P08AtanDown = N3.frac (-88053225753) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-88053225753 : Int) * (-88053225753 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (7753370565508782417009 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS002G028082P08AtanDown * q11EdgeS002G028082P08AtanDown) = N3.frac (7753370565508782417009) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G028082P08AtanDown ^ 2) = (q11EdgeS002G028082P08AtanDown * q11EdgeS002G028082P08AtanDown) := pow_two q11EdgeS002G028082P08AtanDown
  have hBridge10 : (q11EdgeS002G028082P08AtanDown ^ 2) = N3.frac (7753370565508782417009) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (28019004819976214635864220673498891219345123778773106295502067019152384788870985835817595126793146307999744049 : Int) * (7753370565508782417009 : Int) * (((1 * 2 ^ 480 : Nat) : Int) : Int) = (217241727246052283552326161314896337750014352990080953419464378752585807314745895389328251102985303520443236330810392214403584129441 : Int) * ((1 * 2 ^ 400 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G028082P08AtanP5 * (q11EdgeS002G028082P08AtanDown ^ 2)) = N3.frac (217241727246052283552326161314896337750014352990080953419464378752585807314745895389328251102985303520443236330810392214403584129441) (((1 * 2 ^ 480 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (217241727246052283552326161314896337750014352990080953419464378752585807314745895389328251102985303520443236330810392214403584129441 : Int) * ((1 * 2 ^ 480 : Nat) : Int) = (217241727246052283552326161314896337750014352990080953419464378752585807314745895389328251102985303520443236330810392214403584129441 : Int) * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G028082P08AtanP5 * (q11EdgeS002G028082P08AtanDown ^ 2)) = q11EdgeS002G028082P08AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G028082P08AtanDown ^ 2) 5 q11EdgeS002G028082P08AtanP5 q11EdgeS002G028082P08AtanP6 q11EdgeS002G028082P08AtanP5_exact hBridge19
def q11EdgeS002G028082P08AtanSeries : QI := ⟨((-1372844667334915409687358982634632104776723381806571922863800821875459282524962817562787738500751658232287998920303653831742728319237572755446043900891778035513 : Rat) / (5005 * 2 ^ 520)), ((-1372844667319276328990191271931186921550520262130136924048337465377263085969867916642334339981179065271867749890787712394746858911927433755845072495746841268423 : Rat) / (5005 * 2 ^ 520))⟩
def q11EdgeS002G028082P08AtanShifted : QI := ⟨((270431712969463105228565581821694077009493229293678514153894720774538813749389287635518730298923275985581463481961842986780578560398904986287402025725809575611355481721458711 : Rat) / (477313995361328125 * 2 ^ 520)), ((270431712970954564191151605437759949664378286092216471523498533962654261759749451375073807103320655050264773039974473591015010537272732033070540964160745962613531100045455337 : Rat) / (477313995361328125 * 2 ^ 520))⟩
def q11EdgeS002G028082P08AtanPositive : QI := ⟨((2303054173524656205805844908769506545550003137677997590464032835667636533149661843359215742641111272892699318737564759121232680069364167456607655922352025608884793314637434903 : Rat) / (477313995361328125 * 2 ^ 520)), ((2303054173526147664776622592381832513234596201692846614712058795575974750795703943747431394271011350030978011701622964878737205973267213581091361045293040192002923573253844969 : Rat) / (477313995361328125 * 2 ^ 520))⟩
def q11EdgeS002G028082P08AtanValue : QI := ⟨((193202205379 : Rat) / 137438953472), ((772808821517 : Rat) / 549755813888)⟩
private theorem root158SharedFracBridge_c52fa8dc668a69b2 : q11EdgeS002G028082P08AtanSeries.lo = N3.frac (-1372844667334915409687358982634632104776723381806571922863800821875459282524962817562787738500751658232287998920303653831742728319237572755446043900891778035513) (((5005 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS002G028082P08AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_a22deaaaedbdb47d : q11EdgeS002G028082P08AtanSeries.hi = N3.frac (-1372844667319276328990191271931186921550520262130136924048337465377263085969867916642334339981179065271867749890787712394746858911927433755845072495746841268423) (((5005 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS002G028082P08AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G028082P08AtanSeries_exact : atser q11EdgeS002G028082P08AtanRatio = q11EdgeS002G028082P08AtanSeries := by
  refine q11Atser082_exact q11EdgeS002G028082P08AtanRatio q11EdgeS002G028082P08AtanDown q11EdgeS002G028082P08AtanUp q11EdgeS002G028082P08AtanH0 q11EdgeS002G028082P08AtanP6 q11EdgeS002G028082P08AtanSeries
    q11EdgeS002G028082P08AtanDown_exact q11EdgeS002G028082P08AtanUp_exact q11EdgeS002G028082P08AtanH0_exact q11EdgeS002G028082P08AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G028082P08AtanDown = N3.frac (-88053225753) (1099511627776) := rfl
  have hBridge5 : q11EdgeS002G028082P08AtanUp = N3.frac (-11006653219) (137438953472) := rfl
  have hBridge6 : q11EdgeS002G028082P08AtanH0 = N3.frac (992049003189289596686718195956298993276528463159911063167795274811727147710220244002134174489722202992355028718360761841997) (((385 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_02f67c0e14eb257f
  have hBridge7 : q11EdgeS002G028082P08AtanP6 = N3.frac (217241727246052283552326161314896337750014352990080953419464378752585807314745895389328251102985303520443236330810392214403584129441) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_d45b8a69a7950216
  have hInt8 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : (-88053225753 : Int) * 1 < (0 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 88053225752 rfl
  have hBridge11 : q11EdgeS002G028082P08AtanDown < (0 : Rat) := by simpa only [hBridge4, hBridge1] using N3.lt hInt8 hInt9 hInt10
  have hInt12 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((385 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt14 : (((385 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt15 : (-88053225753 : Int) * (992049003189289596686718195956298993276528463159911063167795274811727147710220244002134174489722202992355028718360761841997 : Int) * (((385 * 2 ^ 440 : Nat) : Int) : Int) = (-87353114835865133848749918125232886977344789922749792584516120652283685109166800170470664680139802718342329476862618418570429957348741 : Int) * 1099511627776 * ((385 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS002G028082P08AtanDown * q11EdgeS002G028082P08AtanH0) = N3.frac (-87353114835865133848749918125232886977344789922749792584516120652283685109166800170470664680139802718342329476862618418570429957348741) (((385 * 2 ^ 440 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (-q11EdgeS002G028082P08AtanDown) = N3.frac (88053225753) (1099511627776) := (congrArg (fun a : Rat => -a) hBridge4).trans (N3.neg (-88053225753) (1099511627776))
  have hInt18 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (88053225753 : Int) * (217241727246052283552326161314896337750014352990080953419464378752585807314745895389328251102985303520443236330810392214403584129441 : Int) * (((1 * 2 ^ 520 : Nat) : Int) : Int) = (19128834852168292701674144270548462549694949902825828761189574246643334623989079052546642321391836183126813939258778855093352371601996346694073 : Int) * 1099511627776 * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge22 : ((-q11EdgeS002G028082P08AtanDown) * q11EdgeS002G028082P08AtanP6) = N3.frac (19128834852168292701674144270548462549694949902825828761189574246643334623989079052546642321391836183126813939258778855093352371601996346694073) (((1 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hBridge23 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt24 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt27 : (13 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (19128834852168292701674144270548462549694949902825828761189574246643334623989079052546642321391836183126813939258778855093352371601996346694073 : Int) * 1 * (((13 * 2 ^ 520 : Nat) : Int) : Int) = (19128834852168292701674144270548462549694949902825828761189574246643334623989079052546642321391836183126813939258778855093352371601996346694073 : Int) * ((1 * 2 ^ 520 : Nat) : Int) * (13 : Int) := rfl
  have hBridge29 : (((-q11EdgeS002G028082P08AtanDown) * q11EdgeS002G028082P08AtanP6) / (13 : Rat)) = N3.frac (19128834852168292701674144270548462549694949902825828761189574246643334623989079052546642321391836183126813939258778855093352371601996346694073) (((13 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge22 hBridge23).trans (N3.div hInt24 hInt27 hInt25 hInt26 hInt28)
  have hInt30 : (((385 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt31 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt32 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt33 : ((-87353114835865133848749918125232886977344789922749792584516120652283685109166800170470664680139802718342329476862618418570429957348741 : Int) * ((13 * 2 ^ 520 : Nat) : Int) - (19128834852168292701674144270548462549694949902825828761189574246643334623989079052546642321391836183126813939258778855093352371601996346694073 : Int) * ((385 * 2 ^ 440 : Nat) : Int)) * (((5005 * 2 ^ 520 : Nat) : Int) : Int) = (-1372844667334915409687358982634632104776723381806571922863800821875459282524962817562787738500751658232287998920303653831742728319237572755446043900891778035513 : Int) * ((385 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge34 : ((q11EdgeS002G028082P08AtanDown * q11EdgeS002G028082P08AtanH0) - (((-q11EdgeS002G028082P08AtanDown) * q11EdgeS002G028082P08AtanP6) / (13 : Rat))) = N3.frac (-1372844667334915409687358982634632104776723381806571922863800821875459282524962817562787738500751658232287998920303653831742728319237572755446043900891778035513) (((5005 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge29).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (((385 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt36 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt37 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt38 : ((-87353114835865133848749918125232886977344789922749792584516120652283685109166800170470664680139802718342329476862618418570429957348741 : Int) * ((13 * 2 ^ 520 : Nat) : Int) + (19128834852168292701674144270548462549694949902825828761189574246643334623989079052546642321391836183126813939258778855093352371601996346694073 : Int) * ((385 * 2 ^ 440 : Nat) : Int)) * (((5005 * 2 ^ 520 : Nat) : Int) : Int) = (-1372844667334900680484522813049251815685635059490408657752375645987313166552792902195127266909881197317700527206442646185009499059519150874119910363704823599303 : Int) * ((385 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge39 : ((q11EdgeS002G028082P08AtanDown * q11EdgeS002G028082P08AtanH0) + (((-q11EdgeS002G028082P08AtanDown) * q11EdgeS002G028082P08AtanP6) / (13 : Rat))) = N3.frac (-1372844667334900680484522813049251815685635059490408657752375645987313166552792902195127266909881197317700527206442646185009499059519150874119910363704823599303) (((5005 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge29).trans (N3.add hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt43 : ((-11006653219 : Int) * 1099511627776 - (-88053225753 : Int) * 137438953472) * (1099511627776 : Int) = (1 : Int) * 137438953472 * 1099511627776 := rfl
  have hBridge44 : (q11EdgeS002G028082P08AtanUp - q11EdgeS002G028082P08AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt46 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt48 : ((-1372844667334900680484522813049251815685635059490408657752375645987313166552792902195127266909881197317700527206442646185009499059519150874119910363704823599303 : Int) * 1099511627776 + (1 : Int) * ((5005 * 2 ^ 520 : Nat) : Int)) * (((5005 * 2 ^ 520 : Nat) : Int) : Int) = (-1372844667319276328990191271931186921550520262130136924048337465377263085969867916642334339981179065271867749890787712394746858911927433755845072495746841268423 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) * 1099511627776 := rfl
  have hBridge49 : (((q11EdgeS002G028082P08AtanDown * q11EdgeS002G028082P08AtanH0) + (((-q11EdgeS002G028082P08AtanDown) * q11EdgeS002G028082P08AtanP6) / (13 : Rat))) + (q11EdgeS002G028082P08AtanUp - q11EdgeS002G028082P08AtanDown)) = N3.frac (-1372844667319276328990191271931186921550520262130136924048337465377263085969867916642334339981179065271867749890787712394746858911927433755845072495746841268423) (((5005 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge39 hBridge44).trans (N3.add hInt45 hInt46 hInt47 hInt48)
  have hInt50 : (2 : Nat) * 6 + 1 = 13 := rfl
  have hBridge51 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt50
  have hBridge52 : q11EdgeS002G028082P08AtanSeries.lo = N3.frac (-1372844667334915409687358982634632104776723381806571922863800821875459282524962817562787738500751658232287998920303653831742728319237572755446043900891778035513) (((5005 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_c52fa8dc668a69b2
  have hBridge53 : q11EdgeS002G028082P08AtanSeries.hi = N3.frac (-1372844667319276328990191271931186921550520262130136924048337465377263085969867916642334339981179065271867749890787712394746858911927433755845072495746841268423) (((5005 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_a22deaaaedbdb47d
  have hInt54 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt55 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt56 : (-1372844667334915409687358982634632104776723381806571922863800821875459282524962817562787738500751658232287998920303653831742728319237572755446043900891778035513 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) = (-1372844667334915409687358982634632104776723381806571922863800821875459282524962817562787738500751658232287998920303653831742728319237572755446043900891778035513 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge57 : ((q11EdgeS002G028082P08AtanDown * q11EdgeS002G028082P08AtanH0) - (((-q11EdgeS002G028082P08AtanDown) * q11EdgeS002G028082P08AtanP6) / (13 : Rat))) = q11EdgeS002G028082P08AtanSeries.lo := by simpa only [hBridge34, hBridge52] using N3.eq hInt54 hInt55 hInt56
  have hInt58 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt59 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt60 : (-1372844667319276328990191271931186921550520262130136924048337465377263085969867916642334339981179065271867749890787712394746858911927433755845072495746841268423 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) = (-1372844667319276328990191271931186921550520262130136924048337465377263085969867916642334339981179065271867749890787712394746858911927433755845072495746841268423 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge61 : (((q11EdgeS002G028082P08AtanDown * q11EdgeS002G028082P08AtanH0) + (((-q11EdgeS002G028082P08AtanDown) * q11EdgeS002G028082P08AtanP6) / (13 : Rat))) + (q11EdgeS002G028082P08AtanUp - q11EdgeS002G028082P08AtanDown)) = q11EdgeS002G028082P08AtanSeries.hi := by simpa only [hBridge49, hBridge53] using N3.eq hInt58 hInt59 hInt60
  simp only [q11QIFields082, q11AtserFinish082, abs_of_neg hBridge11, nAtan, hBridge51]
  exact ⟨hBridge57, hBridge61⟩
private theorem root158SharedFracBridge_8bfb02e919e202e3 : q11EdgeS002G028082P08AtanShifted.lo = N3.frac (270431712969463105228565581821694077009493229293678514153894720774538813749389287635518730298923275985581463481961842986780578560398904986287402025725809575611355481721458711) (((477313995361328125 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS002G028082P08AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_01f1c7c8481afec9 : q11EdgeS002G028082P08AtanShifted.hi = N3.frac (270431712970954564191151605437759949664378286092216471523498533962654261759749451375073807103320655050264773039974473591015010537272732033070540964160745962613531100045455337) (((477313995361328125 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS002G028082P08AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G028082P08AtanShifted_exact : atanS q11EdgeS002G028082P08AtanReduced = q11EdgeS002G028082P08AtanShifted := by
  refine q11AtanS082_exact q11EdgeS002G028082P08AtanReduced q11EdgeS002G028082P08AtanRatio q11EdgeS002G028082P08AtanIndex q11EdgeS002G028082P08AtanSeries q11EdgeS002G028082P08AtanShifted
    q11EdgeS002G028082P08AtanIndex_exact q11EdgeS002G028082P08AtanRatio_exact q11EdgeS002G028082P08AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt4 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge5 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt4
  have hBridge6 : (atTab 1).lo = N3.frac (244978663126864154172) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge7 : (atTab 1).hi = N3.frac (244978663126864154174) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge8 : q11EdgeS002G028082P08AtanSeries.lo = N3.frac (-1372844667334915409687358982634632104776723381806571922863800821875459282524962817562787738500751658232287998920303653831742728319237572755446043900891778035513) (((5005 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_c52fa8dc668a69b2
  have hBridge9 : q11EdgeS002G028082P08AtanSeries.hi = N3.frac (-1372844667319276328990191271931186921550520262130136924048337465377263085969867916642334339981179065271867749890787712394746858911927433755845072495746841268423) (((5005 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_a22deaaaedbdb47d
  have hInt10 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt12 : (((477313995361328125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt13 : ((244978663126864154172 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) + (-1372844667334915409687358982634632104776723381806571922863800821875459282524962817562787738500751658232287998920303653831742728319237572755446043900891778035513 : Int) * 1000000000000000000000) * (((477313995361328125 * 2 ^ 520 : Nat) : Int) : Int) = (270431712969463105228565581821694077009493229293678514153894720774538813749389287635518730298923275985581463481961842986780578560398904986287402025725809575611355481721458711 : Int) * 1000000000000000000000 * ((5005 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge14 : ((atTab 1).lo + q11EdgeS002G028082P08AtanSeries.lo) = N3.frac (270431712969463105228565581821694077009493229293678514153894720774538813749389287635518730298923275985581463481961842986780578560398904986287402025725809575611355481721458711) (((477313995361328125 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge6 hBridge8).trans (N3.add hInt10 hInt11 hInt12 hInt13)
  have hInt15 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt17 : (((477313995361328125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt18 : ((244978663126864154174 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) + (-1372844667319276328990191271931186921550520262130136924048337465377263085969867916642334339981179065271867749890787712394746858911927433755845072495746841268423 : Int) * 1000000000000000000000) * (((477313995361328125 * 2 ^ 520 : Nat) : Int) : Int) = (270431712970954564191151605437759949664378286092216471523498533962654261759749451375073807103320655050264773039974473591015010537272732033070540964160745962613531100045455337 : Int) * 1000000000000000000000 * ((5005 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge19 : ((atTab 1).hi + q11EdgeS002G028082P08AtanSeries.hi) = N3.frac (270431712970954564191151605437759949664378286092216471523498533962654261759749451375073807103320655050264773039974473591015010537272732033070540964160745962613531100045455337) (((477313995361328125 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge7 hBridge9).trans (N3.add hInt15 hInt16 hInt17 hInt18)
  have hBridge20 : q11EdgeS002G028082P08AtanShifted.lo = N3.frac (270431712969463105228565581821694077009493229293678514153894720774538813749389287635518730298923275985581463481961842986780578560398904986287402025725809575611355481721458711) (((477313995361328125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_8bfb02e919e202e3
  have hBridge21 : q11EdgeS002G028082P08AtanShifted.hi = N3.frac (270431712970954564191151605437759949664378286092216471523498533962654261759749451375073807103320655050264773039974473591015010537272732033070540964160745962613531100045455337) (((477313995361328125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_01f1c7c8481afec9
  have hInt22 : (((477313995361328125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt23 : (((477313995361328125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt24 : (270431712969463105228565581821694077009493229293678514153894720774538813749389287635518730298923275985581463481961842986780578560398904986287402025725809575611355481721458711 : Int) * ((477313995361328125 * 2 ^ 520 : Nat) : Int) = (270431712969463105228565581821694077009493229293678514153894720774538813749389287635518730298923275985581463481961842986780578560398904986287402025725809575611355481721458711 : Int) * ((477313995361328125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge25 : ((atTab 1).lo + q11EdgeS002G028082P08AtanSeries.lo) = q11EdgeS002G028082P08AtanShifted.lo := by simpa only [hBridge14, hBridge20] using N3.eq hInt22 hInt23 hInt24
  have hInt26 : (((477313995361328125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt27 : (((477313995361328125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt28 : (270431712970954564191151605437759949664378286092216471523498533962654261759749451375073807103320655050264773039974473591015010537272732033070540964160745962613531100045455337 : Int) * ((477313995361328125 * 2 ^ 520 : Nat) : Int) = (270431712970954564191151605437759949664378286092216471523498533962654261759749451375073807103320655050264773039974473591015010537272732033070540964160745962613531100045455337 : Int) * ((477313995361328125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge29 : ((atTab 1).hi + q11EdgeS002G028082P08AtanSeries.hi) = q11EdgeS002G028082P08AtanShifted.hi := by simpa only [hBridge19, hBridge21] using N3.eq hInt26 hInt27 hInt28
  simp only [q11QIFields082, q11EdgeS002G028082P08AtanIndex, add]
  exact ⟨hBridge25, hBridge29⟩
private theorem root158SharedFracBridge_c0f4e6901e4c0669 : q11EdgeS002G028082P08AtanPositive.lo = N3.frac (2303054173524656205805844908769506545550003137677997590464032835667636533149661843359215742641111272892699318737564759121232680069364167456607655922352025608884793314637434903) (((477313995361328125 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS002G028082P08AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_6763fc820d0016b6 : q11EdgeS002G028082P08AtanPositive.hi = N3.frac (2303054173526147664776622592381832513234596201692846614712058795575974750795703943747431394271011350030978011701622964878737205973267213581091361045293040192002923573253844969) (((477313995361328125 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS002G028082P08AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G028082P08AtanPositive_exact : atanP q11EdgeS002G028082P08AtanMagnitude = q11EdgeS002G028082P08AtanPositive := by
  refine q11AtanP082_exact q11EdgeS002G028082P08AtanMagnitude q11EdgeS002G028082P08AtanReduced q11EdgeS002G028082P08AtanShifted q11EdgeS002G028082P08AtanPositive
    q11EdgeS002G028082P08AtanReduced_exact q11EdgeS002G028082P08AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G028082P08AtanMagnitude = N3.frac (89582674469337743231) (14922766393750000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (14922766393750000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 14922766393749999999 rfl
  have hInt7 : (1 : Int) * 14922766393750000000 < (89582674469337743231 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 74659908075587743230 rfl
  have hBridge8 : (1 : Rat) < q11EdgeS002G028082P08AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS002G028082P08AtanShifted.lo = N3.frac (270431712969463105228565581821694077009493229293678514153894720774538813749389287635518730298923275985581463481961842986780578560398904986287402025725809575611355481721458711) (((477313995361328125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_8bfb02e919e202e3
  have hBridge24 : q11EdgeS002G028082P08AtanShifted.hi = N3.frac (270431712970954564191151605437759949664378286092216471523498533962654261759749451375073807103320655050264773039974473591015010537272732033070540964160745962613531100045455337) (((477313995361328125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_01f1c7c8481afec9
  have hInt25 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (((477313995361328125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt32 : (((477313995361328125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt33 : ((157079632679489661923 : Int) * ((477313995361328125 * 2 ^ 520 : Nat) : Int) - (270431712970954564191151605437759949664378286092216471523498533962654261759749451375073807103320655050264773039974473591015010537272732033070540964160745962613531100045455337 : Int) * 100000000000000000000) * (((477313995361328125 * 2 ^ 520 : Nat) : Int) : Int) = (2303054173524656205805844908769506545550003137677997590464032835667636533149661843359215742641111272892699318737564759121232680069364167456607655922352025608884793314637434903 : Int) * 100000000000000000000 * ((477313995361328125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS002G028082P08AtanShifted.hi) = N3.frac (2303054173524656205805844908769506545550003137677997590464032835667636533149661843359215742641111272892699318737564759121232680069364167456607655922352025608884793314637434903) (((477313995361328125 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (((477313995361328125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt42 : (((477313995361328125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt43 : ((314159265358979323847 : Int) * ((477313995361328125 * 2 ^ 520 : Nat) : Int) - (270431712969463105228565581821694077009493229293678514153894720774538813749389287635518730298923275985581463481961842986780578560398904986287402025725809575611355481721458711 : Int) * 200000000000000000000) * (((477313995361328125 * 2 ^ 520 : Nat) : Int) : Int) = (2303054173526147664776622592381832513234596201692846614712058795575974750795703943747431394271011350030978011701622964878737205973267213581091361045293040192002923573253844969 : Int) * 200000000000000000000 * ((477313995361328125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS002G028082P08AtanShifted.lo) = N3.frac (2303054173526147664776622592381832513234596201692846614712058795575974750795703943747431394271011350030978011701622964878737205973267213581091361045293040192002923573253844969) (((477313995361328125 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS002G028082P08AtanPositive.lo = N3.frac (2303054173524656205805844908769506545550003137677997590464032835667636533149661843359215742641111272892699318737564759121232680069364167456607655922352025608884793314637434903) (((477313995361328125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_c0f4e6901e4c0669
  have hBridge46 : q11EdgeS002G028082P08AtanPositive.hi = N3.frac (2303054173526147664776622592381832513234596201692846614712058795575974750795703943747431394271011350030978011701622964878737205973267213581091361045293040192002923573253844969) (((477313995361328125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_6763fc820d0016b6
  have hInt47 : (((477313995361328125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt48 : (((477313995361328125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt49 : (2303054173524656205805844908769506545550003137677997590464032835667636533149661843359215742641111272892699318737564759121232680069364167456607655922352025608884793314637434903 : Int) * ((477313995361328125 * 2 ^ 520 : Nat) : Int) = (2303054173524656205805844908769506545550003137677997590464032835667636533149661843359215742641111272892699318737564759121232680069364167456607655922352025608884793314637434903 : Int) * ((477313995361328125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS002G028082P08AtanShifted.hi) = q11EdgeS002G028082P08AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((477313995361328125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt52 : (((477313995361328125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt53 : (2303054173526147664776622592381832513234596201692846614712058795575974750795703943747431394271011350030978011701622964878737205973267213581091361045293040192002923573253844969 : Int) * ((477313995361328125 * 2 ^ 520 : Nat) : Int) = (2303054173526147664776622592381832513234596201692846614712058795575974750795703943747431394271011350030978011701622964878737205973267213581091361045293040192002923573253844969 : Int) * ((477313995361328125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS002G028082P08AtanShifted.lo) = q11EdgeS002G028082P08AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS002G028082P08AtanValue_exact : atanI q11EdgeS002G028082P08AtanArgument = q11EdgeS002G028082P08AtanValue := by
  refine q11AtanI082_exact q11EdgeS002G028082P08AtanArgument q11EdgeS002G028082P08AtanMagnitude q11EdgeS002G028082P08AtanPositive q11EdgeS002G028082P08AtanValue
    q11EdgeS002G028082P08AtanMagnitude_exact q11EdgeS002G028082P08AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G028082P08AtanArgument = N3.frac (89582674469337743231) (14922766393750000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (14922766393750000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 14922766393749999999 rfl
  have hInt7 : (0 : Int) * 14922766393750000000 ≤ (89582674469337743231 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 89582674469337743231 rfl
  have hBridge8 : (0 : Rat) ≤ q11EdgeS002G028082P08AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS002G028082P08AtanPositive.lo = N3.frac (2303054173524656205805844908769506545550003137677997590464032835667636533149661843359215742641111272892699318737564759121232680069364167456607655922352025608884793314637434903) (((477313995361328125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_c0f4e6901e4c0669
  have hBridge10 : q11EdgeS002G028082P08AtanPositive.hi = N3.frac (2303054173526147664776622592381832513234596201692846614712058795575974750795703943747431394271011350030978011701622964878737205973267213581091361045293040192002923573253844969) (((477313995361328125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_6763fc820d0016b6
  have hInt11 : 0 < ((477313995361328125 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 477313995361328125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt12 : (1545617643032 : Int) * ((477313995361328125 * 2 ^ 520 : Nat) : Int) ≤ (2303054173524656205805844908769506545550003137677997590464032835667636533149661843359215742641111272892699318737564759121232680069364167456607655922352025608884793314637434903 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 595105185638970885690644217138616546161300774952108542456407970959101402403362264387731441766227574034367925376292117072464637816115990292314258979926609430328577462766665728 rfl
  have hInt13 : (2303054173524656205805844908769506545550003137677997590464032835667636533149661843359215742641111272892699318737564759121232680069364167456607655922352025608884793314637434903 : Int) * 1099511627776 < ((1545617643032 : Int)+1) * ((477313995361328125 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 1043226813613048120250957226123596829523128569092445384679979358773013562697177350331345239442887456619650860029551698467648599085099648930876669078556078569671422537233334271 rfl
  have hBridge14 : (rdn q11EdgeS002G028082P08AtanPositive.lo) = N3.frac (1545617643032) 1099511627776 := root129_rdn_cert (1545617643032 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((477313995361328125 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 477313995361328125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt16 : ((1545617643034 : Int)-1) * ((477313995361328125 * 2 ^ 520 : Nat) : Int) < (2303054173526147664776622592381832513234596201692846614712058795575974750795703943747431394271011350030978011701622964878737205973267213581091361045293040192002923573253844969 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 596649667107840404952287240277696741602891916739872148841890080377303238975815301380636087093882083029705215214184705819947396930787298381588475638613371779257458715938258943 rfl
  have hInt17 : (2303054173526147664776622592381832513234596201692846614712058795575974750795703943747431394271011350030978011701622964878737205973267213581091361045293040192002923573253844969 : Int) * 1099511627776 ≤ (1545617643034 : Int) * ((477313995361328125 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 1041682332144178600989314202984516634081537427304681778294497249354811726124724313338440594115232947624313570191659109720165839970428340841602452419869316220742541284061741056 rfl
  have hBridge18 : (rup q11EdgeS002G028082P08AtanPositive.hi) = N3.frac (1545617643034) 1099511627776 := root129_rup_cert (1545617643034 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS002G028082P08AtanValue.lo = N3.frac (193202205379) (137438953472) := rfl
  have hBridge20 : q11EdgeS002G028082P08AtanValue.hi = N3.frac (772808821517) (549755813888) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1545617643032 : Int) * 137438953472 = (193202205379 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn q11EdgeS002G028082P08AtanPositive.lo) = q11EdgeS002G028082P08AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1545617643034 : Int) * 549755813888 = (772808821517 : Int) * 1099511627776 := rfl
  have hBridge28 : (rup q11EdgeS002G028082P08AtanPositive.hi) = q11EdgeS002G028082P08AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS002G028082P08 : EV := ⟨⟨((-389531156889 : Rat) / 549755813888), ((-779062313749 : Rat) / 1099511627776)⟩, ⟨((315788749857 : Rat) / 2199023255552), ((19736796869 : Rat) / 137438953472)⟩, ⟨((193202205379 : Rat) / 137438953472), ((772808821517 : Rat) / 549755813888)⟩⟩
theorem q11EdgeS002G028082P08AtU_exact : edge q11EdgeS002G028082P08U q11EdgeS002G028082Y = q11EdgeS002G028082P08 := by
  refine q11Edge082_exact q11EdgeS002G028082P08U q11EdgeS002G028082Y q11EdgeS002G028082P08LogArgument q11EdgeS002G028082P08AtanArgument q11EdgeS002G028082P08LogValue q11EdgeS002G028082P08AtanValue q11EdgeS002G028082P08
    q11EdgeS002G028082P08LogArgument_exact q11EdgeS002G028082P08AtanArgument_exact q11EdgeS002G028082P08LogValue_exact q11EdgeS002G028082P08AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G028082P08U = N3.frac (89582674469337743231) (78668547729368845000) := rfl
  have hBridge5 : q11EdgeS002G028082Y = N3.frac (2984553278750000) (15733709545873769) := rfl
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
  have hInt17 : 0 < (78668547729368845000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 78668547729368844999 rfl
  have hInt18 : (0 : Int) * 78668547729368845000 ≤ (89582674469337743231 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 89582674469337743231 rfl
  have hBridge19 : (0 : Rat) ≤ q11EdgeS002G028082P08U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt21 : 0 < (15733709545873769 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 15733709545873768 rfl
  have hInt22 : (0 : Int) * 15733709545873769 ≤ (2984553278750000 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2984553278750000 rfl
  have hBridge23 : (0 : Rat) ≤ q11EdgeS002G028082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS002G028082P08LogValue.lo = N3.frac (315788749857) (1099511627776) := rfl
  have hBridge25 : q11EdgeS002G028082P08LogValue.hi = N3.frac (19736796869) (68719476736) := rfl
  have hInt26 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) * (315788749857 : Int) * (2199023255552 : Int) = (315788749857 : Int) * 2 * 1099511627776 := rfl
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS002G028082P08LogValue.lo) = N3.frac (315788749857) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1 : Int) * (19736796869 : Int) * (137438953472 : Int) = (19736796869 : Int) * 2 * 68719476736 := rfl
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS002G028082P08LogValue.hi) = N3.frac (19736796869) (137438953472) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS002G028082P08AtanValue.lo = N3.frac (193202205379) (137438953472) := rfl
  have hBridge37 : q11EdgeS002G028082P08AtanValue.hi = N3.frac (772808821517) (549755813888) := rfl
  have hInt38 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : ((315788749857 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (-1883234505695 : Int) * 2199023255552 * 1 := rfl
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G028082P08LogValue.lo) - (1 : Rat)) = N3.frac (-1883234505695) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (78668547729368845000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt44 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (34598793187476914994820415488000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (89582674469337743231 : Int) * (-1883234505695 : Int) * (34598793187476914994820415488000 : Int) = (-33741036734619872261527823440109 : Int) * 78668547729368845000 * 2199023255552 := rfl
  have hBridge47 : (q11EdgeS002G028082P08U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G028082P08LogValue.lo) - (1 : Rat))) = N3.frac (-33741036734619872261527823440109) (34598793187476914994820415488000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (15733709545873769 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt50 : (135151535888581699198517248 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (2984553278750000 : Int) * (193202205379 : Int) * (135151535888581699198517248 : Int) = (36038892220351583524765625 : Int) * 15733709545873769 * 137438953472 := rfl
  have hBridge52 : (q11EdgeS002G028082Y * q11EdgeS002G028082P08AtanValue.lo) = N3.frac (36038892220351583524765625) (135151535888581699198517248) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (34598793187476914994820415488000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (135151535888581699198517248 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt55 : (34598793187476914994820415488000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt56 : ((-33741036734619872261527823440109 : Int) * 135151535888581699198517248 + (36038892220351583524765625 : Int) * 34598793187476914994820415488000) * (34598793187476914994820415488000 : Int) = (-24515080326209866879187823440109 : Int) * 34598793187476914994820415488000 * 135151535888581699198517248 := rfl
  have hBridge57 : ((q11EdgeS002G028082P08U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G028082P08LogValue.lo) - (1 : Rat))) + (q11EdgeS002G028082Y * q11EdgeS002G028082P08AtanValue.lo)) = N3.frac (-24515080326209866879187823440109) (34598793187476914994820415488000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt59 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt60 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt61 : ((19736796869 : Int) * 1 - (1 : Int) * 137438953472) * (137438953472 : Int) = (-117702156603 : Int) * 137438953472 * 1 := rfl
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G028082P08LogValue.hi) - (1 : Rat)) = N3.frac (-117702156603) (137438953472) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (78668547729368845000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt64 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt65 : (10812122871086535935881379840000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt66 : (89582674469337743231 : Int) * (-117702156603 : Int) * (10812122871086535935881379840000 : Int) = (-10544073979305560975473765204293 : Int) * 78668547729368845000 * 137438953472 := rfl
  have hBridge67 : (q11EdgeS002G028082P08U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G028082P08LogValue.hi) - (1 : Rat))) = N3.frac (-10544073979305560975473765204293) (10812122871086535935881379840000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (15733709545873769 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : (540606143554326796794068992 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt71 : (2984553278750000 : Int) * (772808821517 : Int) * (540606143554326796794068992 : Int) = (144155568881592868678984375 : Int) * 15733709545873769 * 549755813888 := rfl
  have hBridge72 : (q11EdgeS002G028082Y * q11EdgeS002G028082P08AtanValue.hi) = N3.frac (144155568881592868678984375) (540606143554326796794068992) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (10812122871086535935881379840000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (540606143554326796794068992 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (10812122871086535935881379840000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : ((-10544073979305560975473765204293 : Int) * 540606143554326796794068992 + (144155568881592868678984375 : Int) * 10812122871086535935881379840000) * (10812122871086535935881379840000 : Int) = (-7660962601673703601894077704293 : Int) * 10812122871086535935881379840000 * 540606143554326796794068992 := rfl
  have hBridge77 : ((q11EdgeS002G028082P08U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G028082P08LogValue.hi) - (1 : Rat))) + (q11EdgeS002G028082Y * q11EdgeS002G028082P08AtanValue.hi)) = N3.frac (-7660962601673703601894077704293) (10812122871086535935881379840000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (34598793187476914994820415488000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt79 : (-779062313778 : Int) * 34598793187476914994820415488000 ≤ (-24515080326209866879187823440109 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 31865320898142888199852356796416 rfl
  have hInt80 : (-24515080326209866879187823440109 : Int) * 1099511627776 < ((-779062313778 : Int)+1) * 34598793187476914994820415488000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2733472289334026794968058691583 rfl
  have hBridge81 : (rdn ((q11EdgeS002G028082P08U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G028082P08LogValue.lo) - (1 : Rat))) + (q11EdgeS002G028082Y * q11EdgeS002G028082P08AtanValue.lo))) = N3.frac (-779062313778) 1099511627776 := root129_rdn_cert (-779062313778 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (10812122871086535935881379840000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt83 : ((-779062313749 : Int)-1) * 10812122871086535935881379840000 < (-7660962601673703601894077704293 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 655913347157770311579186757631 rfl
  have hInt84 : (-7660962601673703601894077704293 : Int) * 1099511627776 ≤ (-779062313749 : Int) * 10812122871086535935881379840000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 10156209523928765624302193082368 rfl
  have hBridge85 : (rup ((q11EdgeS002G028082P08U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G028082P08LogValue.hi) - (1 : Rat))) + (q11EdgeS002G028082Y * q11EdgeS002G028082P08AtanValue.hi))) = N3.frac (-779062313749) 1099511627776 := root129_rup_cert (-779062313749 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS002G028082P08.g.lo = N3.frac (-389531156889) (549755813888) := rfl
  have hInt87 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (-779062313778 : Int) * 549755813888 = (-389531156889 : Int) * 1099511627776 := rfl
  have hBridge90 : (rdn ((q11EdgeS002G028082P08U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G028082P08LogValue.lo) - (1 : Rat))) + (q11EdgeS002G028082Y * q11EdgeS002G028082P08AtanValue.lo))) = q11EdgeS002G028082P08.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS002G028082P08.g.hi = N3.frac (-779062313749) (1099511627776) := rfl
  have hInt92 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (-779062313749 : Int) * 1099511627776 = (-779062313749 : Int) * 1099511627776 := rfl
  have hBridge95 : (rup ((q11EdgeS002G028082P08U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G028082P08LogValue.hi) - (1 : Rat))) + (q11EdgeS002G028082Y * q11EdgeS002G028082P08AtanValue.hi))) = q11EdgeS002G028082P08.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS002G028082P08.l.lo = N3.frac (315788749857) (2199023255552) := rfl
  have hInt97 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (315788749857 : Int) * 2199023255552 = (315788749857 : Int) * 2199023255552 := rfl
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS002G028082P08LogValue.lo) = q11EdgeS002G028082P08.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS002G028082P08.l.hi = N3.frac (19736796869) (137438953472) := rfl
  have hInt102 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (19736796869 : Int) * 137438953472 = (19736796869 : Int) * 137438953472 := rfl
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS002G028082P08LogValue.hi) = q11EdgeS002G028082P08.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS002G028082P08.a.lo = N3.frac (193202205379) (137438953472) := rfl
  have hInt107 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (193202205379 : Int) * 137438953472 = (193202205379 : Int) * 137438953472 := rfl
  have hBridge110 : q11EdgeS002G028082P08AtanValue.lo = q11EdgeS002G028082P08.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS002G028082P08.a.hi = N3.frac (772808821517) (549755813888) := rfl
  have hInt112 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt113 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt114 : (772808821517 : Int) * 549755813888 = (772808821517 : Int) * 549755813888 := rfl
  have hBridge115 : q11EdgeS002G028082P08AtanValue.hi = q11EdgeS002G028082P08.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS002G028082P08_exact : edge (q11EdgeS002G028082X - pinnedEdge 8) q11EdgeS002G028082Y = q11EdgeS002G028082P08 := by
  rw [q11EdgeS002G028082P08U_exact]
  exact q11EdgeS002G028082P08AtU_exact

end Li2Lean.P0.Q11Data
end
