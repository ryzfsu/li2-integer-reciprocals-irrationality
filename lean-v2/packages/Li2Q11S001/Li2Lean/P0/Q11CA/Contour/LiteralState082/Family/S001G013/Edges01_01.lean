/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
import N3IntBridge
public import Li2Lean.P0.Q11CA.Contour.LiteralState082.S001G013.Coordinates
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
def q11EdgeS001G013082P01U : Rat := ((79316979723780622367 : Rat) / 39128346870181602500)
def q11EdgeS001G013082P01LogArgument : Rat := ((6304671849530725657633068524961860682689 : Rat) / 1531027528793250408124951329468006250000)
def q11EdgeS001G013082P01AtanArgument : Rat := ((79316979723780622367 : Rat) / 3672679815625000000)
theorem q11EdgeS001G013082P01U_exact : q11EdgeS001G013082X - pinnedEdge 1 = q11EdgeS001G013082P01U := by
  have hBridge1 : q11EdgeS001G013082X = N3.frac (187980219600197446609) (78256693740363205000) := rfl
  have hBridge2 : pinnedEdge 1 = N3.frac (12) (32) := by simp only [pinnedEdge, pinnedEdge32Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (78256693740363205000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (32 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (39128346870181602500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((187980219600197446609 : Int) * 32 - (12 : Int) * 78256693740363205000) * (39128346870181602500 : Int) = (79316979723780622367 : Int) * 78256693740363205000 * 32 := rfl
  have hBridge7 : (q11EdgeS001G013082X - pinnedEdge 1) = N3.frac (79316979723780622367) (39128346870181602500) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS001G013082P01U = N3.frac (79316979723780622367) (39128346870181602500) := rfl
  have hInt9 : (39128346870181602500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (39128346870181602500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (79316979723780622367 : Int) * 39128346870181602500 = (79316979723780622367 : Int) * 39128346870181602500 := rfl
  have hBridge12 : (q11EdgeS001G013082X - pinnedEdge 1) = q11EdgeS001G013082P01U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS001G013082P01LogArgument_exact : q11EdgeS001G013082P01U ^ 2 + q11EdgeS001G013082Y ^ 2 = q11EdgeS001G013082P01LogArgument := by
  have hBridge1 : q11EdgeS001G013082P01U = N3.frac (79316979723780622367) (39128346870181602500) := rfl
  have hInt2 : (39128346870181602500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (39128346870181602500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1531027528793250408124951329468006250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (79316979723780622367 : Int) * (79316979723780622367 : Int) * (1531027528793250408124951329468006250000 : Int) = (6291183272502626373638927899961860682689 : Int) * 39128346870181602500 * 39128346870181602500 := rfl
  have hBridge6 : (q11EdgeS001G013082P01U * q11EdgeS001G013082P01U) = N3.frac (6291183272502626373638927899961860682689) (1531027528793250408124951329468006250000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G013082P01U ^ 2) = (q11EdgeS001G013082P01U * q11EdgeS001G013082P01U) := pow_two q11EdgeS001G013082P01U
  have hBridge8 : (q11EdgeS001G013082P01U ^ 2) = N3.frac (6291183272502626373638927899961860682689) (1531027528793250408124951329468006250000) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G013082Y = N3.frac (1469071926250000) (15651338748072641) := rfl
  have hInt10 : (15651338748072641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (15651338748072641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (244964404606920065299992212714881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1469071926250000 : Int) * (1469071926250000 : Int) * (244964404606920065299992212714881 : Int) = (2158172324495885439062500000000 : Int) * 15651338748072641 * 15651338748072641 := rfl
  have hBridge14 : (q11EdgeS001G013082Y * q11EdgeS001G013082Y) = N3.frac (2158172324495885439062500000000) (244964404606920065299992212714881) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge9).trans (N3.mul hInt10 hInt11 hInt12 hInt13)
  have hBridge15 : (q11EdgeS001G013082Y ^ 2) = (q11EdgeS001G013082Y * q11EdgeS001G013082Y) := pow_two q11EdgeS001G013082Y
  have hBridge16 : (q11EdgeS001G013082Y ^ 2) = N3.frac (2158172324495885439062500000000) (244964404606920065299992212714881) := hBridge15.trans hBridge14
  have hInt17 : (1531027528793250408124951329468006250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (244964404606920065299992212714881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1531027528793250408124951329468006250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : ((6291183272502626373638927899961860682689 : Int) * 244964404606920065299992212714881 + (2158172324495885439062500000000 : Int) * 1531027528793250408124951329468006250000) * (1531027528793250408124951329468006250000 : Int) = (6304671849530725657633068524961860682689 : Int) * 1531027528793250408124951329468006250000 * 244964404606920065299992212714881 := rfl
  have hBridge21 : ((q11EdgeS001G013082P01U ^ 2) + (q11EdgeS001G013082Y ^ 2)) = N3.frac (6304671849530725657633068524961860682689) (1531027528793250408124951329468006250000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS001G013082P01LogArgument = N3.frac (6304671849530725657633068524961860682689) (1531027528793250408124951329468006250000) := rfl
  have hInt23 : (1531027528793250408124951329468006250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1531027528793250408124951329468006250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (6304671849530725657633068524961860682689 : Int) * 1531027528793250408124951329468006250000 = (6304671849530725657633068524961860682689 : Int) * 1531027528793250408124951329468006250000 := rfl
  have hBridge26 : ((q11EdgeS001G013082P01U ^ 2) + (q11EdgeS001G013082Y ^ 2)) = q11EdgeS001G013082P01LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS001G013082P01AtanArgument_exact : q11EdgeS001G013082P01U / q11EdgeS001G013082Y = q11EdgeS001G013082P01AtanArgument := by
  have hBridge1 : q11EdgeS001G013082P01U = N3.frac (79316979723780622367) (39128346870181602500) := rfl
  have hBridge2 : q11EdgeS001G013082Y = N3.frac (1469071926250000) (15651338748072641) := rfl
  have hInt3 : (39128346870181602500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (15651338748072641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (3672679815625000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (1469071926250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (79316979723780622367 : Int) * 15651338748072641 * (3672679815625000000 : Int) = (79316979723780622367 : Int) * 39128346870181602500 * (1469071926250000 : Int) := rfl
  have hBridge8 : (q11EdgeS001G013082P01U / q11EdgeS001G013082Y) = N3.frac (79316979723780622367) (3672679815625000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS001G013082P01AtanArgument = N3.frac (79316979723780622367) (3672679815625000000) := rfl
  have hInt10 : (3672679815625000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (3672679815625000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (79316979723780622367 : Int) * 3672679815625000000 = (79316979723780622367 : Int) * 3672679815625000000 := rfl
  have hBridge13 : (q11EdgeS001G013082P01U / q11EdgeS001G013082Y) = q11EdgeS001G013082P01AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS001G013082P01LogK : Int := 2
def q11EdgeS001G013082P01LogDown : Rat := ((1131929354225 : Rat) / 1099511627776)
def q11EdgeS001G013082P01LogUp : Rat := ((565964677113 : Rat) / 549755813888)
def q11EdgeS001G013082P01LogY : Rat := ((32417726449 : Rat) / 2231440982001)
theorem q11EdgeS001G013082P01LogK_exact : logRed q11EdgeS001G013082P01LogArgument = q11EdgeS001G013082P01LogK := by
  have hBridge1 : q11EdgeS001G013082P01LogArgument = N3.frac (6304671849530725657633068524961860682689) (1531027528793250408124951329468006250000) := rfl
  have hInt2 : (1531027528793250408124951329468006250000 : Nat) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.natNe0 _ rfl
  have hInt3 : (570665263253480802855187023836029212209 : Int) * 6304671849530725657633068524961860682689 + (-2349962461860550285417448966387802565695 : Int) * 1531027528793250408124951329468006250000 = 1 := rfl
  have hBridge4 : q11EdgeS001G013082P01LogArgument.num = (6304671849530725657633068524961860682689 : Int) ∧ q11EdgeS001G013082P01LogArgument.den = (1531027528793250408124951329468006250000 : Nat) := N3.canonical hInt2 (570665263253480802855187023836029212209) (-2349962461860550285417448966387802565695) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 132 ≤ 6304671849530725657633068524961860682689 := Nat.le_of_ble_eq_true rfl
  have hInt6 : (6304671849530725657633068524961860682689 : Nat) < 2 ^ (132 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge7 : Nat.log2 6304671849530725657633068524961860682689 = 132 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 130 ≤ 1531027528793250408124951329468006250000 := Nat.le_of_ble_eq_true rfl
  have hInt9 : (1531027528793250408124951329468006250000 : Nat) < 2 ^ (130 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge10 : Nat.log2 1531027528793250408124951329468006250000 = 130 := N3.log2 hInt8 hInt9
  have hBridge11 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt12 : 0 ≤ (2 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hInt13 : ((2 : Int) ^ 2) = 4 := rfl
  have hBridge14 : pow2z (2 : Int) = (4 : Rat) := by rw [root129_pow2z_nonneg _ hInt12]; exact_mod_cast hInt13
  have hBridge15 : pow2z (2 : Int) = (4 : Rat) := hBridge14
  have hBridge16 : pow2z (2 : Int) = N3.frac (4) (1) := hBridge15.trans hBridge11
  have hInt17 : (1531027528793250408124951329468006250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (6124110115173001632499805317872025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (6304671849530725657633068524961860682689 : Int) * 1 * (6124110115173001632499805317872025000000 : Int) = (6304671849530725657633068524961860682689 : Int) * 1531027528793250408124951329468006250000 * (4 : Int) := rfl
  have hBridge22 : (q11EdgeS001G013082P01LogArgument / pow2z (2 : Int)) = N3.frac (6304671849530725657633068524961860682689) (6124110115173001632499805317872025000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt39 : 0 < (6124110115173001632499805317872025000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 6124110115173001632499805317872024999999 rfl
  have hInt40 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt41 : (6304671849530725657633068524961860682689 : Int) * 3 ≤ (4 : Int) * 6124110115173001632499805317872025000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 5582424912099829557100015696602517951933 rfl
  have hBridge42 : (q11EdgeS001G013082P01LogArgument / pow2z (2 : Int)) ≤ ((4 : Rat) / (3 : Rat)) := by simpa only [hBridge22, hBridge30] using N3.le hInt39 hInt40 hInt41
  have hInt43 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt44 : 0 < (6124110115173001632499805317872025000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 6124110115173001632499805317872024999999 rfl
  have hInt45 : (2 : Int) * 6124110115173001632499805317872025000000 ≤ (6304671849530725657633068524961860682689 : Int) * 3 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 6665795318246173707899594939141532048067 rfl
  have hBridge46 : ((2 : Rat) / (3 : Rat)) ≤ (q11EdgeS001G013082P01LogArgument / pow2z (2 : Int)) := by simpa only [hBridge38, hBridge22] using N3.le hInt43 hInt44 hInt45
  have hInt47 : (132 : Int) - 130 = 2 := rfl
  have he : (Nat.log2 q11EdgeS001G013082P01LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS001G013082P01LogArgument.den : Int) = 2 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 6304671849530725657633068524961860682689 : Int) - (Nat.log2 1531027528793250408124951329468006250000 : Int)) = 2
    rw [hBridge7, hBridge10]
    exact hInt47
  exact root129_logRed_middle q11EdgeS001G013082P01LogArgument (2) he hBridge42 hBridge46
theorem q11EdgeS001G013082P01LogDown_exact : rdn (q11EdgeS001G013082P01LogArgument / pow2z q11EdgeS001G013082P01LogK) = q11EdgeS001G013082P01LogDown := by
  have hBridge1 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt2 : 0 ≤ (2 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hInt3 : ((2 : Int) ^ 2) = 4 := rfl
  have hBridge4 : pow2z (2 : Int) = (4 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (2 : Int) = (4 : Rat) := hBridge4
  have hBridge6 : pow2z (2 : Int) = N3.frac (4) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS001G013082P01LogK = pow2z (2 : Int) := by simp only [q11EdgeS001G013082P01LogK]
  have hBridge8 : pow2z q11EdgeS001G013082P01LogK = N3.frac (4) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G013082P01LogArgument = N3.frac (6304671849530725657633068524961860682689) (1531027528793250408124951329468006250000) := rfl
  have hInt10 : (1531027528793250408124951329468006250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (6124110115173001632499805317872025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (6304671849530725657633068524961860682689 : Int) * 1 * (6124110115173001632499805317872025000000 : Int) = (6304671849530725657633068524961860682689 : Int) * 1531027528793250408124951329468006250000 * (4 : Int) := rfl
  have hBridge15 : (q11EdgeS001G013082P01LogArgument / pow2z q11EdgeS001G013082P01LogK) = N3.frac (6304671849530725657633068524961860682689) (6124110115173001632499805317872025000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (6124110115173001632499805317872025000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : (1131929354225 : Int) * 6124110115173001632499805317872025000000 ≤ (6304671849530725657633068524961860682689 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 486597520247847309464618098061389769664 rfl
  have hInt18 : (6304671849530725657633068524961860682689 : Int) * 1099511627776 < ((1131929354225 : Int)+1) * 6124110115173001632499805317872025000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 5637512594925154323035187219810635230335 rfl
  have hBridge19 : (rdn (q11EdgeS001G013082P01LogArgument / pow2z q11EdgeS001G013082P01LogK)) = N3.frac (1131929354225) 1099511627776 := root129_rdn_cert (1131929354225 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS001G013082P01LogDown = N3.frac (1131929354225) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1131929354225 : Int) * 1099511627776 = (1131929354225 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn (q11EdgeS001G013082P01LogArgument / pow2z q11EdgeS001G013082P01LogK)) = q11EdgeS001G013082P01LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS001G013082P01LogUp_exact : rup (q11EdgeS001G013082P01LogArgument / pow2z q11EdgeS001G013082P01LogK) = q11EdgeS001G013082P01LogUp := by
  have hBridge1 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt2 : 0 ≤ (2 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hInt3 : ((2 : Int) ^ 2) = 4 := rfl
  have hBridge4 : pow2z (2 : Int) = (4 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (2 : Int) = (4 : Rat) := hBridge4
  have hBridge6 : pow2z (2 : Int) = N3.frac (4) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS001G013082P01LogK = pow2z (2 : Int) := by simp only [q11EdgeS001G013082P01LogK]
  have hBridge8 : pow2z q11EdgeS001G013082P01LogK = N3.frac (4) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G013082P01LogArgument = N3.frac (6304671849530725657633068524961860682689) (1531027528793250408124951329468006250000) := rfl
  have hInt10 : (1531027528793250408124951329468006250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (6124110115173001632499805317872025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (6304671849530725657633068524961860682689 : Int) * 1 * (6124110115173001632499805317872025000000 : Int) = (6304671849530725657633068524961860682689 : Int) * 1531027528793250408124951329468006250000 * (4 : Int) := rfl
  have hBridge15 : (q11EdgeS001G013082P01LogArgument / pow2z q11EdgeS001G013082P01LogK) = N3.frac (6304671849530725657633068524961860682689) (6124110115173001632499805317872025000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (6124110115173001632499805317872025000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : ((1131929354226 : Int)-1) * 6124110115173001632499805317872025000000 < (6304671849530725657633068524961860682689 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 486597520247847309464618098061389769663 rfl
  have hInt18 : (6304671849530725657633068524961860682689 : Int) * 1099511627776 ≤ (1131929354226 : Int) * 6124110115173001632499805317872025000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 5637512594925154323035187219810635230336 rfl
  have hBridge19 : (rup (q11EdgeS001G013082P01LogArgument / pow2z q11EdgeS001G013082P01LogK)) = N3.frac (1131929354226) 1099511627776 := root129_rup_cert (1131929354226 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS001G013082P01LogUp = N3.frac (565964677113) (549755813888) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1131929354226 : Int) * 549755813888 = (565964677113 : Int) * 1099511627776 := rfl
  have hBridge24 : (rup (q11EdgeS001G013082P01LogArgument / pow2z q11EdgeS001G013082P01LogK)) = q11EdgeS001G013082P01LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS001G013082P01LogY_exact : logCoordinate q11EdgeS001G013082P01LogDown = q11EdgeS001G013082P01LogY := by
  have hBridge1 : q11EdgeS001G013082P01LogDown = N3.frac (1131929354225) (1099511627776) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((1131929354225 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (32417726449 : Int) * 1099511627776 * 1 := rfl
  have hBridge7 : (q11EdgeS001G013082P01LogDown - (1 : Rat)) = N3.frac (32417726449) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : ((1131929354225 : Int) * 1 + (1 : Int) * 1099511627776) * (1099511627776 : Int) = (2231440982001 : Int) * 1099511627776 * 1 := rfl
  have hBridge13 : (q11EdgeS001G013082P01LogDown + (1 : Rat)) = N3.frac (2231440982001) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (2231440982001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (2231440982001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (32417726449 : Int) * 1099511627776 * (2231440982001 : Int) = (32417726449 : Int) * 1099511627776 * (2231440982001 : Int) := rfl
  have hBridge19 : ((q11EdgeS001G013082P01LogDown - (1 : Rat)) / (q11EdgeS001G013082P01LogDown + (1 : Rat))) = N3.frac (32417726449) (2231440982001) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS001G013082P01LogDown = ((q11EdgeS001G013082P01LogDown - (1 : Rat)) / (q11EdgeS001G013082P01LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS001G013082P01LogDown = N3.frac (32417726449) (2231440982001) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS001G013082P01LogY = N3.frac (32417726449) (2231440982001) := rfl
  have hInt23 : (2231440982001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (2231440982001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (32417726449 : Int) * 2231440982001 = (32417726449 : Int) * 2231440982001 := rfl
  have hBridge26 : logCoordinate q11EdgeS001G013082P01LogDown = q11EdgeS001G013082P01LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS001G013082P01LogH0 : Rat := ((168363247830529816586322376357547782951570892404595019721861502326784450011617251061733694520364444585301881480951422990717716 : Rat) / 168351402565521677233016643085991778486092701864968050690194114868564107423575003747658939775085142823115096427818794440100055)
def q11EdgeS001G013082P01LogH1 : Rat := ((11271447044434306826354706724849272023890832815967667027109511232054486438694021648506199932624292061 : Rat) / 33810059031844930374857258377380870296881465272425254307331439103487814122699268047258430732992080055)
def q11EdgeS001G013082P01LogH2 : Rat := ((1358221471883920504852755328709355275997535703893028089751213273204120175776 : Rat) / 6790083565190027370993477405435647822431125867316354540431199748742824060055)
def q11EdgeS001G013082P01LogH3 : Rat := ((38967950265779319100797869107279431362089717703953 : Rat) / 272730874434961702640776719811476945107780787208011)
def q11EdgeS001G013082P01LogH4 : Rat := ((6086897288731395445883380 : Rat) / 54772617417689459265604011)
def q11EdgeS001G013082P01LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS001G013082P01LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS001G013082P01LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS001G013082P01LogP1 : Rat := ((1050908988122194149601 : Rat) / 4979328856153587205964001)
def q11EdgeS001G013082P01LogP2 : Rat := ((1104409701316014004208346437772711568459201 : Rat) / 24793715857723791149161519982861540464343707928001)
def q11EdgeS001G013082P01LogP3 : Rat := ((1160634081682346949619825837880371016615385796830314960058928801 : Rat) / 123456064821636861290790498280648142226020470314842809826021813613505892001)
def q11EdgeS001G013082P01LogP4 : Rat := ((1219720788360927264898970112945743778645325501722204811133003384464352473685201558401 : Rat) / 614728346033544188633768334134197641761481186771368260133298892790687529503623055404698740599856001)
def q11EdgeS001G013082P01LogP5 : Rat := ((1281815539487986995181009409428201803455575116029476448673299198003155746065488205736301743195090132348001 : Rat) / 3060934592100394131509393510654395972474412761181237285276256633973892862246818249957435268637911687693001753233068989820001)
def q11EdgeS001G013082P01LogP6 : Rat := ((1347071471562624811055917081112159945779131699184388217330689581089599346079098125721101692758630779119081722093798523587297601 : Rat) / 15241399941244202539637040564436879532707758435444321822226633698486476513156370025289883733133614373765162268683828256636409388085915145942675784001)
theorem q11EdgeS001G013082P01LogH6_exact : hsum (q11EdgeS001G013082P01LogY ^ 2) 6 0 = q11EdgeS001G013082P01LogH6 := by
  have hBridge1 : q11EdgeS001G013082P01LogY = N3.frac (32417726449) (2231440982001) := rfl
  have hInt2 : (2231440982001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2231440982001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4979328856153587205964001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (32417726449 : Int) * (32417726449 : Int) * (4979328856153587205964001 : Int) = (1050908988122194149601 : Int) * 2231440982001 * 2231440982001 := rfl
  have hBridge6 : (q11EdgeS001G013082P01LogY * q11EdgeS001G013082P01LogY) = N3.frac (1050908988122194149601) (4979328856153587205964001) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G013082P01LogY ^ 2) = (q11EdgeS001G013082P01LogY * q11EdgeS001G013082P01LogY) := pow_two q11EdgeS001G013082P01LogY
  have hBridge8 : (q11EdgeS001G013082P01LogY ^ 2) = N3.frac (1050908988122194149601) (4979328856153587205964001) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G013082P01LogH6 = N3.frac (0) (1) := rfl
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge14 : (0 : Rat) = q11EdgeS001G013082P01LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS001G013082P01LogH5_exact : hsum (q11EdgeS001G013082P01LogY ^ 2) 5 1 = q11EdgeS001G013082P01LogH5 := by
  have hBridge1 : q11EdgeS001G013082P01LogY = N3.frac (32417726449) (2231440982001) := rfl
  have hInt2 : (2231440982001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2231440982001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4979328856153587205964001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (32417726449 : Int) * (32417726449 : Int) * (4979328856153587205964001 : Int) = (1050908988122194149601 : Int) * 2231440982001 * 2231440982001 := rfl
  have hBridge6 : (q11EdgeS001G013082P01LogY * q11EdgeS001G013082P01LogY) = N3.frac (1050908988122194149601) (4979328856153587205964001) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G013082P01LogY ^ 2) = (q11EdgeS001G013082P01LogY * q11EdgeS001G013082P01LogY) := pow_two q11EdgeS001G013082P01LogY
  have hBridge8 : (q11EdgeS001G013082P01LogY ^ 2) = N3.frac (1050908988122194149601) (4979328856153587205964001) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G013082P01LogH5 = N3.frac (1) (11) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G013082P01LogH6 = N3.frac (0) (1) := rfl
  have hInt19 : (4979328856153587205964001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1050908988122194149601 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 4979328856153587205964001 * 1 := rfl
  have hBridge23 : ((q11EdgeS001G013082P01LogY ^ 2) * q11EdgeS001G013082P01LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS001G013082P01LogY ^ 2) * q11EdgeS001G013082P01LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS001G013082P01LogY ^ 2) * q11EdgeS001G013082P01LogH6)) = q11EdgeS001G013082P01LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G013082P01LogY ^ 2) 5 0 q11EdgeS001G013082P01LogH6 q11EdgeS001G013082P01LogH5 q11EdgeS001G013082P01LogH6_exact hBridge32
theorem q11EdgeS001G013082P01LogH4_exact : hsum (q11EdgeS001G013082P01LogY ^ 2) 4 2 = q11EdgeS001G013082P01LogH4 := by
  have hBridge1 : q11EdgeS001G013082P01LogY = N3.frac (32417726449) (2231440982001) := rfl
  have hInt2 : (2231440982001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2231440982001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4979328856153587205964001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (32417726449 : Int) * (32417726449 : Int) * (4979328856153587205964001 : Int) = (1050908988122194149601 : Int) * 2231440982001 * 2231440982001 := rfl
  have hBridge6 : (q11EdgeS001G013082P01LogY * q11EdgeS001G013082P01LogY) = N3.frac (1050908988122194149601) (4979328856153587205964001) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G013082P01LogY ^ 2) = (q11EdgeS001G013082P01LogY * q11EdgeS001G013082P01LogY) := pow_two q11EdgeS001G013082P01LogY
  have hBridge8 : (q11EdgeS001G013082P01LogY ^ 2) = N3.frac (1050908988122194149601) (4979328856153587205964001) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G013082P01LogH4 = N3.frac (6086897288731395445883380) (54772617417689459265604011) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G013082P01LogH5 = N3.frac (1) (11) := rfl
  have hInt19 : (4979328856153587205964001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (54772617417689459265604011 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1050908988122194149601 : Int) * (1 : Int) * (54772617417689459265604011 : Int) = (1050908988122194149601 : Int) * 4979328856153587205964001 * 11 := rfl
  have hBridge23 : ((q11EdgeS001G013082P01LogY ^ 2) * q11EdgeS001G013082P01LogH5) = N3.frac (1050908988122194149601) (54772617417689459265604011) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (54772617417689459265604011 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (54772617417689459265604011 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 54772617417689459265604011 + (1050908988122194149601 : Int) * 9) * (54772617417689459265604011 : Int) = (6086897288731395445883380 : Int) * 9 * 54772617417689459265604011 := rfl
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS001G013082P01LogY ^ 2) * q11EdgeS001G013082P01LogH5)) = N3.frac (6086897288731395445883380) (54772617417689459265604011) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (54772617417689459265604011 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (54772617417689459265604011 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (6086897288731395445883380 : Int) * 54772617417689459265604011 = (6086897288731395445883380 : Int) * 54772617417689459265604011 := rfl
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS001G013082P01LogY ^ 2) * q11EdgeS001G013082P01LogH5)) = q11EdgeS001G013082P01LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G013082P01LogY ^ 2) 4 1 q11EdgeS001G013082P01LogH5 q11EdgeS001G013082P01LogH4 q11EdgeS001G013082P01LogH5_exact hBridge32
theorem q11EdgeS001G013082P01LogH3_exact : hsum (q11EdgeS001G013082P01LogY ^ 2) 3 3 = q11EdgeS001G013082P01LogH3 := by
  have hBridge1 : q11EdgeS001G013082P01LogY = N3.frac (32417726449) (2231440982001) := rfl
  have hInt2 : (2231440982001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2231440982001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4979328856153587205964001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (32417726449 : Int) * (32417726449 : Int) * (4979328856153587205964001 : Int) = (1050908988122194149601 : Int) * 2231440982001 * 2231440982001 := rfl
  have hBridge6 : (q11EdgeS001G013082P01LogY * q11EdgeS001G013082P01LogY) = N3.frac (1050908988122194149601) (4979328856153587205964001) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G013082P01LogY ^ 2) = (q11EdgeS001G013082P01LogY * q11EdgeS001G013082P01LogY) := pow_two q11EdgeS001G013082P01LogY
  have hBridge8 : (q11EdgeS001G013082P01LogY ^ 2) = N3.frac (1050908988122194149601) (4979328856153587205964001) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G013082P01LogH3 = N3.frac (38967950265779319100797869107279431362089717703953) (272730874434961702640776719811476945107780787208011) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G013082P01LogH4 = N3.frac (6086897288731395445883380) (54772617417689459265604011) := rfl
  have hInt19 : (4979328856153587205964001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (54772617417689459265604011 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (272730874434961702640776719811476945107780787208011 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1050908988122194149601 : Int) * (6086897288731395445883380 : Int) * (272730874434961702640776719811476945107780787208011 : Int) = (6396775070504437829766277068439203835319531380 : Int) * 4979328856153587205964001 * 54772617417689459265604011 := rfl
  have hBridge23 : ((q11EdgeS001G013082P01LogY ^ 2) * q11EdgeS001G013082P01LogH4) = N3.frac (6396775070504437829766277068439203835319531380) (272730874434961702640776719811476945107780787208011) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (272730874434961702640776719811476945107780787208011 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (272730874434961702640776719811476945107780787208011 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 272730874434961702640776719811476945107780787208011 + (6396775070504437829766277068439203835319531380 : Int) * 7) * (272730874434961702640776719811476945107780787208011 : Int) = (38967950265779319100797869107279431362089717703953 : Int) * 7 * 272730874434961702640776719811476945107780787208011 := rfl
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS001G013082P01LogY ^ 2) * q11EdgeS001G013082P01LogH4)) = N3.frac (38967950265779319100797869107279431362089717703953) (272730874434961702640776719811476945107780787208011) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (272730874434961702640776719811476945107780787208011 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (272730874434961702640776719811476945107780787208011 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (38967950265779319100797869107279431362089717703953 : Int) * 272730874434961702640776719811476945107780787208011 = (38967950265779319100797869107279431362089717703953 : Int) * 272730874434961702640776719811476945107780787208011 := rfl
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS001G013082P01LogY ^ 2) * q11EdgeS001G013082P01LogH4)) = q11EdgeS001G013082P01LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G013082P01LogY ^ 2) 3 2 q11EdgeS001G013082P01LogH4 q11EdgeS001G013082P01LogH3 q11EdgeS001G013082P01LogH4_exact hBridge32
theorem q11EdgeS001G013082P01LogH2_exact : hsum (q11EdgeS001G013082P01LogY ^ 2) 2 4 = q11EdgeS001G013082P01LogH2 := by
  have hBridge1 : q11EdgeS001G013082P01LogY = N3.frac (32417726449) (2231440982001) := rfl
  have hInt2 : (2231440982001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2231440982001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4979328856153587205964001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (32417726449 : Int) * (32417726449 : Int) * (4979328856153587205964001 : Int) = (1050908988122194149601 : Int) * 2231440982001 * 2231440982001 := rfl
  have hBridge6 : (q11EdgeS001G013082P01LogY * q11EdgeS001G013082P01LogY) = N3.frac (1050908988122194149601) (4979328856153587205964001) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G013082P01LogY ^ 2) = (q11EdgeS001G013082P01LogY * q11EdgeS001G013082P01LogY) := pow_two q11EdgeS001G013082P01LogY
  have hBridge8 : (q11EdgeS001G013082P01LogY ^ 2) = N3.frac (1050908988122194149601) (4979328856153587205964001) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G013082P01LogH2 = N3.frac (1358221471883920504852755328709355275997535703893028089751213273204120175776) (6790083565190027370993477405435647822431125867316354540431199748742824060055) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G013082P01LogH3 = N3.frac (38967950265779319100797869107279431362089717703953) (272730874434961702640776719811476945107780787208011) := rfl
  have hInt19 : (4979328856153587205964001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (272730874434961702640776719811476945107780787208011 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1358016713038005474198695481087129564486225173463270908086239949748564812011 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1050908988122194149601 : Int) * (38967950265779319100797869107279431362089717703953 : Int) * (1358016713038005474198695481087129564486225173463270908086239949748564812011 : Int) = (40951769183006130811969524445142302262106085951436332994664691111072753 : Int) * 4979328856153587205964001 * 272730874434961702640776719811476945107780787208011 := rfl
  have hBridge23 : ((q11EdgeS001G013082P01LogY ^ 2) * q11EdgeS001G013082P01LogH3) = N3.frac (40951769183006130811969524445142302262106085951436332994664691111072753) (1358016713038005474198695481087129564486225173463270908086239949748564812011) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1358016713038005474198695481087129564486225173463270908086239949748564812011 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (6790083565190027370993477405435647822431125867316354540431199748742824060055 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1358016713038005474198695481087129564486225173463270908086239949748564812011 + (40951769183006130811969524445142302262106085951436332994664691111072753 : Int) * 5) * (6790083565190027370993477405435647822431125867316354540431199748742824060055 : Int) = (1358221471883920504852755328709355275997535703893028089751213273204120175776 : Int) * 5 * 1358016713038005474198695481087129564486225173463270908086239949748564812011 := rfl
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS001G013082P01LogY ^ 2) * q11EdgeS001G013082P01LogH3)) = N3.frac (1358221471883920504852755328709355275997535703893028089751213273204120175776) (6790083565190027370993477405435647822431125867316354540431199748742824060055) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (6790083565190027370993477405435647822431125867316354540431199748742824060055 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (6790083565190027370993477405435647822431125867316354540431199748742824060055 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1358221471883920504852755328709355275997535703893028089751213273204120175776 : Int) * 6790083565190027370993477405435647822431125867316354540431199748742824060055 = (1358221471883920504852755328709355275997535703893028089751213273204120175776 : Int) * 6790083565190027370993477405435647822431125867316354540431199748742824060055 := rfl
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS001G013082P01LogY ^ 2) * q11EdgeS001G013082P01LogH3)) = q11EdgeS001G013082P01LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G013082P01LogY ^ 2) 2 3 q11EdgeS001G013082P01LogH3 q11EdgeS001G013082P01LogH2 q11EdgeS001G013082P01LogH3_exact hBridge32
theorem q11EdgeS001G013082P01LogH1_exact : hsum (q11EdgeS001G013082P01LogY ^ 2) 1 5 = q11EdgeS001G013082P01LogH1 := by
  have hBridge1 : q11EdgeS001G013082P01LogY = N3.frac (32417726449) (2231440982001) := rfl
  have hInt2 : (2231440982001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2231440982001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4979328856153587205964001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (32417726449 : Int) * (32417726449 : Int) * (4979328856153587205964001 : Int) = (1050908988122194149601 : Int) * 2231440982001 * 2231440982001 := rfl
  have hBridge6 : (q11EdgeS001G013082P01LogY * q11EdgeS001G013082P01LogY) = N3.frac (1050908988122194149601) (4979328856153587205964001) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G013082P01LogY ^ 2) = (q11EdgeS001G013082P01LogY * q11EdgeS001G013082P01LogY) := pow_two q11EdgeS001G013082P01LogY
  have hBridge8 : (q11EdgeS001G013082P01LogY ^ 2) = N3.frac (1050908988122194149601) (4979328856153587205964001) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G013082P01LogH1 = N3.frac (11271447044434306826354706724849272023890832815967667027109511232054486438694021648506199932624292061) (33810059031844930374857258377380870296881465272425254307331439103487814122699268047258430732992080055) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G013082P01LogH2 = N3.frac (1358221471883920504852755328709355275997535703893028089751213273204120175776) (6790083565190027370993477405435647822431125867316354540431199748742824060055) := rfl
  have hInt19 : (4979328856153587205964001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (6790083565190027370993477405435647822431125867316354540431199748742824060055 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (33810059031844930374857258377380870296881465272425254307331439103487814122699268047258430732992080055 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1050908988122194149601 : Int) * (1358221471883920504852755328709355275997535703893028089751213273204120175776 : Int) * (33810059031844930374857258377380870296881465272425254307331439103487814122699268047258430732992080055 : Int) = (1427367152663368068953932388981924930344391825915591332364864225215064460932299420056354960265376 : Int) * 4979328856153587205964001 * 6790083565190027370993477405435647822431125867316354540431199748742824060055 := rfl
  have hBridge23 : ((q11EdgeS001G013082P01LogY ^ 2) * q11EdgeS001G013082P01LogH2) = N3.frac (1427367152663368068953932388981924930344391825915591332364864225215064460932299420056354960265376) (33810059031844930374857258377380870296881465272425254307331439103487814122699268047258430732992080055) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (33810059031844930374857258377380870296881465272425254307331439103487814122699268047258430732992080055 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (33810059031844930374857258377380870296881465272425254307331439103487814122699268047258430732992080055 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 33810059031844930374857258377380870296881465272425254307331439103487814122699268047258430732992080055 + (1427367152663368068953932388981924930344391825915591332364864225215064460932299420056354960265376 : Int) * 3) * (33810059031844930374857258377380870296881465272425254307331439103487814122699268047258430732992080055 : Int) = (11271447044434306826354706724849272023890832815967667027109511232054486438694021648506199932624292061 : Int) * 3 * 33810059031844930374857258377380870296881465272425254307331439103487814122699268047258430732992080055 := rfl
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS001G013082P01LogY ^ 2) * q11EdgeS001G013082P01LogH2)) = N3.frac (11271447044434306826354706724849272023890832815967667027109511232054486438694021648506199932624292061) (33810059031844930374857258377380870296881465272425254307331439103487814122699268047258430732992080055) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (33810059031844930374857258377380870296881465272425254307331439103487814122699268047258430732992080055 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (33810059031844930374857258377380870296881465272425254307331439103487814122699268047258430732992080055 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11271447044434306826354706724849272023890832815967667027109511232054486438694021648506199932624292061 : Int) * 33810059031844930374857258377380870296881465272425254307331439103487814122699268047258430732992080055 = (11271447044434306826354706724849272023890832815967667027109511232054486438694021648506199932624292061 : Int) * 33810059031844930374857258377380870296881465272425254307331439103487814122699268047258430732992080055 := rfl
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS001G013082P01LogY ^ 2) * q11EdgeS001G013082P01LogH2)) = q11EdgeS001G013082P01LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G013082P01LogY ^ 2) 1 4 q11EdgeS001G013082P01LogH2 q11EdgeS001G013082P01LogH1 q11EdgeS001G013082P01LogH2_exact hBridge32
theorem q11EdgeS001G013082P01LogH0_exact : hsum (q11EdgeS001G013082P01LogY ^ 2) 0 6 = q11EdgeS001G013082P01LogH0 := by
  have hBridge1 : q11EdgeS001G013082P01LogY = N3.frac (32417726449) (2231440982001) := rfl
  have hInt2 : (2231440982001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2231440982001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4979328856153587205964001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (32417726449 : Int) * (32417726449 : Int) * (4979328856153587205964001 : Int) = (1050908988122194149601 : Int) * 2231440982001 * 2231440982001 := rfl
  have hBridge6 : (q11EdgeS001G013082P01LogY * q11EdgeS001G013082P01LogY) = N3.frac (1050908988122194149601) (4979328856153587205964001) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G013082P01LogY ^ 2) = (q11EdgeS001G013082P01LogY * q11EdgeS001G013082P01LogY) := pow_two q11EdgeS001G013082P01LogY
  have hBridge8 : (q11EdgeS001G013082P01LogY ^ 2) = N3.frac (1050908988122194149601) (4979328856153587205964001) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G013082P01LogH0 = N3.frac (168363247830529816586322376357547782951570892404595019721861502326784450011617251061733694520364444585301881480951422990717716) (168351402565521677233016643085991778486092701864968050690194114868564107423575003747658939775085142823115096427818794440100055) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G013082P01LogH1 = N3.frac (11271447044434306826354706724849272023890832815967667027109511232054486438694021648506199932624292061) (33810059031844930374857258377380870296881465272425254307331439103487814122699268047258430732992080055) := rfl
  have hInt19 : (4979328856153587205964001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (33810059031844930374857258377380870296881465272425254307331439103487814122699268047258430732992080055 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (168351402565521677233016643085991778486092701864968050690194114868564107423575003747658939775085142823115096427818794440100055 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1050908988122194149601 : Int) * (11271447044434306826354706724849272023890832815967667027109511232054486438694021648506199932624292061 : Int) * (168351402565521677233016643085991778486092701864968050690194114868564107423575003747658939775085142823115096427818794440100055 : Int) = (11845265008139353305733271556004465478190539626969031667387458220342588042247314074754745279301762186785053132628550617661 : Int) * 4979328856153587205964001 * 33810059031844930374857258377380870296881465272425254307331439103487814122699268047258430732992080055 := rfl
  have hBridge23 : ((q11EdgeS001G013082P01LogY ^ 2) * q11EdgeS001G013082P01LogH1) = N3.frac (11845265008139353305733271556004465478190539626969031667387458220342588042247314074754745279301762186785053132628550617661) (168351402565521677233016643085991778486092701864968050690194114868564107423575003747658939775085142823115096427818794440100055) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (168351402565521677233016643085991778486092701864968050690194114868564107423575003747658939775085142823115096427818794440100055 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (168351402565521677233016643085991778486092701864968050690194114868564107423575003747658939775085142823115096427818794440100055 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 168351402565521677233016643085991778486092701864968050690194114868564107423575003747658939775085142823115096427818794440100055 + (11845265008139353305733271556004465478190539626969031667387458220342588042247314074754745279301762186785053132628550617661 : Int) * 1) * (168351402565521677233016643085991778486092701864968050690194114868564107423575003747658939775085142823115096427818794440100055 : Int) = (168363247830529816586322376357547782951570892404595019721861502326784450011617251061733694520364444585301881480951422990717716 : Int) * 1 * 168351402565521677233016643085991778486092701864968050690194114868564107423575003747658939775085142823115096427818794440100055 := rfl
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS001G013082P01LogY ^ 2) * q11EdgeS001G013082P01LogH1)) = N3.frac (168363247830529816586322376357547782951570892404595019721861502326784450011617251061733694520364444585301881480951422990717716) (168351402565521677233016643085991778486092701864968050690194114868564107423575003747658939775085142823115096427818794440100055) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (168351402565521677233016643085991778486092701864968050690194114868564107423575003747658939775085142823115096427818794440100055 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (168351402565521677233016643085991778486092701864968050690194114868564107423575003747658939775085142823115096427818794440100055 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (168363247830529816586322376357547782951570892404595019721861502326784450011617251061733694520364444585301881480951422990717716 : Int) * 168351402565521677233016643085991778486092701864968050690194114868564107423575003747658939775085142823115096427818794440100055 = (168363247830529816586322376357547782951570892404595019721861502326784450011617251061733694520364444585301881480951422990717716 : Int) * 168351402565521677233016643085991778486092701864968050690194114868564107423575003747658939775085142823115096427818794440100055 := rfl
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS001G013082P01LogY ^ 2) * q11EdgeS001G013082P01LogH1)) = q11EdgeS001G013082P01LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G013082P01LogY ^ 2) 0 5 q11EdgeS001G013082P01LogH1 q11EdgeS001G013082P01LogH0 q11EdgeS001G013082P01LogH1_exact hBridge32
theorem q11EdgeS001G013082P01LogP0_exact : (q11EdgeS001G013082P01LogY ^ 2) ^ (0 : Nat) = q11EdgeS001G013082P01LogP0 := by
  have hBridge1 : q11EdgeS001G013082P01LogP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS001G013082P01LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS001G013082P01LogP1_exact : (q11EdgeS001G013082P01LogY ^ 2) ^ (1 : Nat) = q11EdgeS001G013082P01LogP1 := by
  have hBridge1 : q11EdgeS001G013082P01LogP1 = N3.frac (1050908988122194149601) (4979328856153587205964001) := rfl
  have hBridge2 : q11EdgeS001G013082P01LogP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS001G013082P01LogY = N3.frac (32417726449) (2231440982001) := rfl
  have hInt4 : (2231440982001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2231440982001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4979328856153587205964001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (32417726449 : Int) * (32417726449 : Int) * (4979328856153587205964001 : Int) = (1050908988122194149601 : Int) * 2231440982001 * 2231440982001 := rfl
  have hBridge8 : (q11EdgeS001G013082P01LogY * q11EdgeS001G013082P01LogY) = N3.frac (1050908988122194149601) (4979328856153587205964001) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G013082P01LogY ^ 2) = (q11EdgeS001G013082P01LogY * q11EdgeS001G013082P01LogY) := pow_two q11EdgeS001G013082P01LogY
  have hBridge10 : (q11EdgeS001G013082P01LogY ^ 2) = N3.frac (1050908988122194149601) (4979328856153587205964001) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4979328856153587205964001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4979328856153587205964001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) * (1050908988122194149601 : Int) * (4979328856153587205964001 : Int) = (1050908988122194149601 : Int) * 1 * 4979328856153587205964001 := rfl
  have hBridge15 : (q11EdgeS001G013082P01LogP0 * (q11EdgeS001G013082P01LogY ^ 2)) = N3.frac (1050908988122194149601) (4979328856153587205964001) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (4979328856153587205964001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (4979328856153587205964001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1050908988122194149601 : Int) * 4979328856153587205964001 = (1050908988122194149601 : Int) * 4979328856153587205964001 := rfl
  have hBridge19 : (q11EdgeS001G013082P01LogP0 * (q11EdgeS001G013082P01LogY ^ 2)) = q11EdgeS001G013082P01LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G013082P01LogY ^ 2) 0 q11EdgeS001G013082P01LogP0 q11EdgeS001G013082P01LogP1 q11EdgeS001G013082P01LogP0_exact hBridge19
theorem q11EdgeS001G013082P01LogP2_exact : (q11EdgeS001G013082P01LogY ^ 2) ^ (2 : Nat) = q11EdgeS001G013082P01LogP2 := by
  have hBridge1 : q11EdgeS001G013082P01LogP2 = N3.frac (1104409701316014004208346437772711568459201) (24793715857723791149161519982861540464343707928001) := rfl
  have hBridge2 : q11EdgeS001G013082P01LogP1 = N3.frac (1050908988122194149601) (4979328856153587205964001) := rfl
  have hBridge3 : q11EdgeS001G013082P01LogY = N3.frac (32417726449) (2231440982001) := rfl
  have hInt4 : (2231440982001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2231440982001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4979328856153587205964001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (32417726449 : Int) * (32417726449 : Int) * (4979328856153587205964001 : Int) = (1050908988122194149601 : Int) * 2231440982001 * 2231440982001 := rfl
  have hBridge8 : (q11EdgeS001G013082P01LogY * q11EdgeS001G013082P01LogY) = N3.frac (1050908988122194149601) (4979328856153587205964001) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G013082P01LogY ^ 2) = (q11EdgeS001G013082P01LogY * q11EdgeS001G013082P01LogY) := pow_two q11EdgeS001G013082P01LogY
  have hBridge10 : (q11EdgeS001G013082P01LogY ^ 2) = N3.frac (1050908988122194149601) (4979328856153587205964001) := hBridge9.trans hBridge8
  have hInt11 : (4979328856153587205964001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4979328856153587205964001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (24793715857723791149161519982861540464343707928001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1050908988122194149601 : Int) * (1050908988122194149601 : Int) * (24793715857723791149161519982861540464343707928001 : Int) = (1104409701316014004208346437772711568459201 : Int) * 4979328856153587205964001 * 4979328856153587205964001 := rfl
  have hBridge15 : (q11EdgeS001G013082P01LogP1 * (q11EdgeS001G013082P01LogY ^ 2)) = N3.frac (1104409701316014004208346437772711568459201) (24793715857723791149161519982861540464343707928001) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (24793715857723791149161519982861540464343707928001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (24793715857723791149161519982861540464343707928001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1104409701316014004208346437772711568459201 : Int) * 24793715857723791149161519982861540464343707928001 = (1104409701316014004208346437772711568459201 : Int) * 24793715857723791149161519982861540464343707928001 := rfl
  have hBridge19 : (q11EdgeS001G013082P01LogP1 * (q11EdgeS001G013082P01LogY ^ 2)) = q11EdgeS001G013082P01LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G013082P01LogY ^ 2) 1 q11EdgeS001G013082P01LogP1 q11EdgeS001G013082P01LogP2 q11EdgeS001G013082P01LogP1_exact hBridge19
theorem q11EdgeS001G013082P01LogP3_exact : (q11EdgeS001G013082P01LogY ^ 2) ^ (3 : Nat) = q11EdgeS001G013082P01LogP3 := by
  have hBridge1 : q11EdgeS001G013082P01LogP3 = N3.frac (1160634081682346949619825837880371016615385796830314960058928801) (123456064821636861290790498280648142226020470314842809826021813613505892001) := rfl
  have hBridge2 : q11EdgeS001G013082P01LogP2 = N3.frac (1104409701316014004208346437772711568459201) (24793715857723791149161519982861540464343707928001) := rfl
  have hBridge3 : q11EdgeS001G013082P01LogY = N3.frac (32417726449) (2231440982001) := rfl
  have hInt4 : (2231440982001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2231440982001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4979328856153587205964001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (32417726449 : Int) * (32417726449 : Int) * (4979328856153587205964001 : Int) = (1050908988122194149601 : Int) * 2231440982001 * 2231440982001 := rfl
  have hBridge8 : (q11EdgeS001G013082P01LogY * q11EdgeS001G013082P01LogY) = N3.frac (1050908988122194149601) (4979328856153587205964001) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G013082P01LogY ^ 2) = (q11EdgeS001G013082P01LogY * q11EdgeS001G013082P01LogY) := pow_two q11EdgeS001G013082P01LogY
  have hBridge10 : (q11EdgeS001G013082P01LogY ^ 2) = N3.frac (1050908988122194149601) (4979328856153587205964001) := hBridge9.trans hBridge8
  have hInt11 : (24793715857723791149161519982861540464343707928001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4979328856153587205964001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (123456064821636861290790498280648142226020470314842809826021813613505892001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1104409701316014004208346437772711568459201 : Int) * (1050908988122194149601 : Int) * (123456064821636861290790498280648142226020470314842809826021813613505892001 : Int) = (1160634081682346949619825837880371016615385796830314960058928801 : Int) * 24793715857723791149161519982861540464343707928001 * 4979328856153587205964001 := rfl
  have hBridge15 : (q11EdgeS001G013082P01LogP2 * (q11EdgeS001G013082P01LogY ^ 2)) = N3.frac (1160634081682346949619825837880371016615385796830314960058928801) (123456064821636861290790498280648142226020470314842809826021813613505892001) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (123456064821636861290790498280648142226020470314842809826021813613505892001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (123456064821636861290790498280648142226020470314842809826021813613505892001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1160634081682346949619825837880371016615385796830314960058928801 : Int) * 123456064821636861290790498280648142226020470314842809826021813613505892001 = (1160634081682346949619825837880371016615385796830314960058928801 : Int) * 123456064821636861290790498280648142226020470314842809826021813613505892001 := rfl
  have hBridge19 : (q11EdgeS001G013082P01LogP2 * (q11EdgeS001G013082P01LogY ^ 2)) = q11EdgeS001G013082P01LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G013082P01LogY ^ 2) 2 q11EdgeS001G013082P01LogP2 q11EdgeS001G013082P01LogP3 q11EdgeS001G013082P01LogP2_exact hBridge19
theorem q11EdgeS001G013082P01LogP4_exact : (q11EdgeS001G013082P01LogY ^ 2) ^ (4 : Nat) = q11EdgeS001G013082P01LogP4 := by
  have hBridge1 : q11EdgeS001G013082P01LogP4 = N3.frac (1219720788360927264898970112945743778645325501722204811133003384464352473685201558401) (614728346033544188633768334134197641761481186771368260133298892790687529503623055404698740599856001) := rfl
  have hBridge2 : q11EdgeS001G013082P01LogP3 = N3.frac (1160634081682346949619825837880371016615385796830314960058928801) (123456064821636861290790498280648142226020470314842809826021813613505892001) := rfl
  have hBridge3 : q11EdgeS001G013082P01LogY = N3.frac (32417726449) (2231440982001) := rfl
  have hInt4 : (2231440982001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2231440982001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4979328856153587205964001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (32417726449 : Int) * (32417726449 : Int) * (4979328856153587205964001 : Int) = (1050908988122194149601 : Int) * 2231440982001 * 2231440982001 := rfl
  have hBridge8 : (q11EdgeS001G013082P01LogY * q11EdgeS001G013082P01LogY) = N3.frac (1050908988122194149601) (4979328856153587205964001) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G013082P01LogY ^ 2) = (q11EdgeS001G013082P01LogY * q11EdgeS001G013082P01LogY) := pow_two q11EdgeS001G013082P01LogY
  have hBridge10 : (q11EdgeS001G013082P01LogY ^ 2) = N3.frac (1050908988122194149601) (4979328856153587205964001) := hBridge9.trans hBridge8
  have hInt11 : (123456064821636861290790498280648142226020470314842809826021813613505892001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4979328856153587205964001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (614728346033544188633768334134197641761481186771368260133298892790687529503623055404698740599856001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1160634081682346949619825837880371016615385796830314960058928801 : Int) * (1050908988122194149601 : Int) * (614728346033544188633768334134197641761481186771368260133298892790687529503623055404698740599856001 : Int) = (1219720788360927264898970112945743778645325501722204811133003384464352473685201558401 : Int) * 123456064821636861290790498280648142226020470314842809826021813613505892001 * 4979328856153587205964001 := rfl
  have hBridge15 : (q11EdgeS001G013082P01LogP3 * (q11EdgeS001G013082P01LogY ^ 2)) = N3.frac (1219720788360927264898970112945743778645325501722204811133003384464352473685201558401) (614728346033544188633768334134197641761481186771368260133298892790687529503623055404698740599856001) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (614728346033544188633768334134197641761481186771368260133298892790687529503623055404698740599856001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (614728346033544188633768334134197641761481186771368260133298892790687529503623055404698740599856001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1219720788360927264898970112945743778645325501722204811133003384464352473685201558401 : Int) * 614728346033544188633768334134197641761481186771368260133298892790687529503623055404698740599856001 = (1219720788360927264898970112945743778645325501722204811133003384464352473685201558401 : Int) * 614728346033544188633768334134197641761481186771368260133298892790687529503623055404698740599856001 := rfl
  have hBridge19 : (q11EdgeS001G013082P01LogP3 * (q11EdgeS001G013082P01LogY ^ 2)) = q11EdgeS001G013082P01LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G013082P01LogY ^ 2) 3 q11EdgeS001G013082P01LogP3 q11EdgeS001G013082P01LogP4 q11EdgeS001G013082P01LogP3_exact hBridge19
theorem q11EdgeS001G013082P01LogP5_exact : (q11EdgeS001G013082P01LogY ^ 2) ^ (5 : Nat) = q11EdgeS001G013082P01LogP5 := by
  have hBridge1 : q11EdgeS001G013082P01LogP5 = N3.frac (1281815539487986995181009409428201803455575116029476448673299198003155746065488205736301743195090132348001) (3060934592100394131509393510654395972474412761181237285276256633973892862246818249957435268637911687693001753233068989820001) := rfl
  have hBridge2 : q11EdgeS001G013082P01LogP4 = N3.frac (1219720788360927264898970112945743778645325501722204811133003384464352473685201558401) (614728346033544188633768334134197641761481186771368260133298892790687529503623055404698740599856001) := rfl
  have hBridge3 : q11EdgeS001G013082P01LogY = N3.frac (32417726449) (2231440982001) := rfl
  have hInt4 : (2231440982001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2231440982001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4979328856153587205964001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (32417726449 : Int) * (32417726449 : Int) * (4979328856153587205964001 : Int) = (1050908988122194149601 : Int) * 2231440982001 * 2231440982001 := rfl
  have hBridge8 : (q11EdgeS001G013082P01LogY * q11EdgeS001G013082P01LogY) = N3.frac (1050908988122194149601) (4979328856153587205964001) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G013082P01LogY ^ 2) = (q11EdgeS001G013082P01LogY * q11EdgeS001G013082P01LogY) := pow_two q11EdgeS001G013082P01LogY
  have hBridge10 : (q11EdgeS001G013082P01LogY ^ 2) = N3.frac (1050908988122194149601) (4979328856153587205964001) := hBridge9.trans hBridge8
  have hInt11 : (614728346033544188633768334134197641761481186771368260133298892790687529503623055404698740599856001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4979328856153587205964001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (3060934592100394131509393510654395972474412761181237285276256633973892862246818249957435268637911687693001753233068989820001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1219720788360927264898970112945743778645325501722204811133003384464352473685201558401 : Int) * (1050908988122194149601 : Int) * (3060934592100394131509393510654395972474412761181237285276256633973892862246818249957435268637911687693001753233068989820001 : Int) = (1281815539487986995181009409428201803455575116029476448673299198003155746065488205736301743195090132348001 : Int) * 614728346033544188633768334134197641761481186771368260133298892790687529503623055404698740599856001 * 4979328856153587205964001 := rfl
  have hBridge15 : (q11EdgeS001G013082P01LogP4 * (q11EdgeS001G013082P01LogY ^ 2)) = N3.frac (1281815539487986995181009409428201803455575116029476448673299198003155746065488205736301743195090132348001) (3060934592100394131509393510654395972474412761181237285276256633973892862246818249957435268637911687693001753233068989820001) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (3060934592100394131509393510654395972474412761181237285276256633973892862246818249957435268637911687693001753233068989820001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (3060934592100394131509393510654395972474412761181237285276256633973892862246818249957435268637911687693001753233068989820001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1281815539487986995181009409428201803455575116029476448673299198003155746065488205736301743195090132348001 : Int) * 3060934592100394131509393510654395972474412761181237285276256633973892862246818249957435268637911687693001753233068989820001 = (1281815539487986995181009409428201803455575116029476448673299198003155746065488205736301743195090132348001 : Int) * 3060934592100394131509393510654395972474412761181237285276256633973892862246818249957435268637911687693001753233068989820001 := rfl
  have hBridge19 : (q11EdgeS001G013082P01LogP4 * (q11EdgeS001G013082P01LogY ^ 2)) = q11EdgeS001G013082P01LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G013082P01LogY ^ 2) 4 q11EdgeS001G013082P01LogP4 q11EdgeS001G013082P01LogP5 q11EdgeS001G013082P01LogP4_exact hBridge19
theorem q11EdgeS001G013082P01LogP6_exact : (q11EdgeS001G013082P01LogY ^ 2) ^ (6 : Nat) = q11EdgeS001G013082P01LogP6 := by
  have hBridge1 : q11EdgeS001G013082P01LogP6 = N3.frac (1347071471562624811055917081112159945779131699184388217330689581089599346079098125721101692758630779119081722093798523587297601) (15241399941244202539637040564436879532707758435444321822226633698486476513156370025289883733133614373765162268683828256636409388085915145942675784001) := rfl
  have hBridge2 : q11EdgeS001G013082P01LogP5 = N3.frac (1281815539487986995181009409428201803455575116029476448673299198003155746065488205736301743195090132348001) (3060934592100394131509393510654395972474412761181237285276256633973892862246818249957435268637911687693001753233068989820001) := rfl
  have hBridge3 : q11EdgeS001G013082P01LogY = N3.frac (32417726449) (2231440982001) := rfl
  have hInt4 : (2231440982001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2231440982001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4979328856153587205964001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (32417726449 : Int) * (32417726449 : Int) * (4979328856153587205964001 : Int) = (1050908988122194149601 : Int) * 2231440982001 * 2231440982001 := rfl
  have hBridge8 : (q11EdgeS001G013082P01LogY * q11EdgeS001G013082P01LogY) = N3.frac (1050908988122194149601) (4979328856153587205964001) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G013082P01LogY ^ 2) = (q11EdgeS001G013082P01LogY * q11EdgeS001G013082P01LogY) := pow_two q11EdgeS001G013082P01LogY
  have hBridge10 : (q11EdgeS001G013082P01LogY ^ 2) = N3.frac (1050908988122194149601) (4979328856153587205964001) := hBridge9.trans hBridge8
  have hInt11 : (3060934592100394131509393510654395972474412761181237285276256633973892862246818249957435268637911687693001753233068989820001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4979328856153587205964001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (15241399941244202539637040564436879532707758435444321822226633698486476513156370025289883733133614373765162268683828256636409388085915145942675784001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1281815539487986995181009409428201803455575116029476448673299198003155746065488205736301743195090132348001 : Int) * (1050908988122194149601 : Int) * (15241399941244202539637040564436879532707758435444321822226633698486476513156370025289883733133614373765162268683828256636409388085915145942675784001 : Int) = (1347071471562624811055917081112159945779131699184388217330689581089599346079098125721101692758630779119081722093798523587297601 : Int) * 3060934592100394131509393510654395972474412761181237285276256633973892862246818249957435268637911687693001753233068989820001 * 4979328856153587205964001 := rfl
  have hBridge15 : (q11EdgeS001G013082P01LogP5 * (q11EdgeS001G013082P01LogY ^ 2)) = N3.frac (1347071471562624811055917081112159945779131699184388217330689581089599346079098125721101692758630779119081722093798523587297601) (15241399941244202539637040564436879532707758435444321822226633698486476513156370025289883733133614373765162268683828256636409388085915145942675784001) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (15241399941244202539637040564436879532707758435444321822226633698486476513156370025289883733133614373765162268683828256636409388085915145942675784001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (15241399941244202539637040564436879532707758435444321822226633698486476513156370025289883733133614373765162268683828256636409388085915145942675784001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1347071471562624811055917081112159945779131699184388217330689581089599346079098125721101692758630779119081722093798523587297601 : Int) * 15241399941244202539637040564436879532707758435444321822226633698486476513156370025289883733133614373765162268683828256636409388085915145942675784001 = (1347071471562624811055917081112159945779131699184388217330689581089599346079098125721101692758630779119081722093798523587297601 : Int) * 15241399941244202539637040564436879532707758435444321822226633698486476513156370025289883733133614373765162268683828256636409388085915145942675784001 := rfl
  have hBridge19 : (q11EdgeS001G013082P01LogP5 * (q11EdgeS001G013082P01LogY ^ 2)) = q11EdgeS001G013082P01LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G013082P01LogY ^ 2) 5 q11EdgeS001G013082P01LogP5 q11EdgeS001G013082P01LogP6 q11EdgeS001G013082P01LogP5_exact hBridge19
def q11EdgeS001G013082P01LogPositive : QI := ⟨((389048947123 : Rat) / 274877906944), ((778097894247 : Rat) / 549755813888)⟩
theorem q11EdgeS001G013082P01LogPositive_exact : logPos q11EdgeS001G013082P01LogArgument q11EdgeS001G013082P01LogK = q11EdgeS001G013082P01LogPositive := by
  refine q11LogPos082_exact q11EdgeS001G013082P01LogArgument q11EdgeS001G013082P01LogK q11EdgeS001G013082P01LogDown q11EdgeS001G013082P01LogUp q11EdgeS001G013082P01LogY q11EdgeS001G013082P01LogH0 q11EdgeS001G013082P01LogP6 q11EdgeS001G013082P01LogPositive
    q11EdgeS001G013082P01LogDown_exact q11EdgeS001G013082P01LogUp_exact q11EdgeS001G013082P01LogY_exact q11EdgeS001G013082P01LogH0_exact q11EdgeS001G013082P01LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G013082P01LogDown = N3.frac (1131929354225) (1099511627776) := rfl
  have hBridge5 : q11EdgeS001G013082P01LogUp = N3.frac (565964677113) (549755813888) := rfl
  have hBridge6 : q11EdgeS001G013082P01LogY = N3.frac (32417726449) (2231440982001) := rfl
  have hBridge7 : q11EdgeS001G013082P01LogH0 = N3.frac (168363247830529816586322376357547782951570892404595019721861502326784450011617251061733694520364444585301881480951422990717716) (168351402565521677233016643085991778486092701864968050690194114868564107423575003747658939775085142823115096427818794440100055) := rfl
  have hBridge8 : q11EdgeS001G013082P01LogP6 = N3.frac (1347071471562624811055917081112159945779131699184388217330689581089599346079098125721101692758630779119081722093798523587297601) (15241399941244202539637040564436879532707758435444321822226633698486476513156370025289883733133614373765162268683828256636409388085915145942675784001) := rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt11 : (0 : Int) * 1099511627776 < (1131929354225 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1131929354224 rfl
  have hBridge12 : (0 : Rat) < q11EdgeS001G013082P01LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt14 : 0 < (2231440982001 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2231440982000 rfl
  have hInt15 : (0 : Int) * 2231440982001 ≤ (32417726449 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 32417726449 rfl
  have hBridge16 : (0 : Rat) ≤ q11EdgeS001G013082P01LogY := by simpa only [hBridge1, hBridge6] using N3.le hInt13 hInt14 hInt15
  have hInt17 : (2231440982001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (168351402565521677233016643085991778486092701864968050690194114868564107423575003747658939775085142823115096427818794440100055 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (375666219062053362189695222547382021272019163771083631132617501503619686914084260420753319776542509174597288214739777879900825701894110055 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (32417726449 : Int) * (168363247830529816586322376357547782951570892404595019721861502326784450011617251061733694520364444585301881480951422990717716 : Int) * (375666219062053362189695222547382021272019163771083631132617501503619686914084260420753319776542509174597288214739777879900825701894110055 : Int) = (5457953712235308304833541791686609044170451004802973179971066247493875306263522917008637720647304824352135639934502234770376383466070484 : Int) * 2231440982001 * 168351402565521677233016643085991778486092701864968050690194114868564107423575003747658939775085142823115096427818794440100055 := rfl
  have hBridge21 : (q11EdgeS001G013082P01LogY * q11EdgeS001G013082P01LogH0) = N3.frac (5457953712235308304833541791686609044170451004802973179971066247493875306263522917008637720647304824352135639934502234770376383466070484) (375666219062053362189695222547382021272019163771083631132617501503619686914084260420753319776542509174597288214739777879900825701894110055) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (375666219062053362189695222547382021272019163771083631132617501503619686914084260420753319776542509174597288214739777879900825701894110055 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (375666219062053362189695222547382021272019163771083631132617501503619686914084260420753319776542509174597288214739777879900825701894110055 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (2 : Int) * (5457953712235308304833541791686609044170451004802973179971066247493875306263522917008637720647304824352135639934502234770376383466070484 : Int) * (375666219062053362189695222547382021272019163771083631132617501503619686914084260420753319776542509174597288214739777879900825701894110055 : Int) = (10915907424470616609667083583373218088340902009605946359942132494987750612527045834017275441294609648704271279869004469540752766932140968 : Int) * 1 * 375666219062053362189695222547382021272019163771083631132617501503619686914084260420753319776542509174597288214739777879900825701894110055 := rfl
  have hBridge26 : ((2 : Rat) * (q11EdgeS001G013082P01LogY * q11EdgeS001G013082P01LogH0)) = N3.frac (10915907424470616609667083583373218088340902009605946359942132494987750612527045834017275441294609648704271279869004469540752766932140968) (375666219062053362189695222547382021272019163771083631132617501503619686914084260420753319776542509174597288214739777879900825701894110055) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge21).trans (N3.mul hInt22 hInt23 hInt24 hInt25)
  have hInt27 : (2231440982001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (15241399941244202539637040564436879532707758435444321822226633698486476513156370025289883733133614373765162268683828256636409388085915145942675784001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (34010284451959947016795815923220501782045538481739368851748873248527181697936072725301379362154788279136982344594954734776781210161090003019083682304754004766001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (32417726449 : Int) * (1347071471562624811055917081112159945779131699184388217330689581089599346079098125721101692758630779119081722093798523587297601 : Int) * (34010284451959947016795815923220501782045538481739368851748873248527181697936072725301379362154788279136982344594954734776781210161090003019083682304754004766001 : Int) = (43668994472369053697231030778320545809802563596904053640845055812297034960201483756255285542760136781274132462912600056973087800371948849 : Int) * 2231440982001 * 15241399941244202539637040564436879532707758435444321822226633698486476513156370025289883733133614373765162268683828256636409388085915145942675784001 := rfl
  have hBridge31 : (q11EdgeS001G013082P01LogY * q11EdgeS001G013082P01LogP6) = N3.frac (43668994472369053697231030778320545809802563596904053640845055812297034960201483756255285542760136781274132462912600056973087800371948849) (34010284451959947016795815923220501782045538481739368851748873248527181697936072725301379362154788279136982344594954734776781210161090003019083682304754004766001) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge8).trans (N3.mul hInt27 hInt28 hInt29 hInt30)
  have hInt32 : (2231440982001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (2231440982001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (4979328856153587205964001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (32417726449 : Int) * (32417726449 : Int) * (4979328856153587205964001 : Int) = (1050908988122194149601 : Int) * 2231440982001 * 2231440982001 := rfl
  have hBridge36 : (q11EdgeS001G013082P01LogY * q11EdgeS001G013082P01LogY) = N3.frac (1050908988122194149601) (4979328856153587205964001) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt32 hInt33 hInt34 hInt35)
  have hBridge37 : (q11EdgeS001G013082P01LogY ^ 2) = (q11EdgeS001G013082P01LogY * q11EdgeS001G013082P01LogY) := pow_two q11EdgeS001G013082P01LogY
  have hBridge38 : (q11EdgeS001G013082P01LogY ^ 2) = N3.frac (1050908988122194149601) (4979328856153587205964001) := hBridge37.trans hBridge36
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (4979328856153587205964001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (4979328856153587205964001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((1 : Int) * 4979328856153587205964001 - (1050908988122194149601 : Int) * 1) * (4979328856153587205964001 : Int) = (4978277947165465011814400 : Int) * 1 * 4979328856153587205964001 := rfl
  have hBridge43 : ((1 : Rat) - (q11EdgeS001G013082P01LogY ^ 2)) = N3.frac (4978277947165465011814400) (4979328856153587205964001) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge38).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (34010284451959947016795815923220501782045538481739368851748873248527181697936072725301379362154788279136982344594954734776781210161090003019083682304754004766001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (4979328856153587205964001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (34003106433666379870937036274915095297009376265027850912903961847348331537798596338400810439979592285522117817709101768181869352180903020455666930503788160614400 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (4978277947165465011814400 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt48 : (43668994472369053697231030778320545809802563596904053640845055812297034960201483756255285542760136781274132462912600056973087800371948849 : Int) * 4979328856153587205964001 * (34003106433666379870937036274915095297009376265027850912903961847348331537798596338400810439979592285522117817709101768181869352180903020455666930503788160614400 : Int) = (43668994472369053697231030778320545809802563596904053640845055812297034960201483756255285542760136781274132462912600056973087800371948849 : Int) * 34010284451959947016795815923220501782045538481739368851748873248527181697936072725301379362154788279136982344594954734776781210161090003019083682304754004766001 * (4978277947165465011814400 : Int) := rfl
  have hBridge49 : ((q11EdgeS001G013082P01LogY * q11EdgeS001G013082P01LogP6) / ((1 : Rat) - (q11EdgeS001G013082P01LogY ^ 2))) = N3.frac (43668994472369053697231030778320545809802563596904053640845055812297034960201483756255285542760136781274132462912600056973087800371948849) (34003106433666379870937036274915095297009376265027850912903961847348331537798596338400810439979592285522117817709101768181869352180903020455666930503788160614400) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge31 hBridge43).trans (N3.div hInt44 hInt47 hInt45 hInt46 hInt48)
  have hInt50 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (34003106433666379870937036274915095297009376265027850912903961847348331537798596338400810439979592285522117817709101768181869352180903020455666930503788160614400 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt52 : (17001553216833189935468518137457547648504688132513925456451980923674165768899298169200405219989796142761058908854550884090934676090451510227833465251894080307200 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt53 : (2 : Int) * (43668994472369053697231030778320545809802563596904053640845055812297034960201483756255285542760136781274132462912600056973087800371948849 : Int) * (17001553216833189935468518137457547648504688132513925456451980923674165768899298169200405219989796142761058908854550884090934676090451510227833465251894080307200 : Int) = (43668994472369053697231030778320545809802563596904053640845055812297034960201483756255285542760136781274132462912600056973087800371948849 : Int) * 1 * 34003106433666379870937036274915095297009376265027850912903961847348331537798596338400810439979592285522117817709101768181869352180903020455666930503788160614400 := rfl
  have hBridge54 : ((2 : Rat) * ((q11EdgeS001G013082P01LogY * q11EdgeS001G013082P01LogP6) / ((1 : Rat) - (q11EdgeS001G013082P01LogY ^ 2)))) = N3.frac (43668994472369053697231030778320545809802563596904053640845055812297034960201483756255285542760136781274132462912600056973087800371948849) (17001553216833189935468518137457547648504688132513925456451980923674165768899298169200405219989796142761058908854550884090934676090451510227833465251894080307200) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge49).trans (N3.mul hInt50 hInt51 hInt52 hInt53)
  have hInt55 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge56 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt55
  have hBridge57 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge56, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge58 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge56, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge60 : (q11EdgeS001G013082P01LogK : Rat) = (2 : Rat) := by simp only [q11EdgeS001G013082P01LogK, Int.cast_ofNat]
  have hBridge61 : (q11EdgeS001G013082P01LogK : Rat) = N3.frac (2) (1) := hBridge60.trans hBridge59
  have hInt62 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt63 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt64 : (0 : Int) * 1 ≤ (2 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hBridge65 : (0 : Rat) ≤ (q11EdgeS001G013082P01LogK : Rat) := by simpa only [hBridge1, hBridge61] using N3.le hInt62 hInt63 hInt64
  have hInt66 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt67 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt68 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : ((565964677113 : Int) * 1099511627776 - (1131929354225 : Int) * 549755813888) * (1099511627776 : Int) = (1 : Int) * 549755813888 * 1099511627776 := rfl
  have hBridge70 : (q11EdgeS001G013082P01LogUp - q11EdgeS001G013082P01LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt66 hInt67 hInt68 hInt69)
  have hInt71 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt72 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt73 : (1131929354225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (1131929354225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (1 : Int) * 1099511627776 * (1131929354225 : Int) = (1 : Int) * 1099511627776 * (1131929354225 : Int) := rfl
  have hBridge76 : ((q11EdgeS001G013082P01LogUp - q11EdgeS001G013082P01LogDown) / q11EdgeS001G013082P01LogDown) = N3.frac (1) (1131929354225) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge70 hBridge4).trans (N3.div hInt71 hInt74 hInt72 hInt73 hInt75)
  have hInt77 : (375666219062053362189695222547382021272019163771083631132617501503619686914084260420753319776542509174597288214739777879900825701894110055 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt78 : (17001553216833189935468518137457547648504688132513925456451980923674165768899298169200405219989796142761058908854550884090934676090451510227833465251894080307200 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt79 : (62339028461721696430051233170677674711183856485884393340323930053471941152630759953734819139962585856790549332466686575000093812331655537502056039256944961126400 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt80 : ((10915907424470616609667083583373218088340902009605946359942132494987750612527045834017275441294609648704271279869004469540752766932140968 : Int) * 17001553216833189935468518137457547648504688132513925456451980923674165768899298169200405219989796142761058908854550884090934676090451510227833465251894080307200 - (43668994472369053697231030778320545809802563596904053640845055812297034960201483756255285542760136781274132462912600056973087800371948849 : Int) * 375666219062053362189695222547382021272019163771083631132617501503619686914084260420753319776542509174597288214739777879900825701894110055) * (62339028461721696430051233170677674711183856485884393340323930053471941152630759953734819139962585856790549332466686575000093812331655537502056039256944961126400 : Int) = (1811414040151394652278255762616829458069198556583850826587998824356342169725403985476404684938040832107073810500717162182949666542117163400202061708505511265527 : Int) * 375666219062053362189695222547382021272019163771083631132617501503619686914084260420753319776542509174597288214739777879900825701894110055 * 17001553216833189935468518137457547648504688132513925456451980923674165768899298169200405219989796142761058908854550884090934676090451510227833465251894080307200 := rfl
  have hBridge81 : (((2 : Rat) * (q11EdgeS001G013082P01LogY * q11EdgeS001G013082P01LogH0)) - ((2 : Rat) * ((q11EdgeS001G013082P01LogY * q11EdgeS001G013082P01LogP6) / ((1 : Rat) - (q11EdgeS001G013082P01LogY ^ 2))))) = N3.frac (1811414040151394652278255762616829458069198556583850826587998824356342169725403985476404684938040832107073810500717162182949666542117163400202061708505511265527) (62339028461721696430051233170677674711183856485884393340323930053471941152630759953734819139962585856790549332466686575000093812331655537502056039256944961126400) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge26 hBridge54).trans (N3.sub hInt77 hInt78 hInt79 hInt80)
  have hInt82 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt83 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt84 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt85 : (2 : Int) * (693147180559945309417 : Int) * (500000000000000000000 : Int) = (693147180559945309417 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge86 : ((q11EdgeS001G013082P01LogK : Rat) * L2.lo) = N3.frac (693147180559945309417) (500000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge61 hBridge57).trans (N3.mul hInt82 hInt83 hInt84 hInt85)
  have hInt87 : (62339028461721696430051233170677674711183856485884393340323930053471941152630759953734819139962585856790549332466686575000093812331655537502056039256944961126400 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (1189022607073244026757263816274217123244931344716728083425978280133665869763007353853889830397845952163516031884511691570283771750100241422692414078844928000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt90 : ((1811414040151394652278255762616829458069198556583850826587998824356342169725403985476404684938040832107073810500717162182949666542117163400202061708505511265527 : Int) * 500000000000000000000 + (693147180559945309417 : Int) * 62339028461721696430051233170677674711183856485884393340323930053471941152630759953734819139962585856790549332466686575000093812331655537502056039256944961126400) * (1189022607073244026757263816274217123244931344716728083425978280133665869763007353853889830397845952163516031884511691570283771750100241422692414078844928000000000000000000000 : Int) = (1682885316359110860145535745893603733023320327786839412441794232829990901975077601614527481193161316539332351420766335335773848614020627929729896882538744622350342886965220827 : Int) * 62339028461721696430051233170677674711183856485884393340323930053471941152630759953734819139962585856790549332466686575000093812331655537502056039256944961126400 * 500000000000000000000 := rfl
  have hBridge91 : ((((2 : Rat) * (q11EdgeS001G013082P01LogY * q11EdgeS001G013082P01LogH0)) - ((2 : Rat) * ((q11EdgeS001G013082P01LogY * q11EdgeS001G013082P01LogP6) / ((1 : Rat) - (q11EdgeS001G013082P01LogY ^ 2))))) + ((q11EdgeS001G013082P01LogK : Rat) * L2.lo)) = N3.frac (1682885316359110860145535745893603733023320327786839412441794232829990901975077601614527481193161316539332351420766335335773848614020627929729896882538744622350342886965220827) (1189022607073244026757263816274217123244931344716728083425978280133665869763007353853889830397845952163516031884511691570283771750100241422692414078844928000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge81 hBridge86).trans (N3.add hInt87 hInt88 hInt89 hInt90)
  have hInt92 : (375666219062053362189695222547382021272019163771083631132617501503619686914084260420753319776542509174597288214739777879900825701894110055 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (17001553216833189935468518137457547648504688132513925456451980923674165768899298169200405219989796142761058908854550884090934676090451510227833465251894080307200 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (187017085385165089290153699512033024133551569457653180020971790160415823457892279861204457419887757570371647997400059725000281436994966612506168117770834883379200 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt95 : ((10915907424470616609667083583373218088340902009605946359942132494987750612527045834017275441294609648704271279869004469540752766932140968 : Int) * 17001553216833189935468518137457547648504688132513925456451980923674165768899298169200405219989796142761058908854550884090934676090451510227833465251894080307200 + (43668994472369053697231030778320545809802563596904053640845055812297034960201483756255285542760136781274132462912600056973087800371948849 : Int) * 375666219062053362189695222547382021272019163771083631132617501503619686914084260420753319776542509174597288214739777879900825701894110055) * (187017085385165089290153699512033024133551569457653180020971790160415823457892279861204457419887757570371647997400059725000281436994966612506168117770834883379200 : Int) = (5434242120454183956835728005728880493388934752428675531771812129468158398356310547657084589583246928963859047784092209558037030540535567401859593057124716671259 : Int) * 375666219062053362189695222547382021272019163771083631132617501503619686914084260420753319776542509174597288214739777879900825701894110055 * 17001553216833189935468518137457547648504688132513925456451980923674165768899298169200405219989796142761058908854550884090934676090451510227833465251894080307200 := rfl
  have hBridge96 : (((2 : Rat) * (q11EdgeS001G013082P01LogY * q11EdgeS001G013082P01LogH0)) + ((2 : Rat) * ((q11EdgeS001G013082P01LogY * q11EdgeS001G013082P01LogP6) / ((1 : Rat) - (q11EdgeS001G013082P01LogY ^ 2))))) = N3.frac (5434242120454183956835728005728880493388934752428675531771812129468158398356310547657084589583246928963859047784092209558037030540535567401859593057124716671259) (187017085385165089290153699512033024133551569457653180020971790160415823457892279861204457419887757570371647997400059725000281436994966612506168117770834883379200) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge26 hBridge54).trans (N3.add hInt92 hInt93 hInt94 hInt95)
  have hInt97 : (187017085385165089290153699512033024133551569457653180020971790160415823457892279861204457419887757570371647997400059725000281436994966612506168117770834883379200 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (1131929354225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (187017085385165089290153699512033024133551569457653180020971790160415823457892279861204457419887757570371647997400059725000281436994966612506168117770834883379200 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt100 : ((5434242120454183956835728005728880493388934752428675531771812129468158398356310547657084589583246928963859047784092209558037030540535567401859593057124716671259 : Int) * 1131929354225 + (1 : Int) * 187017085385165089290153699512033024133551569457653180020971790160415823457892279861204457419887757570371647997400059725000281436994966612506168117770834883379200) * (187017085385165089290153699512033024133551569457653180020971790160415823457892279861204457419887757570371647997400059725000281436994966612506168117770834883379200 : Int) = (5434242120619403707244277482614546687723495785827121471307896325430579606198642951463062298157504358275723890521620560979742612225730141442234013326308692226331 : Int) * 187017085385165089290153699512033024133551569457653180020971790160415823457892279861204457419887757570371647997400059725000281436994966612506168117770834883379200 * 1131929354225 := rfl
  have hBridge101 : ((((2 : Rat) * (q11EdgeS001G013082P01LogY * q11EdgeS001G013082P01LogH0)) + ((2 : Rat) * ((q11EdgeS001G013082P01LogY * q11EdgeS001G013082P01LogP6) / ((1 : Rat) - (q11EdgeS001G013082P01LogY ^ 2))))) + ((q11EdgeS001G013082P01LogUp - q11EdgeS001G013082P01LogDown) / q11EdgeS001G013082P01LogDown)) = N3.frac (5434242120619403707244277482614546687723495785827121471307896325430579606198642951463062298157504358275723890521620560979742612225730141442234013326308692226331) (187017085385165089290153699512033024133551569457653180020971790160415823457892279861204457419887757570371647997400059725000281436994966612506168117770834883379200) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge96 hBridge76).trans (N3.add hInt97 hInt98 hInt99 hInt100)
  have hInt102 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (250000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt105 : (2 : Int) * (693147180559945309418 : Int) * (250000000000000000000 : Int) = (346573590279972654709 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge106 : ((q11EdgeS001G013082P01LogK : Rat) * L2.hi) = N3.frac (346573590279972654709) (250000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge61 hBridge58).trans (N3.mul hInt102 hInt103 hInt104 hInt105)
  have hInt107 : (187017085385165089290153699512033024133551569457653180020971790160415823457892279861204457419887757570371647997400059725000281436994966612506168117770834883379200 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (250000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (3567067821219732080271791448822651369734794034150184250277934840400997609289022061561669491193537856490548095653535074710851315250300724268077242236534784000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt110 : ((5434242120619403707244277482614546687723495785827121471307896325430579606198642951463062298157504358275723890521620560979742612225730141442234013326308692226331 : Int) * 250000000000000000000 + (346573590279972654709 : Int) * 187017085385165089290153699512033024133551569457653180020971790160415823457892279861204457419887757570371647997400059725000281436994966612506168117770834883379200) * (3567067821219732080271791448822651369734794034150184250277934840400997609289022061561669491193537856490548095653535074710851315250300724268077242236534784000000000000000000000 : Int) = (5048655949080483897094313390893060735433490332021934005754395054128035363416237263754613783039078035724810701987580618204656539368409592885938584215174180866691728738630450799 : Int) * 187017085385165089290153699512033024133551569457653180020971790160415823457892279861204457419887757570371647997400059725000281436994966612506168117770834883379200 * 250000000000000000000 := rfl
  have hBridge111 : (((((2 : Rat) * (q11EdgeS001G013082P01LogY * q11EdgeS001G013082P01LogH0)) + ((2 : Rat) * ((q11EdgeS001G013082P01LogY * q11EdgeS001G013082P01LogP6) / ((1 : Rat) - (q11EdgeS001G013082P01LogY ^ 2))))) + ((q11EdgeS001G013082P01LogUp - q11EdgeS001G013082P01LogDown) / q11EdgeS001G013082P01LogDown)) + ((q11EdgeS001G013082P01LogK : Rat) * L2.hi)) = N3.frac (5048655949080483897094313390893060735433490332021934005754395054128035363416237263754613783039078035724810701987580618204656539368409592885938584215174180866691728738630450799) (3567067821219732080271791448822651369734794034150184250277934840400997609289022061561669491193537856490548095653535074710851315250300724268077242236534784000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge101 hBridge106).trans (N3.add hInt107 hInt108 hInt109 hInt110)
  have hInt112 : 0 < (1189022607073244026757263816274217123244931344716728083425978280133665869763007353853889830397845952163516031884511691570283771750100241422692414078844928000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt113 : (1556195788492 : Int) * 1189022607073244026757263816274217123244931344716728083425978280133665869763007353853889830397845952163516031884511691570283771750100241422692414078844928000000000000000000000 ≤ (1682885316359110860145535745893603733023320327786839412441794232829990901975077601614527481193161316539332351420766335335773848614020627929729896882538744622350342886965220827 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1174218990808181771754210405027183739323167754738377423876218351575816931258616958501994242063160285303775108768507999375022170232586676317758385553023322598873124194066890752 rfl
  have hInt114 : (1682885316359110860145535745893603733023320327786839412441794232829990901975077601614527481193161316539332351420766335335773848614020627929729896882538744622350342886965220827 : Int) * 1099511627776 < ((1556195788492 : Int)+1) * 1189022607073244026757263816274217123244931344716728083425978280133665869763007353853889830397845952163516031884511691570283771750100241422692414078844928000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 14803616265062255003053411247033383921763589978350659549759928557848938504390395351895588334685666859740923116003692195261601517513565104934028525821605401126875805933109247 rfl
  have hBridge115 : (rdn ((((2 : Rat) * (q11EdgeS001G013082P01LogY * q11EdgeS001G013082P01LogH0)) - ((2 : Rat) * ((q11EdgeS001G013082P01LogY * q11EdgeS001G013082P01LogP6) / ((1 : Rat) - (q11EdgeS001G013082P01LogY ^ 2))))) + ((q11EdgeS001G013082P01LogK : Rat) * L2.lo))) = N3.frac (1556195788492) 1099511627776 := root129_rdn_cert (1556195788492 : Int) hInt112 hBridge91 hInt113 hInt114
  have hInt116 : 0 < (3567067821219732080271791448822651369734794034150184250277934840400997609289022061561669491193537856490548095653535074710851315250300724268077242236534784000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt117 : ((1556195788494 : Int)-1) * 3567067821219732080271791448822651369734794034150184250277934840400997609289022061561669491193537856490548095653535074710851315250300724268077242236534784000000000000000000000 < (5048655949080483897094313390893060735433490332021934005754395054128035363416237263754613783039078035724810701987580618204656539368409592885938584215174180866691728738630450799 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 3420498459156929567682578716024357675297007460162193472973203855341125879029005226112227030521723414537402325745363784735207168582357940677812045202216613407006210929169793023 rfl
  have hInt118 : (5048655949080483897094313390893060735433490332021934005754395054128035363416237263754613783039078035724810701987580618204656539368409592885938584215174180866691728738630450799 : Int) * 1099511627776 ≤ (1556195788494 : Int) * 3567067821219732080271791448822651369734794034150184250277934840400997609289022061561669491193537856490548095653535074710851315250300724268077242236534784000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 146569362062802512589212732798293694437786573987990777304730985059871730260016835449442460671814441953145769908171289975644146667942783590265197034318170592993789070830206976 rfl
  have hBridge119 : (rup (((((2 : Rat) * (q11EdgeS001G013082P01LogY * q11EdgeS001G013082P01LogH0)) + ((2 : Rat) * ((q11EdgeS001G013082P01LogY * q11EdgeS001G013082P01LogP6) / ((1 : Rat) - (q11EdgeS001G013082P01LogY ^ 2))))) + ((q11EdgeS001G013082P01LogUp - q11EdgeS001G013082P01LogDown) / q11EdgeS001G013082P01LogDown)) + ((q11EdgeS001G013082P01LogK : Rat) * L2.hi))) = N3.frac (1556195788494) 1099511627776 := root129_rup_cert (1556195788494 : Int) hInt116 hBridge111 hInt117 hInt118
  have hBridge120 : q11EdgeS001G013082P01LogPositive.lo = N3.frac (389048947123) (274877906944) := rfl
  have hBridge121 : q11EdgeS001G013082P01LogPositive.hi = N3.frac (778097894247) (549755813888) := rfl
  have hInt122 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt123 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt124 : (1556195788492 : Int) * 274877906944 = (389048947123 : Int) * 1099511627776 := rfl
  have hBridge125 : (rdn ((((2 : Rat) * (q11EdgeS001G013082P01LogY * q11EdgeS001G013082P01LogH0)) - ((2 : Rat) * ((q11EdgeS001G013082P01LogY * q11EdgeS001G013082P01LogP6) / ((1 : Rat) - (q11EdgeS001G013082P01LogY ^ 2))))) + ((q11EdgeS001G013082P01LogK : Rat) * L2.lo))) = q11EdgeS001G013082P01LogPositive.lo := by simpa only [hBridge115, hBridge120] using N3.eq hInt122 hInt123 hInt124
  have hInt126 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt127 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt128 : (1556195788494 : Int) * 549755813888 = (778097894247 : Int) * 1099511627776 := rfl
  have hBridge129 : (rup (((((2 : Rat) * (q11EdgeS001G013082P01LogY * q11EdgeS001G013082P01LogH0)) + ((2 : Rat) * ((q11EdgeS001G013082P01LogY * q11EdgeS001G013082P01LogP6) / ((1 : Rat) - (q11EdgeS001G013082P01LogY ^ 2))))) + ((q11EdgeS001G013082P01LogUp - q11EdgeS001G013082P01LogDown) / q11EdgeS001G013082P01LogDown)) + ((q11EdgeS001G013082P01LogK : Rat) * L2.hi))) = q11EdgeS001G013082P01LogPositive.hi := by simpa only [hBridge119, hBridge121] using N3.eq hInt126 hInt127 hInt128
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge65, abs_of_nonneg hBridge16]
  exact ⟨hBridge125, hBridge129⟩
def q11EdgeS001G013082P01LogValue : QI := ⟨((389048947123 : Rat) / 274877906944), ((778097894247 : Rat) / 549755813888)⟩
theorem q11EdgeS001G013082P01LogValue_exact : logI q11EdgeS001G013082P01LogArgument = q11EdgeS001G013082P01LogValue := by
  refine q11LogI082_exact q11EdgeS001G013082P01LogArgument q11EdgeS001G013082P01LogK q11EdgeS001G013082P01LogPositive q11EdgeS001G013082P01LogValue q11EdgeS001G013082P01LogK_exact q11EdgeS001G013082P01LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G013082P01LogArgument = N3.frac (6304671849530725657633068524961860682689) (1531027528793250408124951329468006250000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (1531027528793250408124951329468006250000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1531027528793250408124951329468006249999 rfl
  have hInt7 : (0 : Int) * 1531027528793250408124951329468006250000 < (6304671849530725657633068524961860682689 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 6304671849530725657633068524961860682688 rfl
  have hBridge8 : (0 : Rat) < q11EdgeS001G013082P01LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS001G013082P01LogPositive.lo = N3.frac (389048947123) (274877906944) := rfl
  have hBridge10 : q11EdgeS001G013082P01LogPositive.hi = N3.frac (778097894247) (549755813888) := rfl
  have hBridge11 : q11EdgeS001G013082P01LogValue.lo = N3.frac (389048947123) (274877906944) := rfl
  have hBridge12 : q11EdgeS001G013082P01LogValue.hi = N3.frac (778097894247) (549755813888) := rfl
  have hInt13 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (389048947123 : Int) * 274877906944 = (389048947123 : Int) * 274877906944 := rfl
  have hBridge16 : q11EdgeS001G013082P01LogPositive.lo = q11EdgeS001G013082P01LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (778097894247 : Int) * 549755813888 = (778097894247 : Int) * 549755813888 := rfl
  have hBridge20 : q11EdgeS001G013082P01LogPositive.hi = q11EdgeS001G013082P01LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS001G013082P01AtanMagnitude : Rat := ((79316979723780622367 : Rat) / 3672679815625000000)
def q11EdgeS001G013082P01AtanReduced : Rat := ((3672679815625000000 : Rat) / 79316979723780622367)
def q11EdgeS001G013082P01AtanRatio : Rat := ((3672679815625000000 : Rat) / 79316979723780622367)
def q11EdgeS001G013082P01AtanDown : Rat := ((25455798849 : Rat) / 549755813888)
def q11EdgeS001G013082P01AtanUp : Rat := ((50911597699 : Rat) / 1099511627776)
def q11EdgeS001G013082P01AtanIndex : Nat := 0
theorem q11EdgeS001G013082P01AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS001G013082P01AtanArgument = q11EdgeS001G013082P01AtanMagnitude := by
  have hBridge1 : q11EdgeS001G013082P01AtanArgument = N3.frac (79316979723780622367) (3672679815625000000) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (3672679815625000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 3672679815624999999 rfl
  have hInt5 : (0 : Int) * 3672679815625000000 ≤ (79316979723780622367 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 79316979723780622367 rfl
  have hBridge6 : (0 : Rat) ≤ q11EdgeS001G013082P01AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS001G013082P01AtanMagnitude = N3.frac (79316979723780622367) (3672679815625000000) := rfl
  have hInt8 : (3672679815625000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (3672679815625000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (79316979723780622367 : Int) * 3672679815625000000 = (79316979723780622367 : Int) * 3672679815625000000 := rfl
  have hBridge11 : q11EdgeS001G013082P01AtanArgument = q11EdgeS001G013082P01AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS001G013082P01AtanReduced_exact : q11AtanPArg082 q11EdgeS001G013082P01AtanMagnitude = q11EdgeS001G013082P01AtanReduced := by
  have hBridge1 : q11EdgeS001G013082P01AtanMagnitude = N3.frac (79316979723780622367) (3672679815625000000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (3672679815625000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 3672679815624999999 rfl
  have hInt5 : (1 : Int) * 3672679815625000000 < (79316979723780622367 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 75644299908155622366 rfl
  have hBridge6 : (1 : Rat) < q11EdgeS001G013082P01AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (3672679815625000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (79316979723780622367 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (79316979723780622367 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) * 3672679815625000000 * (79316979723780622367 : Int) = (3672679815625000000 : Int) * 1 * (79316979723780622367 : Int) := rfl
  have hBridge12 : ((1 : Rat) / q11EdgeS001G013082P01AtanMagnitude) = N3.frac (3672679815625000000) (79316979723780622367) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS001G013082P01AtanReduced = N3.frac (3672679815625000000) (79316979723780622367) := rfl
  have hInt14 : (79316979723780622367 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (79316979723780622367 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3672679815625000000 : Int) * 79316979723780622367 = (3672679815625000000 : Int) * 79316979723780622367 := rfl
  have hBridge17 : ((1 : Rat) / q11EdgeS001G013082P01AtanMagnitude) = q11EdgeS001G013082P01AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS001G013082P01AtanIndex_exact : atIdx q11EdgeS001G013082P01AtanReduced = q11EdgeS001G013082P01AtanIndex := by
  have hBridge1 : q11EdgeS001G013082P01AtanReduced = N3.frac (3672679815625000000) (79316979723780622367) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (79316979723780622367 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 79316979723780622366 rfl
  have hInt11 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt12 : (3672679815625000000 : Int) * 8 < (1 : Int) * 79316979723780622367 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 49935541198780622366 rfl
  have hBridge13 : q11EdgeS001G013082P01AtanReduced < ((1 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge9] using N3.lt hInt10 hInt11 hInt12
  simp only [atIdx, if_pos hBridge13, q11EdgeS001G013082P01AtanIndex]
theorem q11EdgeS001G013082P01AtanRatio_exact : (q11EdgeS001G013082P01AtanReduced - (q11EdgeS001G013082P01AtanIndex : Rat) / 4) / (1 + q11EdgeS001G013082P01AtanReduced * ((q11EdgeS001G013082P01AtanIndex : Rat) / 4)) = q11EdgeS001G013082P01AtanRatio := by
  have hBridge1 : q11EdgeS001G013082P01AtanReduced = N3.frac (3672679815625000000) (79316979723780622367) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge3 : (q11EdgeS001G013082P01AtanIndex : Rat) = (0 : Rat) := by simp only [q11EdgeS001G013082P01AtanIndex, Nat.cast_zero]
  have hBridge4 : (q11EdgeS001G013082P01AtanIndex : Rat) = N3.frac (0) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (0 : Int) * 1 * (1 : Int) = (0 : Int) * 1 * (4 : Int) := rfl
  have hBridge11 : ((q11EdgeS001G013082P01AtanIndex : Rat) / (4 : Rat)) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (79316979723780622367 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (79316979723780622367 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : ((3672679815625000000 : Int) * 1 - (0 : Int) * 79316979723780622367) * (79316979723780622367 : Int) = (3672679815625000000 : Int) * 79316979723780622367 * 1 := rfl
  have hBridge16 : (q11EdgeS001G013082P01AtanReduced - ((q11EdgeS001G013082P01AtanIndex : Rat) / (4 : Rat))) = N3.frac (3672679815625000000) (79316979723780622367) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (79316979723780622367 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (3672679815625000000 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 79316979723780622367 * 1 := rfl
  have hBridge22 : (q11EdgeS001G013082P01AtanReduced * ((q11EdgeS001G013082P01AtanIndex : Rat) / (4 : Rat))) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : ((1 : Int) * 1 + (0 : Int) * 1) * (1 : Int) = (1 : Int) * 1 * 1 := rfl
  have hBridge27 : ((1 : Rat) + (q11EdgeS001G013082P01AtanReduced * ((q11EdgeS001G013082P01AtanIndex : Rat) / (4 : Rat)))) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (79316979723780622367 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (79316979723780622367 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (3672679815625000000 : Int) * 1 * (79316979723780622367 : Int) = (3672679815625000000 : Int) * 79316979723780622367 * (1 : Int) := rfl
  have hBridge33 : ((q11EdgeS001G013082P01AtanReduced - ((q11EdgeS001G013082P01AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS001G013082P01AtanReduced * ((q11EdgeS001G013082P01AtanIndex : Rat) / (4 : Rat))))) = N3.frac (3672679815625000000) (79316979723780622367) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS001G013082P01AtanRatio = N3.frac (3672679815625000000) (79316979723780622367) := rfl
  have hInt35 : (79316979723780622367 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (79316979723780622367 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (3672679815625000000 : Int) * 79316979723780622367 = (3672679815625000000 : Int) * 79316979723780622367 := rfl
  have hBridge38 : ((q11EdgeS001G013082P01AtanReduced - ((q11EdgeS001G013082P01AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS001G013082P01AtanReduced * ((q11EdgeS001G013082P01AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS001G013082P01AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS001G013082P01AtanDown_exact : rdn q11EdgeS001G013082P01AtanRatio = q11EdgeS001G013082P01AtanDown := by
  have hBridge1 : q11EdgeS001G013082P01AtanRatio = N3.frac (3672679815625000000) (79316979723780622367) := rfl
  have hInt2 : 0 < (79316979723780622367 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : (50911597698 : Int) * 79316979723780622367 ≤ (3672679815625000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 60361099243235488834 rfl
  have hInt4 : (3672679815625000000 : Int) * 1099511627776 < ((50911597698 : Int)+1) * 79316979723780622367 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 18955880480545133532 rfl
  have hBridge5 : (rdn q11EdgeS001G013082P01AtanRatio) = N3.frac (50911597698) 1099511627776 := root129_rdn_cert (50911597698 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS001G013082P01AtanDown = N3.frac (25455798849) (549755813888) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (50911597698 : Int) * 549755813888 = (25455798849 : Int) * 1099511627776 := rfl
  have hBridge10 : (rdn q11EdgeS001G013082P01AtanRatio) = q11EdgeS001G013082P01AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS001G013082P01AtanUp_exact : rup q11EdgeS001G013082P01AtanRatio = q11EdgeS001G013082P01AtanUp := by
  have hBridge1 : q11EdgeS001G013082P01AtanRatio = N3.frac (3672679815625000000) (79316979723780622367) := rfl
  have hInt2 : 0 < (79316979723780622367 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : ((50911597699 : Int)-1) * 79316979723780622367 < (3672679815625000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 60361099243235488833 rfl
  have hInt4 : (3672679815625000000 : Int) * 1099511627776 ≤ (50911597699 : Int) * 79316979723780622367 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 18955880480545133533 rfl
  have hBridge5 : (rup q11EdgeS001G013082P01AtanRatio) = N3.frac (50911597699) 1099511627776 := root129_rup_cert (50911597699 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS001G013082P01AtanUp = N3.frac (50911597699) (1099511627776) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (50911597699 : Int) * 1099511627776 = (50911597699 : Int) * 1099511627776 := rfl
  have hBridge10 : (rup q11EdgeS001G013082P01AtanRatio) = q11EdgeS001G013082P01AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS001G013082P01AtanH0 : Rat := ((970172464343333559104872500085626427404425754721638591534751008015037184906150651044552277944040265325790110320124349533 : Rat) / (385 * 2 ^ 390))
def q11EdgeS001G013082P01AtanH1 : Rat := ((3208198151613012859966788612485002237945550460567445057955402462227629505001374368065204105929321 : Rat) / (1155 * 2 ^ 312))
def q11EdgeS001G013082P01AtanH2 : Rat := ((2122487810782951551780264486289601111341017377828862592448947120459646813 : Rat) / (385 * 2 ^ 234))
def q11EdgeS001G013082P01AtanH3 : Rat := ((1003109749746166155237184304974742383111408926471 : Rat) / (77 * 2 ^ 156))
def q11EdgeS001G013082P01AtanH4 : Rat := ((3318714024684863482918775 : Rat) / (99 * 2 ^ 78))
def q11EdgeS001G013082P01AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS001G013082P01AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS001G013082P01AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS001G013082P01AtanP1 : Rat := ((647997695040749724801 : Rat) / (1 * 2 ^ 78))
def q11EdgeS001G013082P01AtanP2 : Rat := ((419901012778124480487525207461357234489601 : Rat) / (1 * 2 ^ 156))
def q11EdgeS001G013082P01AtanP3 : Rat := ((272094888425501060493358567742144036038436688617096666446294401 : Rat) / (1 * 2 ^ 234))
def q11EdgeS001G013082P01AtanP4 : Rat := ((176316860532094658242849883111048704634611791025581098768791031560706682486977139201 : Rat) / (1 * 2 ^ 312))
def q11EdgeS001G013082P01AtanP5 : Rat := ((114252919221618675607638630238457268598694510240766201781506077713945617286233756556368146383819019024001 : Rat) / (1 * 2 ^ 390))
def q11EdgeS001G013082P01AtanP6 : Rat := ((74035628307285870978694400948250976043623653347365333988501530961106037954983832584011790453565741033896906022312824363948801 : Rat) / (1 * 2 ^ 468))
theorem q11EdgeS001G013082P01AtanH6_exact : hsum (-q11EdgeS001G013082P01AtanDown ^ 2) 6 0 = q11EdgeS001G013082P01AtanH6 := by
  have hBridge1 : q11EdgeS001G013082P01AtanDown = N3.frac (25455798849) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (25455798849 : Int) * (25455798849 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (647997695040749724801 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS001G013082P01AtanDown * q11EdgeS001G013082P01AtanDown) = N3.frac (647997695040749724801) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G013082P01AtanDown ^ 2) = (q11EdgeS001G013082P01AtanDown * q11EdgeS001G013082P01AtanDown) := pow_two q11EdgeS001G013082P01AtanDown
  have hBridge8 : (q11EdgeS001G013082P01AtanDown ^ 2) = N3.frac (647997695040749724801) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G013082P01AtanDown ^ 2)) = N3.frac (-647997695040749724801) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (647997695040749724801) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G013082P01AtanH6 = N3.frac (0) (1) := rfl
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge15 : (0 : Rat) = q11EdgeS001G013082P01AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS001G013082P01AtanH5_exact : hsum (-q11EdgeS001G013082P01AtanDown ^ 2) 5 1 = q11EdgeS001G013082P01AtanH5 := by
  have hBridge1 : q11EdgeS001G013082P01AtanDown = N3.frac (25455798849) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (25455798849 : Int) * (25455798849 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (647997695040749724801 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS001G013082P01AtanDown * q11EdgeS001G013082P01AtanDown) = N3.frac (647997695040749724801) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G013082P01AtanDown ^ 2) = (q11EdgeS001G013082P01AtanDown * q11EdgeS001G013082P01AtanDown) := pow_two q11EdgeS001G013082P01AtanDown
  have hBridge8 : (q11EdgeS001G013082P01AtanDown ^ 2) = N3.frac (647997695040749724801) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G013082P01AtanDown ^ 2)) = N3.frac (-647997695040749724801) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (647997695040749724801) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G013082P01AtanH5 = N3.frac (1) (11) := rfl
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G013082P01AtanH6 = N3.frac (0) (1) := rfl
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (-647997695040749724801 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS001G013082P01AtanDown ^ 2)) * q11EdgeS001G013082P01AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS001G013082P01AtanDown ^ 2)) * q11EdgeS001G013082P01AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS001G013082P01AtanDown ^ 2)) * q11EdgeS001G013082P01AtanH6)) = q11EdgeS001G013082P01AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G013082P01AtanDown ^ 2) 5 0 q11EdgeS001G013082P01AtanH6 q11EdgeS001G013082P01AtanH5 q11EdgeS001G013082P01AtanH6_exact hBridge33
private theorem root158SharedFracBridge_8e095effe741bb8b : q11EdgeS001G013082P01AtanH4 = N3.frac (3318714024684863482918775) (((99 * 2 ^ 78 : Nat) : Int)) := by simp only [q11EdgeS001G013082P01AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G013082P01AtanH4_exact : hsum (-q11EdgeS001G013082P01AtanDown ^ 2) 4 2 = q11EdgeS001G013082P01AtanH4 := by
  have hBridge1 : q11EdgeS001G013082P01AtanDown = N3.frac (25455798849) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (25455798849 : Int) * (25455798849 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (647997695040749724801 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS001G013082P01AtanDown * q11EdgeS001G013082P01AtanDown) = N3.frac (647997695040749724801) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G013082P01AtanDown ^ 2) = (q11EdgeS001G013082P01AtanDown * q11EdgeS001G013082P01AtanDown) := pow_two q11EdgeS001G013082P01AtanDown
  have hBridge8 : (q11EdgeS001G013082P01AtanDown ^ 2) = N3.frac (647997695040749724801) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G013082P01AtanDown ^ 2)) = N3.frac (-647997695040749724801) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (647997695040749724801) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G013082P01AtanH4 = N3.frac (3318714024684863482918775) (((99 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_8e095effe741bb8b
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G013082P01AtanH5 = N3.frac (1) (11) := rfl
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (((11 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-647997695040749724801 : Int) * (1 : Int) * (((11 * 2 ^ 78 : Nat) : Int) : Int) = (-647997695040749724801 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS001G013082P01AtanDown ^ 2)) * q11EdgeS001G013082P01AtanH5) = N3.frac (-647997695040749724801) (((11 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 78 : Nat) : Int) + (-647997695040749724801 : Int) * 9) * (((99 * 2 ^ 78 : Nat) : Int) : Int) = (3318714024684863482918775 : Int) * 9 * ((11 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS001G013082P01AtanDown ^ 2)) * q11EdgeS001G013082P01AtanH5)) = N3.frac (3318714024684863482918775) (((99 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (3318714024684863482918775 : Int) * ((99 * 2 ^ 78 : Nat) : Int) = (3318714024684863482918775 : Int) * ((99 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS001G013082P01AtanDown ^ 2)) * q11EdgeS001G013082P01AtanH5)) = q11EdgeS001G013082P01AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G013082P01AtanDown ^ 2) 4 1 q11EdgeS001G013082P01AtanH5 q11EdgeS001G013082P01AtanH4 q11EdgeS001G013082P01AtanH5_exact hBridge33
private theorem root158SharedFracBridge_29f13d7fa212019d : q11EdgeS001G013082P01AtanH3 = N3.frac (1003109749746166155237184304974742383111408926471) (((77 * 2 ^ 156 : Nat) : Int)) := by simp only [q11EdgeS001G013082P01AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G013082P01AtanH3_exact : hsum (-q11EdgeS001G013082P01AtanDown ^ 2) 3 3 = q11EdgeS001G013082P01AtanH3 := by
  have hBridge1 : q11EdgeS001G013082P01AtanDown = N3.frac (25455798849) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (25455798849 : Int) * (25455798849 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (647997695040749724801 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS001G013082P01AtanDown * q11EdgeS001G013082P01AtanDown) = N3.frac (647997695040749724801) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G013082P01AtanDown ^ 2) = (q11EdgeS001G013082P01AtanDown * q11EdgeS001G013082P01AtanDown) := pow_two q11EdgeS001G013082P01AtanDown
  have hBridge8 : (q11EdgeS001G013082P01AtanDown ^ 2) = N3.frac (647997695040749724801) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G013082P01AtanDown ^ 2)) = N3.frac (-647997695040749724801) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (647997695040749724801) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G013082P01AtanH3 = N3.frac (1003109749746166155237184304974742383111408926471) (((77 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_29f13d7fa212019d
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G013082P01AtanH4 = N3.frac (3318714024684863482918775) (((99 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_8e095effe741bb8b
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((11 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-647997695040749724801 : Int) * (3318714024684863482918775 : Int) * (((11 * 2 ^ 156 : Nat) : Int) : Int) = (-238946559832800146835573931100313271720670975 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((99 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS001G013082P01AtanDown ^ 2)) * q11EdgeS001G013082P01AtanH4) = N3.frac (-238946559832800146835573931100313271720670975) (((11 * 2 ^ 156 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((77 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 156 : Nat) : Int) + (-238946559832800146835573931100313271720670975 : Int) * 7) * (((77 * 2 ^ 156 : Nat) : Int) : Int) = (1003109749746166155237184304974742383111408926471 : Int) * 7 * ((11 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS001G013082P01AtanDown ^ 2)) * q11EdgeS001G013082P01AtanH4)) = N3.frac (1003109749746166155237184304974742383111408926471) (((77 * 2 ^ 156 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((77 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt31 : (((77 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt32 : (1003109749746166155237184304974742383111408926471 : Int) * ((77 * 2 ^ 156 : Nat) : Int) = (1003109749746166155237184304974742383111408926471 : Int) * ((77 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS001G013082P01AtanDown ^ 2)) * q11EdgeS001G013082P01AtanH4)) = q11EdgeS001G013082P01AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G013082P01AtanDown ^ 2) 3 2 q11EdgeS001G013082P01AtanH4 q11EdgeS001G013082P01AtanH3 q11EdgeS001G013082P01AtanH4_exact hBridge33
private theorem root158SharedFracBridge_25ad3246c2399142 : q11EdgeS001G013082P01AtanH2 = N3.frac (2122487810782951551780264486289601111341017377828862592448947120459646813) (((385 * 2 ^ 234 : Nat) : Int)) := by simp only [q11EdgeS001G013082P01AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G013082P01AtanH2_exact : hsum (-q11EdgeS001G013082P01AtanDown ^ 2) 2 4 = q11EdgeS001G013082P01AtanH2 := by
  have hBridge1 : q11EdgeS001G013082P01AtanDown = N3.frac (25455798849) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (25455798849 : Int) * (25455798849 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (647997695040749724801 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS001G013082P01AtanDown * q11EdgeS001G013082P01AtanDown) = N3.frac (647997695040749724801) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G013082P01AtanDown ^ 2) = (q11EdgeS001G013082P01AtanDown * q11EdgeS001G013082P01AtanDown) := pow_two q11EdgeS001G013082P01AtanDown
  have hBridge8 : (q11EdgeS001G013082P01AtanDown ^ 2) = N3.frac (647997695040749724801) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G013082P01AtanDown ^ 2)) = N3.frac (-647997695040749724801) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (647997695040749724801) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G013082P01AtanH2 = N3.frac (2122487810782951551780264486289601111341017377828862592448947120459646813) (((385 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_25ad3246c2399142
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G013082P01AtanH3 = N3.frac (1003109749746166155237184304974742383111408926471) (((77 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_29f13d7fa212019d
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((77 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt22 : (((77 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt23 : (-647997695040749724801 : Int) * (1003109749746166155237184304974742383111408926471 : Int) * (((77 * 2 ^ 234 : Nat) : Int) : Int) = (-650012805708418949928063858344545602784837119923293308222068094107271 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((77 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS001G013082P01AtanDown ^ 2)) * q11EdgeS001G013082P01AtanH3) = N3.frac (-650012805708418949928063858344545602784837119923293308222068094107271) (((77 * 2 ^ 234 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((77 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt27 : (((385 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt28 : ((1 : Int) * ((77 * 2 ^ 234 : Nat) : Int) + (-650012805708418949928063858344545602784837119923293308222068094107271 : Int) * 5) * (((385 * 2 ^ 234 : Nat) : Int) : Int) = (2122487810782951551780264486289601111341017377828862592448947120459646813 : Int) * 5 * ((77 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS001G013082P01AtanDown ^ 2)) * q11EdgeS001G013082P01AtanH3)) = N3.frac (2122487810782951551780264486289601111341017377828862592448947120459646813) (((385 * 2 ^ 234 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((385 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt31 : (((385 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt32 : (2122487810782951551780264486289601111341017377828862592448947120459646813 : Int) * ((385 * 2 ^ 234 : Nat) : Int) = (2122487810782951551780264486289601111341017377828862592448947120459646813 : Int) * ((385 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS001G013082P01AtanDown ^ 2)) * q11EdgeS001G013082P01AtanH3)) = q11EdgeS001G013082P01AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G013082P01AtanDown ^ 2) 2 3 q11EdgeS001G013082P01AtanH3 q11EdgeS001G013082P01AtanH2 q11EdgeS001G013082P01AtanH3_exact hBridge33
private theorem root158SharedFracBridge_b692b4bd79e25299 : q11EdgeS001G013082P01AtanH1 = N3.frac (3208198151613012859966788612485002237945550460567445057955402462227629505001374368065204105929321) (((1155 * 2 ^ 312 : Nat) : Int)) := by simp only [q11EdgeS001G013082P01AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G013082P01AtanH1_exact : hsum (-q11EdgeS001G013082P01AtanDown ^ 2) 1 5 = q11EdgeS001G013082P01AtanH1 := by
  have hBridge1 : q11EdgeS001G013082P01AtanDown = N3.frac (25455798849) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (25455798849 : Int) * (25455798849 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (647997695040749724801 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS001G013082P01AtanDown * q11EdgeS001G013082P01AtanDown) = N3.frac (647997695040749724801) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G013082P01AtanDown ^ 2) = (q11EdgeS001G013082P01AtanDown * q11EdgeS001G013082P01AtanDown) := pow_two q11EdgeS001G013082P01AtanDown
  have hBridge8 : (q11EdgeS001G013082P01AtanDown ^ 2) = N3.frac (647997695040749724801) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G013082P01AtanDown ^ 2)) = N3.frac (-647997695040749724801) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (647997695040749724801) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G013082P01AtanH1 = N3.frac (3208198151613012859966788612485002237945550460567445057955402462227629505001374368065204105929321) (((1155 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_b692b4bd79e25299
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G013082P01AtanH2 = N3.frac (2122487810782951551780264486289601111341017377828862592448947120459646813) (((385 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_25ad3246c2399142
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((385 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt22 : (((385 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt23 : (-647997695040749724801 : Int) * (2122487810782951551780264486289601111341017377828862592448947120459646813 : Int) * (((385 * 2 ^ 312 : Nat) : Int) : Int) = (-1375367209139439545033166769683582302057712502663257282588526928751876491139028039255406709213 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((385 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS001G013082P01AtanDown ^ 2)) * q11EdgeS001G013082P01AtanH2) = N3.frac (-1375367209139439545033166769683582302057712502663257282588526928751876491139028039255406709213) (((385 * 2 ^ 312 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((385 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt27 : (((1155 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt28 : ((1 : Int) * ((385 * 2 ^ 312 : Nat) : Int) + (-1375367209139439545033166769683582302057712502663257282588526928751876491139028039255406709213 : Int) * 3) * (((1155 * 2 ^ 312 : Nat) : Int) : Int) = (3208198151613012859966788612485002237945550460567445057955402462227629505001374368065204105929321 : Int) * 3 * ((385 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS001G013082P01AtanDown ^ 2)) * q11EdgeS001G013082P01AtanH2)) = N3.frac (3208198151613012859966788612485002237945550460567445057955402462227629505001374368065204105929321) (((1155 * 2 ^ 312 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((1155 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt31 : (((1155 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt32 : (3208198151613012859966788612485002237945550460567445057955402462227629505001374368065204105929321 : Int) * ((1155 * 2 ^ 312 : Nat) : Int) = (3208198151613012859966788612485002237945550460567445057955402462227629505001374368065204105929321 : Int) * ((1155 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS001G013082P01AtanDown ^ 2)) * q11EdgeS001G013082P01AtanH2)) = q11EdgeS001G013082P01AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G013082P01AtanDown ^ 2) 1 4 q11EdgeS001G013082P01AtanH2 q11EdgeS001G013082P01AtanH1 q11EdgeS001G013082P01AtanH2_exact hBridge33
private theorem root158SharedFracBridge_8c49a84f967dcc64 : q11EdgeS001G013082P01AtanH0 = N3.frac (970172464343333559104872500085626427404425754721638591534751008015037184906150651044552277944040265325790110320124349533) (((385 * 2 ^ 390 : Nat) : Int)) := by simp only [q11EdgeS001G013082P01AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G013082P01AtanH0_exact : hsum (-q11EdgeS001G013082P01AtanDown ^ 2) 0 6 = q11EdgeS001G013082P01AtanH0 := by
  have hBridge1 : q11EdgeS001G013082P01AtanDown = N3.frac (25455798849) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (25455798849 : Int) * (25455798849 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (647997695040749724801 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS001G013082P01AtanDown * q11EdgeS001G013082P01AtanDown) = N3.frac (647997695040749724801) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G013082P01AtanDown ^ 2) = (q11EdgeS001G013082P01AtanDown * q11EdgeS001G013082P01AtanDown) := pow_two q11EdgeS001G013082P01AtanDown
  have hBridge8 : (q11EdgeS001G013082P01AtanDown ^ 2) = N3.frac (647997695040749724801) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G013082P01AtanDown ^ 2)) = N3.frac (-647997695040749724801) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (647997695040749724801) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G013082P01AtanH0 = N3.frac (970172464343333559104872500085626427404425754721638591534751008015037184906150651044552277944040265325790110320124349533) (((385 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_8c49a84f967dcc64
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G013082P01AtanH1 = N3.frac (3208198151613012859966788612485002237945550460567445057955402462227629505001374368065204105929321) (((1155 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_b692b4bd79e25299
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((1155 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt22 : (((385 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt23 : (-647997695040749724801 : Int) * (3208198151613012859966788612485002237945550460567445057955402462227629505001374368065204105929321 : Int) * (((385 * 2 ^ 390 : Nat) : Int) : Int) = (-692968335826408685683047981912216752739020902630014363494941465577399543540618420695242576324056063685203361035596707 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((1155 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS001G013082P01AtanDown ^ 2)) * q11EdgeS001G013082P01AtanH1) = N3.frac (-692968335826408685683047981912216752739020902630014363494941465577399543540618420695242576324056063685203361035596707) (((385 * 2 ^ 390 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((385 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt27 : (((385 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt28 : ((1 : Int) * ((385 * 2 ^ 390 : Nat) : Int) + (-692968335826408685683047981912216752739020902630014363494941465577399543540618420695242576324056063685203361035596707 : Int) * 1) * (((385 * 2 ^ 390 : Nat) : Int) : Int) = (970172464343333559104872500085626427404425754721638591534751008015037184906150651044552277944040265325790110320124349533 : Int) * 1 * ((385 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS001G013082P01AtanDown ^ 2)) * q11EdgeS001G013082P01AtanH1)) = N3.frac (970172464343333559104872500085626427404425754721638591534751008015037184906150651044552277944040265325790110320124349533) (((385 * 2 ^ 390 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((385 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt31 : (((385 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt32 : (970172464343333559104872500085626427404425754721638591534751008015037184906150651044552277944040265325790110320124349533 : Int) * ((385 * 2 ^ 390 : Nat) : Int) = (970172464343333559104872500085626427404425754721638591534751008015037184906150651044552277944040265325790110320124349533 : Int) * ((385 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS001G013082P01AtanDown ^ 2)) * q11EdgeS001G013082P01AtanH1)) = q11EdgeS001G013082P01AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G013082P01AtanDown ^ 2) 0 5 q11EdgeS001G013082P01AtanH1 q11EdgeS001G013082P01AtanH0 q11EdgeS001G013082P01AtanH1_exact hBridge33
theorem q11EdgeS001G013082P01AtanP0_exact : (q11EdgeS001G013082P01AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS001G013082P01AtanP0 := by
  have hBridge1 : q11EdgeS001G013082P01AtanP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS001G013082P01AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_92cce86459be89ef : q11EdgeS001G013082P01AtanP1 = N3.frac (647997695040749724801) (((1 * 2 ^ 78 : Nat) : Int)) := by simp only [q11EdgeS001G013082P01AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G013082P01AtanP1_exact : (q11EdgeS001G013082P01AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS001G013082P01AtanP1 := by
  have hBridge1 : q11EdgeS001G013082P01AtanP1 = N3.frac (647997695040749724801) (((1 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_92cce86459be89ef
  have hBridge2 : q11EdgeS001G013082P01AtanP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS001G013082P01AtanDown = N3.frac (25455798849) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (25455798849 : Int) * (25455798849 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (647997695040749724801 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS001G013082P01AtanDown * q11EdgeS001G013082P01AtanDown) = N3.frac (647997695040749724801) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G013082P01AtanDown ^ 2) = (q11EdgeS001G013082P01AtanDown * q11EdgeS001G013082P01AtanDown) := pow_two q11EdgeS001G013082P01AtanDown
  have hBridge10 : (q11EdgeS001G013082P01AtanDown ^ 2) = N3.frac (647997695040749724801) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (647997695040749724801 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (647997695040749724801 : Int) * 1 * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G013082P01AtanP0 * (q11EdgeS001G013082P01AtanDown ^ 2)) = N3.frac (647997695040749724801) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (647997695040749724801 : Int) * ((1 * 2 ^ 78 : Nat) : Int) = (647997695040749724801 : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G013082P01AtanP0 * (q11EdgeS001G013082P01AtanDown ^ 2)) = q11EdgeS001G013082P01AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G013082P01AtanDown ^ 2) 0 q11EdgeS001G013082P01AtanP0 q11EdgeS001G013082P01AtanP1 q11EdgeS001G013082P01AtanP0_exact hBridge19
private theorem root158SharedFracBridge_9d572b772a0e0bf6 : q11EdgeS001G013082P01AtanP2 = N3.frac (419901012778124480487525207461357234489601) (((1 * 2 ^ 156 : Nat) : Int)) := by simp only [q11EdgeS001G013082P01AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G013082P01AtanP2_exact : (q11EdgeS001G013082P01AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS001G013082P01AtanP2 := by
  have hBridge1 : q11EdgeS001G013082P01AtanP2 = N3.frac (419901012778124480487525207461357234489601) (((1 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_9d572b772a0e0bf6
  have hBridge2 : q11EdgeS001G013082P01AtanP1 = N3.frac (647997695040749724801) (((1 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_92cce86459be89ef
  have hBridge3 : q11EdgeS001G013082P01AtanDown = N3.frac (25455798849) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (25455798849 : Int) * (25455798849 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (647997695040749724801 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS001G013082P01AtanDown * q11EdgeS001G013082P01AtanDown) = N3.frac (647997695040749724801) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G013082P01AtanDown ^ 2) = (q11EdgeS001G013082P01AtanDown * q11EdgeS001G013082P01AtanDown) := pow_two q11EdgeS001G013082P01AtanDown
  have hBridge10 : (q11EdgeS001G013082P01AtanDown ^ 2) = N3.frac (647997695040749724801) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (647997695040749724801 : Int) * (647997695040749724801 : Int) * (((1 * 2 ^ 156 : Nat) : Int) : Int) = (419901012778124480487525207461357234489601 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G013082P01AtanP1 * (q11EdgeS001G013082P01AtanDown ^ 2)) = N3.frac (419901012778124480487525207461357234489601) (((1 * 2 ^ 156 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (419901012778124480487525207461357234489601 : Int) * ((1 * 2 ^ 156 : Nat) : Int) = (419901012778124480487525207461357234489601 : Int) * ((1 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G013082P01AtanP1 * (q11EdgeS001G013082P01AtanDown ^ 2)) = q11EdgeS001G013082P01AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G013082P01AtanDown ^ 2) 1 q11EdgeS001G013082P01AtanP1 q11EdgeS001G013082P01AtanP2 q11EdgeS001G013082P01AtanP1_exact hBridge19
private theorem root158SharedFracBridge_63b4ee97839f1aa3 : q11EdgeS001G013082P01AtanP3 = N3.frac (272094888425501060493358567742144036038436688617096666446294401) (((1 * 2 ^ 234 : Nat) : Int)) := by simp only [q11EdgeS001G013082P01AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G013082P01AtanP3_exact : (q11EdgeS001G013082P01AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS001G013082P01AtanP3 := by
  have hBridge1 : q11EdgeS001G013082P01AtanP3 = N3.frac (272094888425501060493358567742144036038436688617096666446294401) (((1 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_63b4ee97839f1aa3
  have hBridge2 : q11EdgeS001G013082P01AtanP2 = N3.frac (419901012778124480487525207461357234489601) (((1 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_9d572b772a0e0bf6
  have hBridge3 : q11EdgeS001G013082P01AtanDown = N3.frac (25455798849) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (25455798849 : Int) * (25455798849 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (647997695040749724801 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS001G013082P01AtanDown * q11EdgeS001G013082P01AtanDown) = N3.frac (647997695040749724801) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G013082P01AtanDown ^ 2) = (q11EdgeS001G013082P01AtanDown * q11EdgeS001G013082P01AtanDown) := pow_two q11EdgeS001G013082P01AtanDown
  have hBridge10 : (q11EdgeS001G013082P01AtanDown ^ 2) = N3.frac (647997695040749724801) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (419901012778124480487525207461357234489601 : Int) * (647997695040749724801 : Int) * (((1 * 2 ^ 234 : Nat) : Int) : Int) = (272094888425501060493358567742144036038436688617096666446294401 : Int) * ((1 * 2 ^ 156 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G013082P01AtanP2 * (q11EdgeS001G013082P01AtanDown ^ 2)) = N3.frac (272094888425501060493358567742144036038436688617096666446294401) (((1 * 2 ^ 234 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (272094888425501060493358567742144036038436688617096666446294401 : Int) * ((1 * 2 ^ 234 : Nat) : Int) = (272094888425501060493358567742144036038436688617096666446294401 : Int) * ((1 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G013082P01AtanP2 * (q11EdgeS001G013082P01AtanDown ^ 2)) = q11EdgeS001G013082P01AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G013082P01AtanDown ^ 2) 2 q11EdgeS001G013082P01AtanP2 q11EdgeS001G013082P01AtanP3 q11EdgeS001G013082P01AtanP2_exact hBridge19
private theorem root158SharedFracBridge_4a87252566920d54 : q11EdgeS001G013082P01AtanP4 = N3.frac (176316860532094658242849883111048704634611791025581098768791031560706682486977139201) (((1 * 2 ^ 312 : Nat) : Int)) := by simp only [q11EdgeS001G013082P01AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G013082P01AtanP4_exact : (q11EdgeS001G013082P01AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS001G013082P01AtanP4 := by
  have hBridge1 : q11EdgeS001G013082P01AtanP4 = N3.frac (176316860532094658242849883111048704634611791025581098768791031560706682486977139201) (((1 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_4a87252566920d54
  have hBridge2 : q11EdgeS001G013082P01AtanP3 = N3.frac (272094888425501060493358567742144036038436688617096666446294401) (((1 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_63b4ee97839f1aa3
  have hBridge3 : q11EdgeS001G013082P01AtanDown = N3.frac (25455798849) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (25455798849 : Int) * (25455798849 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (647997695040749724801 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS001G013082P01AtanDown * q11EdgeS001G013082P01AtanDown) = N3.frac (647997695040749724801) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G013082P01AtanDown ^ 2) = (q11EdgeS001G013082P01AtanDown * q11EdgeS001G013082P01AtanDown) := pow_two q11EdgeS001G013082P01AtanDown
  have hBridge10 : (q11EdgeS001G013082P01AtanDown ^ 2) = N3.frac (647997695040749724801) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (272094888425501060493358567742144036038436688617096666446294401 : Int) * (647997695040749724801 : Int) * (((1 * 2 ^ 312 : Nat) : Int) : Int) = (176316860532094658242849883111048704634611791025581098768791031560706682486977139201 : Int) * ((1 * 2 ^ 234 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G013082P01AtanP3 * (q11EdgeS001G013082P01AtanDown ^ 2)) = N3.frac (176316860532094658242849883111048704634611791025581098768791031560706682486977139201) (((1 * 2 ^ 312 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (176316860532094658242849883111048704634611791025581098768791031560706682486977139201 : Int) * ((1 * 2 ^ 312 : Nat) : Int) = (176316860532094658242849883111048704634611791025581098768791031560706682486977139201 : Int) * ((1 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G013082P01AtanP3 * (q11EdgeS001G013082P01AtanDown ^ 2)) = q11EdgeS001G013082P01AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G013082P01AtanDown ^ 2) 3 q11EdgeS001G013082P01AtanP3 q11EdgeS001G013082P01AtanP4 q11EdgeS001G013082P01AtanP3_exact hBridge19
private theorem root158SharedFracBridge_67476b84cb4e96ba : q11EdgeS001G013082P01AtanP5 = N3.frac (114252919221618675607638630238457268598694510240766201781506077713945617286233756556368146383819019024001) (((1 * 2 ^ 390 : Nat) : Int)) := by simp only [q11EdgeS001G013082P01AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G013082P01AtanP5_exact : (q11EdgeS001G013082P01AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS001G013082P01AtanP5 := by
  have hBridge1 : q11EdgeS001G013082P01AtanP5 = N3.frac (114252919221618675607638630238457268598694510240766201781506077713945617286233756556368146383819019024001) (((1 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_67476b84cb4e96ba
  have hBridge2 : q11EdgeS001G013082P01AtanP4 = N3.frac (176316860532094658242849883111048704634611791025581098768791031560706682486977139201) (((1 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_4a87252566920d54
  have hBridge3 : q11EdgeS001G013082P01AtanDown = N3.frac (25455798849) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (25455798849 : Int) * (25455798849 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (647997695040749724801 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS001G013082P01AtanDown * q11EdgeS001G013082P01AtanDown) = N3.frac (647997695040749724801) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G013082P01AtanDown ^ 2) = (q11EdgeS001G013082P01AtanDown * q11EdgeS001G013082P01AtanDown) := pow_two q11EdgeS001G013082P01AtanDown
  have hBridge10 : (q11EdgeS001G013082P01AtanDown ^ 2) = N3.frac (647997695040749724801) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (176316860532094658242849883111048704634611791025581098768791031560706682486977139201 : Int) * (647997695040749724801 : Int) * (((1 * 2 ^ 390 : Nat) : Int) : Int) = (114252919221618675607638630238457268598694510240766201781506077713945617286233756556368146383819019024001 : Int) * ((1 * 2 ^ 312 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G013082P01AtanP4 * (q11EdgeS001G013082P01AtanDown ^ 2)) = N3.frac (114252919221618675607638630238457268598694510240766201781506077713945617286233756556368146383819019024001) (((1 * 2 ^ 390 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (114252919221618675607638630238457268598694510240766201781506077713945617286233756556368146383819019024001 : Int) * ((1 * 2 ^ 390 : Nat) : Int) = (114252919221618675607638630238457268598694510240766201781506077713945617286233756556368146383819019024001 : Int) * ((1 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G013082P01AtanP4 * (q11EdgeS001G013082P01AtanDown ^ 2)) = q11EdgeS001G013082P01AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G013082P01AtanDown ^ 2) 4 q11EdgeS001G013082P01AtanP4 q11EdgeS001G013082P01AtanP5 q11EdgeS001G013082P01AtanP4_exact hBridge19
private theorem root158SharedFracBridge_2fda5a2797967682 : q11EdgeS001G013082P01AtanP6 = N3.frac (74035628307285870978694400948250976043623653347365333988501530961106037954983832584011790453565741033896906022312824363948801) (((1 * 2 ^ 468 : Nat) : Int)) := by simp only [q11EdgeS001G013082P01AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G013082P01AtanP6_exact : (q11EdgeS001G013082P01AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS001G013082P01AtanP6 := by
  have hBridge1 : q11EdgeS001G013082P01AtanP6 = N3.frac (74035628307285870978694400948250976043623653347365333988501530961106037954983832584011790453565741033896906022312824363948801) (((1 * 2 ^ 468 : Nat) : Int)) := root158SharedFracBridge_2fda5a2797967682
  have hBridge2 : q11EdgeS001G013082P01AtanP5 = N3.frac (114252919221618675607638630238457268598694510240766201781506077713945617286233756556368146383819019024001) (((1 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_67476b84cb4e96ba
  have hBridge3 : q11EdgeS001G013082P01AtanDown = N3.frac (25455798849) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (25455798849 : Int) * (25455798849 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (647997695040749724801 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS001G013082P01AtanDown * q11EdgeS001G013082P01AtanDown) = N3.frac (647997695040749724801) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G013082P01AtanDown ^ 2) = (q11EdgeS001G013082P01AtanDown * q11EdgeS001G013082P01AtanDown) := pow_two q11EdgeS001G013082P01AtanDown
  have hBridge10 : (q11EdgeS001G013082P01AtanDown ^ 2) = N3.frac (647997695040749724801) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (114252919221618675607638630238457268598694510240766201781506077713945617286233756556368146383819019024001 : Int) * (647997695040749724801 : Int) * (((1 * 2 ^ 468 : Nat) : Int) : Int) = (74035628307285870978694400948250976043623653347365333988501530961106037954983832584011790453565741033896906022312824363948801 : Int) * ((1 * 2 ^ 390 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G013082P01AtanP5 * (q11EdgeS001G013082P01AtanDown ^ 2)) = N3.frac (74035628307285870978694400948250976043623653347365333988501530961106037954983832584011790453565741033896906022312824363948801) (((1 * 2 ^ 468 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (74035628307285870978694400948250976043623653347365333988501530961106037954983832584011790453565741033896906022312824363948801 : Int) * ((1 * 2 ^ 468 : Nat) : Int) = (74035628307285870978694400948250976043623653347365333988501530961106037954983832584011790453565741033896906022312824363948801 : Int) * ((1 * 2 ^ 468 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G013082P01AtanP5 * (q11EdgeS001G013082P01AtanDown ^ 2)) = q11EdgeS001G013082P01AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G013082P01AtanDown ^ 2) 5 q11EdgeS001G013082P01AtanP5 q11EdgeS001G013082P01AtanP6 q11EdgeS001G013082P01AtanP5_exact hBridge19
def q11EdgeS001G013082P01AtanSeries : QI := ⟨((7464063690074492648878448297749621135423182547239785564834321828212264345160615531086949037843607175078576926714103835327058155606060254001338652355403643 : Rat) / (385 * 2 ^ 507)), ((7464063690221205796624037592140420401413927595446782342500316527762964567868014029380975598526354032281424272637338635208055561500643204584772038839296133 : Rat) / (385 * 2 ^ 507))⟩
def q11EdgeS001G013082P01AtanShifted : QI := ⟨((7464063690074492648878448297749621135423182547239785564834321828212264345160615531086949037843607175078576926714103835327058155606060254001338652355403643 : Rat) / (385 * 2 ^ 507)), ((7464063690221205796624037592140420401413927595446782342500316527762964567868014029380975598526354032281424272637338635208055561500643204584772038839296133 : Rat) / (385 * 2 ^ 507))⟩
def q11EdgeS001G013082P01AtanPositive : QI := ⟨((4690653150619369081702662320485446121004584625955824967738717942261114381792746727104095959138181048682778463995955270054116354248321048571052632713061843112825034582863 : Rat) / (7343292236328125 * 2 ^ 507)), ((4690653150622167412935727977913737606271498898064004388377225314157776357402260610530627062808622841505160153004140419899296405763206259601633239526431568356361795851441 : Rat) / (7343292236328125 * 2 ^ 507))⟩
def q11EdgeS001G013082P01AtanValue : QI := ⟨((1676233567321 : Rat) / 1099511627776), ((1676233567323 : Rat) / 1099511627776)⟩
private theorem root158SharedFracBridge_a386a6c50057927a : q11EdgeS001G013082P01AtanSeries.lo = N3.frac (7464063690074492648878448297749621135423182547239785564834321828212264345160615531086949037843607175078576926714103835327058155606060254001338652355403643) (((385 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS001G013082P01AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_d80a666a3ab821c9 : q11EdgeS001G013082P01AtanSeries.hi = N3.frac (7464063690221205796624037592140420401413927595446782342500316527762964567868014029380975598526354032281424272637338635208055561500643204584772038839296133) (((385 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS001G013082P01AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G013082P01AtanSeries_exact : atser q11EdgeS001G013082P01AtanRatio = q11EdgeS001G013082P01AtanSeries := by
  refine q11Atser082_exact q11EdgeS001G013082P01AtanRatio q11EdgeS001G013082P01AtanDown q11EdgeS001G013082P01AtanUp q11EdgeS001G013082P01AtanH0 q11EdgeS001G013082P01AtanP6 q11EdgeS001G013082P01AtanSeries
    q11EdgeS001G013082P01AtanDown_exact q11EdgeS001G013082P01AtanUp_exact q11EdgeS001G013082P01AtanH0_exact q11EdgeS001G013082P01AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G013082P01AtanDown = N3.frac (25455798849) (549755813888) := rfl
  have hBridge5 : q11EdgeS001G013082P01AtanUp = N3.frac (50911597699) (1099511627776) := rfl
  have hBridge6 : q11EdgeS001G013082P01AtanH0 = N3.frac (970172464343333559104872500085626427404425754721638591534751008015037184906150651044552277944040265325790110320124349533) (((385 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_8c49a84f967dcc64
  have hBridge7 : q11EdgeS001G013082P01AtanP6 = N3.frac (74035628307285870978694400948250976043623653347365333988501530961106037954983832584011790453565741033896906022312824363948801) (((1 * 2 ^ 468 : Nat) : Int)) := root158SharedFracBridge_2fda5a2797967682
  have hInt8 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt9 : 0 < (549755813888 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 549755813887 rfl
  have hInt10 : (0 : Int) * 549755813888 ≤ (25455798849 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 25455798849 rfl
  have hBridge11 : (0 : Rat) ≤ q11EdgeS001G013082P01AtanDown := by simpa only [hBridge1, hBridge4] using N3.le hInt8 hInt9 hInt10
  have hInt12 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((385 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt14 : (((385 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt15 : (25455798849 : Int) * (970172464343333559104872500085626427404425754721638591534751008015037184906150651044552277944040265325790110320124349533 : Int) * (((385 * 2 ^ 429 : Nat) : Int) : Int) = (24696515101162523954684886857971441612165563184549043973784295853330773346226189915880514524608228272489902500302604438379015087517 : Int) * 549755813888 * ((385 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS001G013082P01AtanDown * q11EdgeS001G013082P01AtanH0) = N3.frac (24696515101162523954684886857971441612165563184549043973784295853330773346226189915880514524608228272489902500302604438379015087517) (((385 * 2 ^ 429 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hInt17 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt19 : (((1 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (25455798849 : Int) * (74035628307285870978694400948250976043623653347365333988501530961106037954983832584011790453565741033896906022312824363948801 : Int) * (((1 * 2 ^ 507 : Nat) : Int) : Int) = (1884636061849599492773411435181231704534401568669037466126997851074460944741427759305696031230307978556504930307451962761747045590730049 : Int) * 549755813888 * ((1 * 2 ^ 468 : Nat) : Int) := rfl
  have hBridge21 : (q11EdgeS001G013082P01AtanDown * q11EdgeS001G013082P01AtanP6) = N3.frac (1884636061849599492773411435181231704534401568669037466126997851074460944741427759305696031230307978556504930307451962761747045590730049) (((1 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt23 : (((1 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (((1 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt26 : (13 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1884636061849599492773411435181231704534401568669037466126997851074460944741427759305696031230307978556504930307451962761747045590730049 : Int) * 1 * (((1 * 2 ^ 507 : Nat) : Int) : Int) = (144972004757661499444108571937017823425723197589925958932845988544189303441648289177361233171562152196654225408265535597057465045440773 : Int) * ((1 * 2 ^ 507 : Nat) : Int) * (13 : Int) := rfl
  have hBridge28 : ((q11EdgeS001G013082P01AtanDown * q11EdgeS001G013082P01AtanP6) / (13 : Rat)) = N3.frac (144972004757661499444108571937017823425723197589925958932845988544189303441648289177361233171562152196654225408265535597057465045440773) (((1 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge21 hBridge22).trans (N3.div hInt23 hInt26 hInt24 hInt25 hInt27)
  have hInt29 : (((385 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt30 : (((1 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt31 : (((385 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt32 : ((24696515101162523954684886857971441612165563184549043973784295853330773346226189915880514524608228272489902500302604438379015087517 : Int) * ((1 * 2 ^ 507 : Nat) : Int) - (144972004757661499444108571937017823425723197589925958932845988544189303441648289177361233171562152196654225408265535597057465045440773 : Int) * ((385 * 2 ^ 429 : Nat) : Int)) * (((385 * 2 ^ 507 : Nat) : Int) : Int) = (7464063690074492648878448297749621135423182547239785564834321828212264345160615531086949037843607175078576926714103835327058155606060254001338652355403643 : Int) * ((385 * 2 ^ 429 : Nat) : Int) * ((1 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge33 : ((q11EdgeS001G013082P01AtanDown * q11EdgeS001G013082P01AtanH0) - ((q11EdgeS001G013082P01AtanDown * q11EdgeS001G013082P01AtanP6) / (13 : Rat))) = N3.frac (7464063690074492648878448297749621135423182547239785564834321828212264345160615531086949037843607175078576926714103835327058155606060254001338652355403643) (((385 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge28).trans (N3.sub hInt29 hInt30 hInt31 hInt32)
  have hInt34 : (((385 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt35 : (((1 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt36 : (((385 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt37 : ((24696515101162523954684886857971441612165563184549043973784295853330773346226189915880514524608228272489902500302604438379015087517 : Int) * ((1 * 2 ^ 507 : Nat) : Int) + (144972004757661499444108571937017823425723197589925958932845988544189303441648289177361233171562152196654225408265535597057465045440773 : Int) * ((385 * 2 ^ 429 : Nat) : Int)) * (((385 * 2 ^ 507 : Nat) : Int) : Int) = (7464063690074492760506891961148975707386782938743509602641183972455252723452026710112712687912789841646726468816961026750811719970522663735586737344798853 : Int) * ((385 * 2 ^ 429 : Nat) : Int) * ((1 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge38 : ((q11EdgeS001G013082P01AtanDown * q11EdgeS001G013082P01AtanH0) + ((q11EdgeS001G013082P01AtanDown * q11EdgeS001G013082P01AtanP6) / (13 : Rat))) = N3.frac (7464063690074492760506891961148975707386782938743509602641183972455252723452026710112712687912789841646726468816961026750811719970522663735586737344798853) (((385 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge28).trans (N3.add hInt34 hInt35 hInt36 hInt37)
  have hInt39 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((50911597699 : Int) * 549755813888 - (25455798849 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 549755813888 := rfl
  have hBridge43 : (q11EdgeS001G013082P01AtanUp - q11EdgeS001G013082P01AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (((385 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt45 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (((385 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt47 : ((7464063690074492760506891961148975707386782938743509602641183972455252723452026710112712687912789841646726468816961026750811719970522663735586737344798853 : Int) * 1099511627776 + (1 : Int) * ((385 * 2 ^ 507 : Nat) : Int)) * (((385 * 2 ^ 507 : Nat) : Int) : Int) = (7464063690221205796624037592140420401413927595446782342500316527762964567868014029380975598526354032281424272637338635208055561500643204584772038839296133 : Int) * ((385 * 2 ^ 507 : Nat) : Int) * 1099511627776 := rfl
  have hBridge48 : (((q11EdgeS001G013082P01AtanDown * q11EdgeS001G013082P01AtanH0) + ((q11EdgeS001G013082P01AtanDown * q11EdgeS001G013082P01AtanP6) / (13 : Rat))) + (q11EdgeS001G013082P01AtanUp - q11EdgeS001G013082P01AtanDown)) = N3.frac (7464063690221205796624037592140420401413927595446782342500316527762964567868014029380975598526354032281424272637338635208055561500643204584772038839296133) (((385 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge38 hBridge43).trans (N3.add hInt44 hInt45 hInt46 hInt47)
  have hInt49 : (2 : Nat) * 6 + 1 = 13 := rfl
  have hBridge50 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt49
  have hBridge51 : q11EdgeS001G013082P01AtanSeries.lo = N3.frac (7464063690074492648878448297749621135423182547239785564834321828212264345160615531086949037843607175078576926714103835327058155606060254001338652355403643) (((385 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_a386a6c50057927a
  have hBridge52 : q11EdgeS001G013082P01AtanSeries.hi = N3.frac (7464063690221205796624037592140420401413927595446782342500316527762964567868014029380975598526354032281424272637338635208055561500643204584772038839296133) (((385 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_d80a666a3ab821c9
  have hInt53 : (((385 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt54 : (((385 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt55 : (7464063690074492648878448297749621135423182547239785564834321828212264345160615531086949037843607175078576926714103835327058155606060254001338652355403643 : Int) * ((385 * 2 ^ 507 : Nat) : Int) = (7464063690074492648878448297749621135423182547239785564834321828212264345160615531086949037843607175078576926714103835327058155606060254001338652355403643 : Int) * ((385 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge56 : ((q11EdgeS001G013082P01AtanDown * q11EdgeS001G013082P01AtanH0) - ((q11EdgeS001G013082P01AtanDown * q11EdgeS001G013082P01AtanP6) / (13 : Rat))) = q11EdgeS001G013082P01AtanSeries.lo := by simpa only [hBridge33, hBridge51] using N3.eq hInt53 hInt54 hInt55
  have hInt57 : (((385 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt58 : (((385 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt59 : (7464063690221205796624037592140420401413927595446782342500316527762964567868014029380975598526354032281424272637338635208055561500643204584772038839296133 : Int) * ((385 * 2 ^ 507 : Nat) : Int) = (7464063690221205796624037592140420401413927595446782342500316527762964567868014029380975598526354032281424272637338635208055561500643204584772038839296133 : Int) * ((385 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge60 : (((q11EdgeS001G013082P01AtanDown * q11EdgeS001G013082P01AtanH0) + ((q11EdgeS001G013082P01AtanDown * q11EdgeS001G013082P01AtanP6) / (13 : Rat))) + (q11EdgeS001G013082P01AtanUp - q11EdgeS001G013082P01AtanDown)) = q11EdgeS001G013082P01AtanSeries.hi := by simpa only [hBridge48, hBridge52] using N3.eq hInt57 hInt58 hInt59
  simp only [q11QIFields082, q11AtserFinish082, abs_of_nonneg hBridge11, nAtan, hBridge50]
  exact ⟨hBridge56, hBridge60⟩
private theorem root158SharedFracBridge_ca19f3e2e913a75a : q11EdgeS001G013082P01AtanShifted.lo = N3.frac (7464063690074492648878448297749621135423182547239785564834321828212264345160615531086949037843607175078576926714103835327058155606060254001338652355403643) (((385 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS001G013082P01AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_ab7494dfb0d1e229 : q11EdgeS001G013082P01AtanShifted.hi = N3.frac (7464063690221205796624037592140420401413927595446782342500316527762964567868014029380975598526354032281424272637338635208055561500643204584772038839296133) (((385 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS001G013082P01AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G013082P01AtanShifted_exact : atanS q11EdgeS001G013082P01AtanReduced = q11EdgeS001G013082P01AtanShifted := by
  refine q11AtanS082_exact q11EdgeS001G013082P01AtanReduced q11EdgeS001G013082P01AtanRatio q11EdgeS001G013082P01AtanIndex q11EdgeS001G013082P01AtanSeries q11EdgeS001G013082P01AtanShifted
    q11EdgeS001G013082P01AtanIndex_exact q11EdgeS001G013082P01AtanRatio_exact q11EdgeS001G013082P01AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G013082P01AtanSeries.lo = N3.frac (7464063690074492648878448297749621135423182547239785564834321828212264345160615531086949037843607175078576926714103835327058155606060254001338652355403643) (((385 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_a386a6c50057927a
  have hBridge5 : q11EdgeS001G013082P01AtanSeries.hi = N3.frac (7464063690221205796624037592140420401413927595446782342500316527762964567868014029380975598526354032281424272637338635208055561500643204584772038839296133) (((385 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_d80a666a3ab821c9
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (((385 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt8 : (((385 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt9 : ((0 : Int) * ((385 * 2 ^ 507 : Nat) : Int) + (7464063690074492648878448297749621135423182547239785564834321828212264345160615531086949037843607175078576926714103835327058155606060254001338652355403643 : Int) * 1) * (((385 * 2 ^ 507 : Nat) : Int) : Int) = (7464063690074492648878448297749621135423182547239785564834321828212264345160615531086949037843607175078576926714103835327058155606060254001338652355403643 : Int) * 1 * ((385 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge10 : ((0 : Rat) + q11EdgeS001G013082P01AtanSeries.lo) = N3.frac (7464063690074492648878448297749621135423182547239785564834321828212264345160615531086949037843607175078576926714103835327058155606060254001338652355403643) (((385 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge4).trans (N3.add hInt6 hInt7 hInt8 hInt9)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((385 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt13 : (((385 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt14 : ((0 : Int) * ((385 * 2 ^ 507 : Nat) : Int) + (7464063690221205796624037592140420401413927595446782342500316527762964567868014029380975598526354032281424272637338635208055561500643204584772038839296133 : Int) * 1) * (((385 * 2 ^ 507 : Nat) : Int) : Int) = (7464063690221205796624037592140420401413927595446782342500316527762964567868014029380975598526354032281424272637338635208055561500643204584772038839296133 : Int) * 1 * ((385 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge15 : ((0 : Rat) + q11EdgeS001G013082P01AtanSeries.hi) = N3.frac (7464063690221205796624037592140420401413927595446782342500316527762964567868014029380975598526354032281424272637338635208055561500643204584772038839296133) (((385 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge5).trans (N3.add hInt11 hInt12 hInt13 hInt14)
  have hBridge16 : q11EdgeS001G013082P01AtanShifted.lo = N3.frac (7464063690074492648878448297749621135423182547239785564834321828212264345160615531086949037843607175078576926714103835327058155606060254001338652355403643) (((385 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_ca19f3e2e913a75a
  have hBridge17 : q11EdgeS001G013082P01AtanShifted.hi = N3.frac (7464063690221205796624037592140420401413927595446782342500316527762964567868014029380975598526354032281424272637338635208055561500643204584772038839296133) (((385 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_ab7494dfb0d1e229
  have hInt18 : (((385 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt19 : (((385 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt20 : (7464063690074492648878448297749621135423182547239785564834321828212264345160615531086949037843607175078576926714103835327058155606060254001338652355403643 : Int) * ((385 * 2 ^ 507 : Nat) : Int) = (7464063690074492648878448297749621135423182547239785564834321828212264345160615531086949037843607175078576926714103835327058155606060254001338652355403643 : Int) * ((385 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge21 : ((0 : Rat) + q11EdgeS001G013082P01AtanSeries.lo) = q11EdgeS001G013082P01AtanShifted.lo := by simpa only [hBridge10, hBridge16] using N3.eq hInt18 hInt19 hInt20
  have hInt22 : (((385 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt23 : (((385 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt24 : (7464063690221205796624037592140420401413927595446782342500316527762964567868014029380975598526354032281424272637338635208055561500643204584772038839296133 : Int) * ((385 * 2 ^ 507 : Nat) : Int) = (7464063690221205796624037592140420401413927595446782342500316527762964567868014029380975598526354032281424272637338635208055561500643204584772038839296133 : Int) * ((385 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge25 : ((0 : Rat) + q11EdgeS001G013082P01AtanSeries.hi) = q11EdgeS001G013082P01AtanShifted.hi := by simpa only [hBridge15, hBridge17] using N3.eq hInt22 hInt23 hInt24
  simp only [q11QIFields082, q11EdgeS001G013082P01AtanIndex, atTab, add, pt]
  exact ⟨hBridge21, hBridge25⟩
private theorem root158SharedFracBridge_908ef858acf29536 : q11EdgeS001G013082P01AtanPositive.lo = N3.frac (4690653150619369081702662320485446121004584625955824967738717942261114381792746727104095959138181048682778463995955270054116354248321048571052632713061843112825034582863) (((7343292236328125 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS001G013082P01AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_3375a0ab35d4fa36 : q11EdgeS001G013082P01AtanPositive.hi = N3.frac (4690653150622167412935727977913737606271498898064004388377225314157776357402260610530627062808622841505160153004140419899296405763206259601633239526431568356361795851441) (((7343292236328125 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS001G013082P01AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G013082P01AtanPositive_exact : atanP q11EdgeS001G013082P01AtanMagnitude = q11EdgeS001G013082P01AtanPositive := by
  refine q11AtanP082_exact q11EdgeS001G013082P01AtanMagnitude q11EdgeS001G013082P01AtanReduced q11EdgeS001G013082P01AtanShifted q11EdgeS001G013082P01AtanPositive
    q11EdgeS001G013082P01AtanReduced_exact q11EdgeS001G013082P01AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G013082P01AtanMagnitude = N3.frac (79316979723780622367) (3672679815625000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (3672679815625000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 3672679815624999999 rfl
  have hInt7 : (1 : Int) * 3672679815625000000 < (79316979723780622367 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 75644299908155622366 rfl
  have hBridge8 : (1 : Rat) < q11EdgeS001G013082P01AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS001G013082P01AtanShifted.lo = N3.frac (7464063690074492648878448297749621135423182547239785564834321828212264345160615531086949037843607175078576926714103835327058155606060254001338652355403643) (((385 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_ca19f3e2e913a75a
  have hBridge24 : q11EdgeS001G013082P01AtanShifted.hi = N3.frac (7464063690221205796624037592140420401413927595446782342500316527762964567868014029380975598526354032281424272637338635208055561500643204584772038839296133) (((385 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_ab7494dfb0d1e229
  have hInt25 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (((385 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt32 : (((7343292236328125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 7343292236328125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 7343292236328124)
  have hInt33 : ((157079632679489661923 : Int) * ((385 * 2 ^ 507 : Nat) : Int) - (7464063690221205796624037592140420401413927595446782342500316527762964567868014029380975598526354032281424272637338635208055561500643204584772038839296133 : Int) * 100000000000000000000) * (((7343292236328125 * 2 ^ 507 : Nat) : Int) : Int) = (4690653150619369081702662320485446121004584625955824967738717942261114381792746727104095959138181048682778463995955270054116354248321048571052632713061843112825034582863 : Int) * 100000000000000000000 * ((385 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS001G013082P01AtanShifted.hi) = N3.frac (4690653150619369081702662320485446121004584625955824967738717942261114381792746727104095959138181048682778463995955270054116354248321048571052632713061843112825034582863) (((7343292236328125 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (((385 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt42 : (((7343292236328125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 7343292236328125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 7343292236328124)
  have hInt43 : ((314159265358979323847 : Int) * ((385 * 2 ^ 507 : Nat) : Int) - (7464063690074492648878448297749621135423182547239785564834321828212264345160615531086949037843607175078576926714103835327058155606060254001338652355403643 : Int) * 200000000000000000000) * (((7343292236328125 * 2 ^ 507 : Nat) : Int) : Int) = (4690653150622167412935727977913737606271498898064004388377225314157776357402260610530627062808622841505160153004140419899296405763206259601633239526431568356361795851441 : Int) * 200000000000000000000 * ((385 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS001G013082P01AtanShifted.lo) = N3.frac (4690653150622167412935727977913737606271498898064004388377225314157776357402260610530627062808622841505160153004140419899296405763206259601633239526431568356361795851441) (((7343292236328125 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS001G013082P01AtanPositive.lo = N3.frac (4690653150619369081702662320485446121004584625955824967738717942261114381792746727104095959138181048682778463995955270054116354248321048571052632713061843112825034582863) (((7343292236328125 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_908ef858acf29536
  have hBridge46 : q11EdgeS001G013082P01AtanPositive.hi = N3.frac (4690653150622167412935727977913737606271498898064004388377225314157776357402260610530627062808622841505160153004140419899296405763206259601633239526431568356361795851441) (((7343292236328125 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_3375a0ab35d4fa36
  have hInt47 : (((7343292236328125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 7343292236328125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 7343292236328124)
  have hInt48 : (((7343292236328125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 7343292236328125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 7343292236328124)
  have hInt49 : (4690653150619369081702662320485446121004584625955824967738717942261114381792746727104095959138181048682778463995955270054116354248321048571052632713061843112825034582863 : Int) * ((7343292236328125 * 2 ^ 507 : Nat) : Int) = (4690653150619369081702662320485446121004584625955824967738717942261114381792746727104095959138181048682778463995955270054116354248321048571052632713061843112825034582863 : Int) * ((7343292236328125 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS001G013082P01AtanShifted.hi) = q11EdgeS001G013082P01AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((7343292236328125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 7343292236328125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 7343292236328124)
  have hInt52 : (((7343292236328125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 7343292236328125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 7343292236328124)
  have hInt53 : (4690653150622167412935727977913737606271498898064004388377225314157776357402260610530627062808622841505160153004140419899296405763206259601633239526431568356361795851441 : Int) * ((7343292236328125 * 2 ^ 507 : Nat) : Int) = (4690653150622167412935727977913737606271498898064004388377225314157776357402260610530627062808622841505160153004140419899296405763206259601633239526431568356361795851441 : Int) * ((7343292236328125 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS001G013082P01AtanShifted.lo) = q11EdgeS001G013082P01AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS001G013082P01AtanValue_exact : atanI q11EdgeS001G013082P01AtanArgument = q11EdgeS001G013082P01AtanValue := by
  refine q11AtanI082_exact q11EdgeS001G013082P01AtanArgument q11EdgeS001G013082P01AtanMagnitude q11EdgeS001G013082P01AtanPositive q11EdgeS001G013082P01AtanValue
    q11EdgeS001G013082P01AtanMagnitude_exact q11EdgeS001G013082P01AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G013082P01AtanArgument = N3.frac (79316979723780622367) (3672679815625000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (3672679815625000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 3672679815624999999 rfl
  have hInt7 : (0 : Int) * 3672679815625000000 ≤ (79316979723780622367 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 79316979723780622367 rfl
  have hBridge8 : (0 : Rat) ≤ q11EdgeS001G013082P01AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS001G013082P01AtanPositive.lo = N3.frac (4690653150619369081702662320485446121004584625955824967738717942261114381792746727104095959138181048682778463995955270054116354248321048571052632713061843112825034582863) (((7343292236328125 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_908ef858acf29536
  have hBridge10 : q11EdgeS001G013082P01AtanPositive.hi = N3.frac (4690653150622167412935727977913737606271498898064004388377225314157776357402260610530627062808622841505160153004140419899296405763206259601633239526431568356361795851441) (((7343292236328125 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_3375a0ab35d4fa36
  have hInt11 : 0 < ((7343292236328125 * 2 ^ 507) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 7343292236328125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 7343292236328124)
  have hInt12 : (1676233567321 : Int) * ((7343292236328125 * 2 ^ 507 : Nat) : Int) ≤ (4690653150619369081702662320485446121004584625955824967738717942261114381792746727104095959138181048682778463995955270054116354248321048571052632713061843112825034582863 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 1154319057707781695352667121792452187921912735256541635743436270111798209931537325852306053138996959006495783440409005320443226057153478502695676279388596087190284402688 rfl
  have hInt13 : (4690653150619369081702662320485446121004584625955824967738717942261114381792746727104095959138181048682778463995955270054116354248321048571052632713061843112825034582863 : Int) * 1099511627776 < ((1676233567321 : Int)+1) * ((7343292236328125 * 2 ^ 507 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 1922476313483660247897035107891692523023905594154053930543348829294968175849223669338267642040380727768629639872849362205310298772353055495183921186211403912809715597311 rfl
  have hBridge14 : (rdn q11EdgeS001G013082P01AtanPositive.lo) = N3.frac (1676233567321) 1099511627776 := root129_rdn_cert (1676233567321 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((7343292236328125 * 2 ^ 507) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 7343292236328125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 7343292236328124)
  have hInt16 : ((1676233567323 : Int)-1) * ((7343292236328125 * 2 ^ 507 : Nat) : Int) < (4690653150622167412935727977913737606271498898064004388377225314157776357402260610530627062808622841505160153004140419899296405763206259601633239526431568356361795851441 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 1154321415640781985767321852533940639286644355955795810531256433965651542527098632442996241156263398797231453991543466729662775250600456250798921052771001796497785225215 rfl
  have hInt17 : (4690653150622167412935727977913737606271498898064004388377225314157776357402260610530627062808622841505160153004140419899296405763206259601633239526431568356361795851441 : Int) * 1099511627776 ≤ (1676233567323 : Int) * ((7343292236328125 * 2 ^ 507 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 1922473955550659957482380377150204071659173973454799755755528665441114843253662362747577454023114287977893969321714900796090749578906077747080676412828998203502214774784 rfl
  have hBridge18 : (rup q11EdgeS001G013082P01AtanPositive.hi) = N3.frac (1676233567323) 1099511627776 := root129_rup_cert (1676233567323 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS001G013082P01AtanValue.lo = N3.frac (1676233567321) (1099511627776) := rfl
  have hBridge20 : q11EdgeS001G013082P01AtanValue.hi = N3.frac (1676233567323) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1676233567321 : Int) * 1099511627776 = (1676233567321 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn q11EdgeS001G013082P01AtanPositive.lo) = q11EdgeS001G013082P01AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1676233567323 : Int) * 1099511627776 = (1676233567323 : Int) * 1099511627776 := rfl
  have hBridge28 : (rup q11EdgeS001G013082P01AtanPositive.hi) = q11EdgeS001G013082P01AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS001G013082P01 : EV := ⟨⟨((-494201747407 : Rat) / 1099511627776), ((-123550436851 : Rat) / 274877906944)⟩, ⟨((389048947123 : Rat) / 549755813888), ((778097894247 : Rat) / 1099511627776)⟩, ⟨((1676233567321 : Rat) / 1099511627776), ((1676233567323 : Rat) / 1099511627776)⟩⟩
theorem q11EdgeS001G013082P01AtU_exact : edge q11EdgeS001G013082P01U q11EdgeS001G013082Y = q11EdgeS001G013082P01 := by
  refine q11Edge082_exact q11EdgeS001G013082P01U q11EdgeS001G013082Y q11EdgeS001G013082P01LogArgument q11EdgeS001G013082P01AtanArgument q11EdgeS001G013082P01LogValue q11EdgeS001G013082P01AtanValue q11EdgeS001G013082P01
    q11EdgeS001G013082P01LogArgument_exact q11EdgeS001G013082P01AtanArgument_exact q11EdgeS001G013082P01LogValue_exact q11EdgeS001G013082P01AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G013082P01U = N3.frac (79316979723780622367) (39128346870181602500) := rfl
  have hBridge5 : q11EdgeS001G013082Y = N3.frac (1469071926250000) (15651338748072641) := rfl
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
  have hInt17 : 0 < (39128346870181602500 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 39128346870181602499 rfl
  have hInt18 : (0 : Int) * 39128346870181602500 ≤ (79316979723780622367 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 79316979723780622367 rfl
  have hBridge19 : (0 : Rat) ≤ q11EdgeS001G013082P01U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt21 : 0 < (15651338748072641 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 15651338748072640 rfl
  have hInt22 : (0 : Int) * 15651338748072641 ≤ (1469071926250000 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1469071926250000 rfl
  have hBridge23 : (0 : Rat) ≤ q11EdgeS001G013082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS001G013082P01LogValue.lo = N3.frac (389048947123) (274877906944) := rfl
  have hBridge25 : q11EdgeS001G013082P01LogValue.hi = N3.frac (778097894247) (549755813888) := rfl
  have hInt26 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) * (389048947123 : Int) * (549755813888 : Int) = (389048947123 : Int) * 2 * 274877906944 := rfl
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS001G013082P01LogValue.lo) = N3.frac (389048947123) (549755813888) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1 : Int) * (778097894247 : Int) * (1099511627776 : Int) = (778097894247 : Int) * 2 * 549755813888 := rfl
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS001G013082P01LogValue.hi) = N3.frac (778097894247) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS001G013082P01AtanValue.lo = N3.frac (1676233567321) (1099511627776) := rfl
  have hBridge37 : q11EdgeS001G013082P01AtanValue.hi = N3.frac (1676233567323) (1099511627776) := rfl
  have hInt38 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : ((389048947123 : Int) * 1 - (1 : Int) * 549755813888) * (549755813888 : Int) = (-160706866765 : Int) * 549755813888 * 1 := rfl
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G013082P01LogValue.lo) - (1 : Rat)) = N3.frac (-160706866765) (549755813888) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (39128346870181602500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt44 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (4302207235941732872150319104000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (79316979723780622367 : Int) * (-160706866765 : Int) * (4302207235941732872150319104000 : Int) = (-2549356658534363796164449586551 : Int) * 39128346870181602500 * 549755813888 := rfl
  have hBridge47 : (q11EdgeS001G013082P01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G013082P01LogValue.lo) - (1 : Rat))) = N3.frac (-2549356658534363796164449586551) (4302207235941732872150319104000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (15651338748072641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt50 : (1075551808985433218037579776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (1469071926250000 : Int) * (1676233567321 : Int) * (1075551808985433218037579776 : Int) = (153906729724323157629765625 : Int) * 15651338748072641 * 1099511627776 := rfl
  have hBridge52 : (q11EdgeS001G013082Y * q11EdgeS001G013082P01AtanValue.lo) = N3.frac (153906729724323157629765625) (1075551808985433218037579776) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (4302207235941732872150319104000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (1075551808985433218037579776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt55 : (4302207235941732872150319104000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt56 : ((-2549356658534363796164449586551 : Int) * 1075551808985433218037579776 + (153906729724323157629765625 : Int) * 4302207235941732872150319104000) * (4302207235941732872150319104000 : Int) = (-1933729739637071165645387086551 : Int) * 4302207235941732872150319104000 * 1075551808985433218037579776 := rfl
  have hBridge57 : ((q11EdgeS001G013082P01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G013082P01LogValue.lo) - (1 : Rat))) + (q11EdgeS001G013082Y * q11EdgeS001G013082P01AtanValue.lo)) = N3.frac (-1933729739637071165645387086551) (4302207235941732872150319104000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt59 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt60 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt61 : ((778097894247 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (-321413733529 : Int) * 1099511627776 * 1 := rfl
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G013082P01LogValue.hi) - (1 : Rat)) = N3.frac (-321413733529) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (39128346870181602500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt64 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt65 : (43022072359417328721503191040000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt66 : (79316979723780622367 : Int) * (-321413733529 : Int) * (43022072359417328721503191040000 : Int) = (-25493566585264320981920715243143 : Int) * 39128346870181602500 * 1099511627776 := rfl
  have hBridge67 : (q11EdgeS001G013082P01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G013082P01LogValue.hi) - (1 : Rat))) = N3.frac (-25493566585264320981920715243143) (43022072359417328721503191040000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (15651338748072641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : (1075551808985433218037579776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt71 : (1469071926250000 : Int) * (1676233567323 : Int) * (1075551808985433218037579776 : Int) = (153906729724506791620546875 : Int) * 15651338748072641 * 1099511627776 := rfl
  have hBridge72 : (q11EdgeS001G013082Y * q11EdgeS001G013082P01AtanValue.hi) = N3.frac (153906729724506791620546875) (1075551808985433218037579776) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (43022072359417328721503191040000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (1075551808985433218037579776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (43022072359417328721503191040000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : ((-25493566585264320981920715243143 : Int) * 1075551808985433218037579776 + (153906729724506791620546875 : Int) * 43022072359417328721503191040000) * (43022072359417328721503191040000 : Int) = (-19337297396284049317098840243143 : Int) * 43022072359417328721503191040000 * 1075551808985433218037579776 := rfl
  have hBridge77 : ((q11EdgeS001G013082P01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G013082P01LogValue.hi) - (1 : Rat))) + (q11EdgeS001G013082Y * q11EdgeS001G013082P01AtanValue.hi)) = N3.frac (-19337297396284049317098840243143) (43022072359417328721503191040000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (4302207235941732872150319104000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt79 : (-494201747407 : Int) * 4302207235941732872150319104000 ≤ (-1933729739637071165645387086551 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2227135840387341650154355687424 rfl
  have hInt80 : (-1933729739637071165645387086551 : Int) * 1099511627776 < ((-494201747407 : Int)+1) * 4302207235941732872150319104000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2075071395554391221995963416575 rfl
  have hBridge81 : (rdn ((q11EdgeS001G013082P01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G013082P01LogValue.lo) - (1 : Rat))) + (q11EdgeS001G013082Y * q11EdgeS001G013082P01AtanValue.lo))) = N3.frac (-494201747407) 1099511627776 := root129_rdn_cert (-494201747407 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (43022072359417328721503191040000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt83 : ((-494201747404 : Int)-1) * 43022072359417328721503191040000 < (-19337297396284049317098840243143 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 31513463496164584631603698860031 rfl
  have hInt84 : (-19337297396284049317098840243143 : Int) * 1099511627776 ≤ (-494201747404 : Int) * 43022072359417328721503191040000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 11508608863252744089899492179968 rfl
  have hBridge85 : (rup ((q11EdgeS001G013082P01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G013082P01LogValue.hi) - (1 : Rat))) + (q11EdgeS001G013082Y * q11EdgeS001G013082P01AtanValue.hi))) = N3.frac (-494201747404) 1099511627776 := root129_rup_cert (-494201747404 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS001G013082P01.g.lo = N3.frac (-494201747407) (1099511627776) := rfl
  have hInt87 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (-494201747407 : Int) * 1099511627776 = (-494201747407 : Int) * 1099511627776 := rfl
  have hBridge90 : (rdn ((q11EdgeS001G013082P01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G013082P01LogValue.lo) - (1 : Rat))) + (q11EdgeS001G013082Y * q11EdgeS001G013082P01AtanValue.lo))) = q11EdgeS001G013082P01.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS001G013082P01.g.hi = N3.frac (-123550436851) (274877906944) := rfl
  have hInt92 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (-494201747404 : Int) * 274877906944 = (-123550436851 : Int) * 1099511627776 := rfl
  have hBridge95 : (rup ((q11EdgeS001G013082P01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G013082P01LogValue.hi) - (1 : Rat))) + (q11EdgeS001G013082Y * q11EdgeS001G013082P01AtanValue.hi))) = q11EdgeS001G013082P01.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS001G013082P01.l.lo = N3.frac (389048947123) (549755813888) := rfl
  have hInt97 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (389048947123 : Int) * 549755813888 = (389048947123 : Int) * 549755813888 := rfl
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS001G013082P01LogValue.lo) = q11EdgeS001G013082P01.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS001G013082P01.l.hi = N3.frac (778097894247) (1099511627776) := rfl
  have hInt102 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (778097894247 : Int) * 1099511627776 = (778097894247 : Int) * 1099511627776 := rfl
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS001G013082P01LogValue.hi) = q11EdgeS001G013082P01.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS001G013082P01.a.lo = N3.frac (1676233567321) (1099511627776) := rfl
  have hInt107 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (1676233567321 : Int) * 1099511627776 = (1676233567321 : Int) * 1099511627776 := rfl
  have hBridge110 : q11EdgeS001G013082P01AtanValue.lo = q11EdgeS001G013082P01.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS001G013082P01.a.hi = N3.frac (1676233567323) (1099511627776) := rfl
  have hInt112 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt113 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt114 : (1676233567323 : Int) * 1099511627776 = (1676233567323 : Int) * 1099511627776 := rfl
  have hBridge115 : q11EdgeS001G013082P01AtanValue.hi = q11EdgeS001G013082P01.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS001G013082P01_exact : edge (q11EdgeS001G013082X - pinnedEdge 1) q11EdgeS001G013082Y = q11EdgeS001G013082P01 := by
  rw [q11EdgeS001G013082P01U_exact]
  exact q11EdgeS001G013082P01AtU_exact

end Li2Lean.P0.Q11Data
end
