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
def q11EdgeS002G028082P03U : Rat := ((34687629200048317839 : Rat) / 19667136932342211250)
def q11EdgeS002G028082P03LogArgument : Rat := ((1217149679322696851318398338463565629921 : Rat) / 386796275115499003650958878539626562500)
def q11EdgeS002G028082P03AtanArgument : Rat := ((34687629200048317839 : Rat) / 3730691598437500000)
theorem q11EdgeS002G028082P03U_exact : q11EdgeS002G028082X - pinnedEdge 3 = q11EdgeS002G028082P03U := by
  have hBridge1 : q11EdgeS002G028082X = N3.frac (187918359131048799481) (78668547729368845000) := rfl
  have hBridge2 : pinnedEdge 3 = N3.frac (20) (32) := by simp only [pinnedEdge, pinnedEdge32Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (78668547729368845000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (32 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (19667136932342211250 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((187918359131048799481 : Int) * 32 - (20 : Int) * 78668547729368845000) * (19667136932342211250 : Int) = (34687629200048317839 : Int) * 78668547729368845000 * 32 := rfl
  have hBridge7 : (q11EdgeS002G028082X - pinnedEdge 3) = N3.frac (34687629200048317839) (19667136932342211250) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS002G028082P03U = N3.frac (34687629200048317839) (19667136932342211250) := rfl
  have hInt9 : (19667136932342211250 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (19667136932342211250 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (34687629200048317839 : Int) * 19667136932342211250 = (34687629200048317839 : Int) * 19667136932342211250 := rfl
  have hBridge12 : (q11EdgeS002G028082X - pinnedEdge 3) = q11EdgeS002G028082P03U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS002G028082P03LogArgument_exact : q11EdgeS002G028082P03U ^ 2 + q11EdgeS002G028082Y ^ 2 = q11EdgeS002G028082P03LogArgument := by
  have hBridge1 : q11EdgeS002G028082P03U = N3.frac (34687629200048317839) (19667136932342211250) := rfl
  have hInt2 : (19667136932342211250 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (19667136932342211250 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (386796275115499003650958878539626562500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (34687629200048317839 : Int) * (34687629200048317839 : Int) * (386796275115499003650958878539626562500 : Int) = (1203231619520044702565956932213565629921 : Int) * 19667136932342211250 * 19667136932342211250 := rfl
  have hBridge6 : (q11EdgeS002G028082P03U * q11EdgeS002G028082P03U) = N3.frac (1203231619520044702565956932213565629921) (386796275115499003650958878539626562500) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G028082P03U ^ 2) = (q11EdgeS002G028082P03U * q11EdgeS002G028082P03U) := pow_two q11EdgeS002G028082P03U
  have hBridge8 : (q11EdgeS002G028082P03U ^ 2) = N3.frac (1203231619520044702565956932213565629921) (386796275115499003650958878539626562500) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G028082Y = N3.frac (2984553278750000) (15733709545873769) := rfl
  have hInt10 : (15733709545873769 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (15733709545873769 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (247549616073919362336613682265361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2984553278750000 : Int) * (2984553278750000 : Int) * (247549616073919362336613682265361 : Int) = (8907558273697375201562500000000 : Int) * 15733709545873769 * 15733709545873769 := rfl
  have hBridge14 : (q11EdgeS002G028082Y * q11EdgeS002G028082Y) = N3.frac (8907558273697375201562500000000) (247549616073919362336613682265361) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge9).trans (N3.mul hInt10 hInt11 hInt12 hInt13)
  have hBridge15 : (q11EdgeS002G028082Y ^ 2) = (q11EdgeS002G028082Y * q11EdgeS002G028082Y) := pow_two q11EdgeS002G028082Y
  have hBridge16 : (q11EdgeS002G028082Y ^ 2) = N3.frac (8907558273697375201562500000000) (247549616073919362336613682265361) := hBridge15.trans hBridge14
  have hInt17 : (386796275115499003650958878539626562500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (247549616073919362336613682265361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (386796275115499003650958878539626562500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : ((1203231619520044702565956932213565629921 : Int) * 247549616073919362336613682265361 + (8907558273697375201562500000000 : Int) * 386796275115499003650958878539626562500) * (386796275115499003650958878539626562500 : Int) = (1217149679322696851318398338463565629921 : Int) * 386796275115499003650958878539626562500 * 247549616073919362336613682265361 := rfl
  have hBridge21 : ((q11EdgeS002G028082P03U ^ 2) + (q11EdgeS002G028082Y ^ 2)) = N3.frac (1217149679322696851318398338463565629921) (386796275115499003650958878539626562500) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS002G028082P03LogArgument = N3.frac (1217149679322696851318398338463565629921) (386796275115499003650958878539626562500) := rfl
  have hInt23 : (386796275115499003650958878539626562500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (386796275115499003650958878539626562500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1217149679322696851318398338463565629921 : Int) * 386796275115499003650958878539626562500 = (1217149679322696851318398338463565629921 : Int) * 386796275115499003650958878539626562500 := rfl
  have hBridge26 : ((q11EdgeS002G028082P03U ^ 2) + (q11EdgeS002G028082Y ^ 2)) = q11EdgeS002G028082P03LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS002G028082P03AtanArgument_exact : q11EdgeS002G028082P03U / q11EdgeS002G028082Y = q11EdgeS002G028082P03AtanArgument := by
  have hBridge1 : q11EdgeS002G028082P03U = N3.frac (34687629200048317839) (19667136932342211250) := rfl
  have hBridge2 : q11EdgeS002G028082Y = N3.frac (2984553278750000) (15733709545873769) := rfl
  have hInt3 : (19667136932342211250 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (15733709545873769 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (3730691598437500000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (2984553278750000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (34687629200048317839 : Int) * 15733709545873769 * (3730691598437500000 : Int) = (34687629200048317839 : Int) * 19667136932342211250 * (2984553278750000 : Int) := rfl
  have hBridge8 : (q11EdgeS002G028082P03U / q11EdgeS002G028082Y) = N3.frac (34687629200048317839) (3730691598437500000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS002G028082P03AtanArgument = N3.frac (34687629200048317839) (3730691598437500000) := rfl
  have hInt10 : (3730691598437500000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (3730691598437500000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (34687629200048317839 : Int) * 3730691598437500000 = (34687629200048317839 : Int) * 3730691598437500000 := rfl
  have hBridge13 : (q11EdgeS002G028082P03U / q11EdgeS002G028082Y) = q11EdgeS002G028082P03AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS002G028082P03LogK : Int := 2
def q11EdgeS002G028082P03LogDown : Rat := ((864970988125 : Rat) / 1099511627776)
def q11EdgeS002G028082P03LogUp : Rat := ((432485494063 : Rat) / 549755813888)
def q11EdgeS002G028082P03LogY : Rat := ((-234540639651 : Rat) / 1964482615901)
theorem q11EdgeS002G028082P03LogK_exact : logRed q11EdgeS002G028082P03LogArgument = q11EdgeS002G028082P03LogK := by
  have hBridge1 : q11EdgeS002G028082P03LogArgument = N3.frac (1217149679322696851318398338463565629921) (386796275115499003650958878539626562500) := rfl
  have hInt2 : (386796275115499003650958878539626562500 : Nat) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.natNe0 _ rfl
  have hInt3 : (12439937865864926475507240848107973481 : Int) * 1217149679322696851318398338463565629921 + (-39145326256594696825105050285390751538 : Int) * 386796275115499003650958878539626562500 = 1 := rfl
  have hBridge4 : q11EdgeS002G028082P03LogArgument.num = (1217149679322696851318398338463565629921 : Int) ∧ q11EdgeS002G028082P03LogArgument.den = (386796275115499003650958878539626562500 : Nat) := N3.canonical hInt2 (12439937865864926475507240848107973481) (-39145326256594696825105050285390751538) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 129 ≤ 1217149679322696851318398338463565629921 := Nat.le_of_ble_eq_true rfl
  have hInt6 : (1217149679322696851318398338463565629921 : Nat) < 2 ^ (129 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge7 : Nat.log2 1217149679322696851318398338463565629921 = 129 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 128 ≤ 386796275115499003650958878539626562500 := Nat.le_of_ble_eq_true rfl
  have hInt9 : (386796275115499003650958878539626562500 : Nat) < 2 ^ (128 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge10 : Nat.log2 386796275115499003650958878539626562500 = 128 := N3.log2 hInt8 hInt9
  have hBridge11 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt12 : 0 ≤ (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1 rfl
  have hInt13 : ((2 : Int) ^ 1) = 2 := rfl
  have hBridge14 : pow2z (1 : Int) = (2 : Rat) := by rw [root129_pow2z_nonneg _ hInt12]; exact_mod_cast hInt13
  have hBridge15 : pow2z (1 : Int) = (2 : Rat) := hBridge14
  have hBridge16 : pow2z (1 : Int) = N3.frac (2) (1) := hBridge15.trans hBridge11
  have hInt17 : (386796275115499003650958878539626562500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (773592550230998007301917757079253125000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1217149679322696851318398338463565629921 : Int) * 1 * (773592550230998007301917757079253125000 : Int) = (1217149679322696851318398338463565629921 : Int) * 386796275115499003650958878539626562500 * (2 : Int) := rfl
  have hBridge22 : (q11EdgeS002G028082P03LogArgument / pow2z (1 : Int)) = N3.frac (1217149679322696851318398338463565629921) (773592550230998007301917757079253125000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt40 : 0 < (773592550230998007301917757079253125000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 773592550230998007301917757079253124999 rfl
  have hInt41 : (4 : Int) * 773592550230998007301917757079253125000 < (1217149679322696851318398338463565629921 : Int) * 3 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 557078837044098524747523987073684389762 rfl
  have hBridge42 : ((4 : Rat) / (3 : Rat)) < (q11EdgeS002G028082P03LogArgument / pow2z (1 : Int)) := by simpa only [hBridge30, hBridge22] using N3.lt hInt39 hInt40 hInt41
  have hInt43 : (129 : Int) - 128 = 1 := rfl
  have he : (Nat.log2 q11EdgeS002G028082P03LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS002G028082P03LogArgument.den : Int) = 1 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 1217149679322696851318398338463565629921 : Int) - (Nat.log2 386796275115499003650958878539626562500 : Int)) = 1
    rw [hBridge7, hBridge10]
    exact hInt43
  exact root129_logRed_upper q11EdgeS002G028082P03LogArgument (1) he hBridge42
theorem q11EdgeS002G028082P03LogDown_exact : rdn (q11EdgeS002G028082P03LogArgument / pow2z q11EdgeS002G028082P03LogK) = q11EdgeS002G028082P03LogDown := by
  have hBridge1 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt2 : 0 ≤ (2 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hInt3 : ((2 : Int) ^ 2) = 4 := rfl
  have hBridge4 : pow2z (2 : Int) = (4 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (2 : Int) = (4 : Rat) := hBridge4
  have hBridge6 : pow2z (2 : Int) = N3.frac (4) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS002G028082P03LogK = pow2z (2 : Int) := by simp only [q11EdgeS002G028082P03LogK]
  have hBridge8 : pow2z q11EdgeS002G028082P03LogK = N3.frac (4) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G028082P03LogArgument = N3.frac (1217149679322696851318398338463565629921) (386796275115499003650958878539626562500) := rfl
  have hInt10 : (386796275115499003650958878539626562500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1547185100461996014603835514158506250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1217149679322696851318398338463565629921 : Int) * 1 * (1547185100461996014603835514158506250000 : Int) = (1217149679322696851318398338463565629921 : Int) * 386796275115499003650958878539626562500 * (4 : Int) := rfl
  have hBridge15 : (q11EdgeS002G028082P03LogArgument / pow2z q11EdgeS002G028082P03LogK) = N3.frac (1217149679322696851318398338463565629921) (1547185100461996014603835514158506250000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (1547185100461996014603835514158506250000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : (864970988125 : Int) * 1547185100461996014603835514158506250000 ≤ (1217149679322696851318398338463565629921 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 244737413590473684598257686957239035696 rfl
  have hInt18 : (1217149679322696851318398338463565629921 : Int) * 1099511627776 < ((864970988125 : Int)+1) * 1547185100461996014603835514158506250000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1302447686871522330005577827201267214303 rfl
  have hBridge19 : (rdn (q11EdgeS002G028082P03LogArgument / pow2z q11EdgeS002G028082P03LogK)) = N3.frac (864970988125) 1099511627776 := root129_rdn_cert (864970988125 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS002G028082P03LogDown = N3.frac (864970988125) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (864970988125 : Int) * 1099511627776 = (864970988125 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn (q11EdgeS002G028082P03LogArgument / pow2z q11EdgeS002G028082P03LogK)) = q11EdgeS002G028082P03LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS002G028082P03LogUp_exact : rup (q11EdgeS002G028082P03LogArgument / pow2z q11EdgeS002G028082P03LogK) = q11EdgeS002G028082P03LogUp := by
  have hBridge1 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt2 : 0 ≤ (2 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hInt3 : ((2 : Int) ^ 2) = 4 := rfl
  have hBridge4 : pow2z (2 : Int) = (4 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (2 : Int) = (4 : Rat) := hBridge4
  have hBridge6 : pow2z (2 : Int) = N3.frac (4) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS002G028082P03LogK = pow2z (2 : Int) := by simp only [q11EdgeS002G028082P03LogK]
  have hBridge8 : pow2z q11EdgeS002G028082P03LogK = N3.frac (4) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G028082P03LogArgument = N3.frac (1217149679322696851318398338463565629921) (386796275115499003650958878539626562500) := rfl
  have hInt10 : (386796275115499003650958878539626562500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1547185100461996014603835514158506250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1217149679322696851318398338463565629921 : Int) * 1 * (1547185100461996014603835514158506250000 : Int) = (1217149679322696851318398338463565629921 : Int) * 386796275115499003650958878539626562500 * (4 : Int) := rfl
  have hBridge15 : (q11EdgeS002G028082P03LogArgument / pow2z q11EdgeS002G028082P03LogK) = N3.frac (1217149679322696851318398338463565629921) (1547185100461996014603835514158506250000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (1547185100461996014603835514158506250000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : ((864970988126 : Int)-1) * 1547185100461996014603835514158506250000 < (1217149679322696851318398338463565629921 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 244737413590473684598257686957239035695 rfl
  have hInt18 : (1217149679322696851318398338463565629921 : Int) * 1099511627776 ≤ (864970988126 : Int) * 1547185100461996014603835514158506250000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1302447686871522330005577827201267214304 rfl
  have hBridge19 : (rup (q11EdgeS002G028082P03LogArgument / pow2z q11EdgeS002G028082P03LogK)) = N3.frac (864970988126) 1099511627776 := root129_rup_cert (864970988126 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS002G028082P03LogUp = N3.frac (432485494063) (549755813888) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (864970988126 : Int) * 549755813888 = (432485494063 : Int) * 1099511627776 := rfl
  have hBridge24 : (rup (q11EdgeS002G028082P03LogArgument / pow2z q11EdgeS002G028082P03LogK)) = q11EdgeS002G028082P03LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS002G028082P03LogY_exact : logCoordinate q11EdgeS002G028082P03LogDown = q11EdgeS002G028082P03LogY := by
  have hBridge1 : q11EdgeS002G028082P03LogDown = N3.frac (864970988125) (1099511627776) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((864970988125 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (-234540639651 : Int) * 1099511627776 * 1 := rfl
  have hBridge7 : (q11EdgeS002G028082P03LogDown - (1 : Rat)) = N3.frac (-234540639651) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : ((864970988125 : Int) * 1 + (1 : Int) * 1099511627776) * (1099511627776 : Int) = (1964482615901 : Int) * 1099511627776 * 1 := rfl
  have hBridge13 : (q11EdgeS002G028082P03LogDown + (1 : Rat)) = N3.frac (1964482615901) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1964482615901 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1964482615901 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (-234540639651 : Int) * 1099511627776 * (1964482615901 : Int) = (-234540639651 : Int) * 1099511627776 * (1964482615901 : Int) := rfl
  have hBridge19 : ((q11EdgeS002G028082P03LogDown - (1 : Rat)) / (q11EdgeS002G028082P03LogDown + (1 : Rat))) = N3.frac (-234540639651) (1964482615901) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS002G028082P03LogDown = ((q11EdgeS002G028082P03LogDown - (1 : Rat)) / (q11EdgeS002G028082P03LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS002G028082P03LogDown = N3.frac (-234540639651) (1964482615901) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS002G028082P03LogY = N3.frac (-234540639651) (1964482615901) := rfl
  have hInt23 : (1964482615901 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1964482615901 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (-234540639651 : Int) * 1964482615901 = (-234540639651 : Int) * 1964482615901 := rfl
  have hBridge26 : logCoordinate q11EdgeS002G028082P03LogDown = q11EdgeS002G028082P03LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS002G028082P03LogH0 : Rat := ((331145593442790217275091887660593734084994100743451602844784654228556665585884340451427025869464482372780897107854890255237612 : Rat) / 329566173512986003224369976658811914791816999250195586047518081149055172694227864664930905755894410356672436961356123804465385)
def q11EdgeS002G028082P03LogH1 : Rat := ((86135595001460208191239853391927326567812946151700764574610486352695451429516289947081648175331330881 : Rat) / 256193144527557816004910286228522741807783353490305233443377149465507924971789319420888601989166317155)
def q11EdgeS002G028082P03LogH2 : Rat := ((4471243969650738793436651977789316086738367892486024240743770492610288635232 : Rat) / 22128392676309897414159241280482021311500452598202144431048366142497620479385)
def q11EdgeS002G028082P03LogH3 : Rat := ((165664441251006251797170194617481467382478297380071 : Rat) / 1146788911951452724205816744932936235325068435917277)
def q11EdgeS002G028082P03LogH4 : Rat := ((42946195234780696979076020 : Rat) / 382060002869546353906138299)
def q11EdgeS002G028082P03LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS002G028082P03LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS002G028082P03LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS002G028082P03LogP1 : Rat := ((55009311647900233401801 : Rat) / 3859191948177235898041801)
def q11EdgeS002G028082P03LogP2 : Rat := ((3026024367975812292119230780330212200710043601 : Rat) / 14893362492876009405270347336791379679546343323601)
def q11EdgeS002G028082P03LogP3 : Rat := ((166459517512121793145875754581320366787368557817908517985555261925401 : Rat) / 57476344613791941335478548780472782627273902852473102418307444525967845401)
def q11EdgeS002G028082P03LogP4 : Rat := ((9156823475583414237094038450602279837334735024337465798044877186260247679668426315321047201 : Rat) / 221812246344205901302952628769283759140937968389874660989936925944162705603280796035401387003607201)
def q11EdgeS002G028082P03LogP5 : Rat := ((503710556273177007259718421836775127815773690487195787218952469792419860102537408671516100703779824254209919409001 : Rat) / 856016035098664943439922017295615363095628569481027496227319691296247201803189258869950404560764702225123212886639282609001)
def q11EdgeS002G028082P03LogP6 : Rat := ((27708770970368381926741508314181405959483660538510532850446900172252811221753582512071009203672678678779429409935767389479770025689010801 : Rat) / 3303530190163369905992116197030008626049838229925763659386258202361739931806170415808450077282590854927626410906624992339474152401104483770236850801)
theorem q11EdgeS002G028082P03LogH6_exact : hsum (q11EdgeS002G028082P03LogY ^ 2) 6 0 = q11EdgeS002G028082P03LogH6 := by
  have hBridge1 : q11EdgeS002G028082P03LogY = N3.frac (-234540639651) (1964482615901) := rfl
  have hInt2 : (1964482615901 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1964482615901 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3859191948177235898041801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-234540639651 : Int) * (-234540639651 : Int) * (3859191948177235898041801 : Int) = (55009311647900233401801 : Int) * 1964482615901 * 1964482615901 := rfl
  have hBridge6 : (q11EdgeS002G028082P03LogY * q11EdgeS002G028082P03LogY) = N3.frac (55009311647900233401801) (3859191948177235898041801) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G028082P03LogY ^ 2) = (q11EdgeS002G028082P03LogY * q11EdgeS002G028082P03LogY) := pow_two q11EdgeS002G028082P03LogY
  have hBridge8 : (q11EdgeS002G028082P03LogY ^ 2) = N3.frac (55009311647900233401801) (3859191948177235898041801) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G028082P03LogH6 = N3.frac (0) (1) := rfl
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge14 : (0 : Rat) = q11EdgeS002G028082P03LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS002G028082P03LogH5_exact : hsum (q11EdgeS002G028082P03LogY ^ 2) 5 1 = q11EdgeS002G028082P03LogH5 := by
  have hBridge1 : q11EdgeS002G028082P03LogY = N3.frac (-234540639651) (1964482615901) := rfl
  have hInt2 : (1964482615901 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1964482615901 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3859191948177235898041801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-234540639651 : Int) * (-234540639651 : Int) * (3859191948177235898041801 : Int) = (55009311647900233401801 : Int) * 1964482615901 * 1964482615901 := rfl
  have hBridge6 : (q11EdgeS002G028082P03LogY * q11EdgeS002G028082P03LogY) = N3.frac (55009311647900233401801) (3859191948177235898041801) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G028082P03LogY ^ 2) = (q11EdgeS002G028082P03LogY * q11EdgeS002G028082P03LogY) := pow_two q11EdgeS002G028082P03LogY
  have hBridge8 : (q11EdgeS002G028082P03LogY ^ 2) = N3.frac (55009311647900233401801) (3859191948177235898041801) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G028082P03LogH5 = N3.frac (1) (11) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G028082P03LogH6 = N3.frac (0) (1) := rfl
  have hInt19 : (3859191948177235898041801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (55009311647900233401801 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 3859191948177235898041801 * 1 := rfl
  have hBridge23 : ((q11EdgeS002G028082P03LogY ^ 2) * q11EdgeS002G028082P03LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS002G028082P03LogY ^ 2) * q11EdgeS002G028082P03LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS002G028082P03LogY ^ 2) * q11EdgeS002G028082P03LogH6)) = q11EdgeS002G028082P03LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G028082P03LogY ^ 2) 5 0 q11EdgeS002G028082P03LogH6 q11EdgeS002G028082P03LogH5 q11EdgeS002G028082P03LogH6_exact hBridge32
theorem q11EdgeS002G028082P03LogH4_exact : hsum (q11EdgeS002G028082P03LogY ^ 2) 4 2 = q11EdgeS002G028082P03LogH4 := by
  have hBridge1 : q11EdgeS002G028082P03LogY = N3.frac (-234540639651) (1964482615901) := rfl
  have hInt2 : (1964482615901 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1964482615901 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3859191948177235898041801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-234540639651 : Int) * (-234540639651 : Int) * (3859191948177235898041801 : Int) = (55009311647900233401801 : Int) * 1964482615901 * 1964482615901 := rfl
  have hBridge6 : (q11EdgeS002G028082P03LogY * q11EdgeS002G028082P03LogY) = N3.frac (55009311647900233401801) (3859191948177235898041801) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G028082P03LogY ^ 2) = (q11EdgeS002G028082P03LogY * q11EdgeS002G028082P03LogY) := pow_two q11EdgeS002G028082P03LogY
  have hBridge8 : (q11EdgeS002G028082P03LogY ^ 2) = N3.frac (55009311647900233401801) (3859191948177235898041801) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G028082P03LogH4 = N3.frac (42946195234780696979076020) (382060002869546353906138299) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G028082P03LogH5 = N3.frac (1) (11) := rfl
  have hInt19 : (3859191948177235898041801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (42451111429949594878459811 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (55009311647900233401801 : Int) * (1 : Int) * (42451111429949594878459811 : Int) = (55009311647900233401801 : Int) * 3859191948177235898041801 * 11 := rfl
  have hBridge23 : ((q11EdgeS002G028082P03LogY ^ 2) * q11EdgeS002G028082P03LogH5) = N3.frac (55009311647900233401801) (42451111429949594878459811) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (42451111429949594878459811 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (382060002869546353906138299 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 42451111429949594878459811 + (55009311647900233401801 : Int) * 9) * (382060002869546353906138299 : Int) = (42946195234780696979076020 : Int) * 9 * 42451111429949594878459811 := rfl
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS002G028082P03LogY ^ 2) * q11EdgeS002G028082P03LogH5)) = N3.frac (42946195234780696979076020) (382060002869546353906138299) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (382060002869546353906138299 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (382060002869546353906138299 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (42946195234780696979076020 : Int) * 382060002869546353906138299 = (42946195234780696979076020 : Int) * 382060002869546353906138299 := rfl
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS002G028082P03LogY ^ 2) * q11EdgeS002G028082P03LogH5)) = q11EdgeS002G028082P03LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G028082P03LogY ^ 2) 4 1 q11EdgeS002G028082P03LogH5 q11EdgeS002G028082P03LogH4 q11EdgeS002G028082P03LogH5_exact hBridge32
theorem q11EdgeS002G028082P03LogH3_exact : hsum (q11EdgeS002G028082P03LogY ^ 2) 3 3 = q11EdgeS002G028082P03LogH3 := by
  have hBridge1 : q11EdgeS002G028082P03LogY = N3.frac (-234540639651) (1964482615901) := rfl
  have hInt2 : (1964482615901 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1964482615901 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3859191948177235898041801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-234540639651 : Int) * (-234540639651 : Int) * (3859191948177235898041801 : Int) = (55009311647900233401801 : Int) * 1964482615901 * 1964482615901 := rfl
  have hBridge6 : (q11EdgeS002G028082P03LogY * q11EdgeS002G028082P03LogY) = N3.frac (55009311647900233401801) (3859191948177235898041801) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G028082P03LogY ^ 2) = (q11EdgeS002G028082P03LogY * q11EdgeS002G028082P03LogY) := pow_two q11EdgeS002G028082P03LogY
  have hBridge8 : (q11EdgeS002G028082P03LogY ^ 2) = N3.frac (55009311647900233401801) (3859191948177235898041801) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G028082P03LogH3 = N3.frac (165664441251006251797170194617481467382478297380071) (1146788911951452724205816744932936235325068435917277) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G028082P03LogH4 = N3.frac (42946195234780696979076020) (382060002869546353906138299) := rfl
  have hInt19 : (3859191948177235898041801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (382060002869546353906138299 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (163826987421636103457973820704705176475009776559611 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (55009311647900233401801 : Int) * (42946195234780696979076020 : Int) * (163826987421636103457973820704705176475009776559611 : Int) = (262493404195735477028053416110898701066931545780 : Int) * 3859191948177235898041801 * 382060002869546353906138299 := rfl
  have hBridge23 : ((q11EdgeS002G028082P03LogY ^ 2) * q11EdgeS002G028082P03LogH4) = N3.frac (262493404195735477028053416110898701066931545780) (163826987421636103457973820704705176475009776559611) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (163826987421636103457973820704705176475009776559611 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1146788911951452724205816744932936235325068435917277 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 163826987421636103457973820704705176475009776559611 + (262493404195735477028053416110898701066931545780 : Int) * 7) * (1146788911951452724205816744932936235325068435917277 : Int) = (165664441251006251797170194617481467382478297380071 : Int) * 7 * 163826987421636103457973820704705176475009776559611 := rfl
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS002G028082P03LogY ^ 2) * q11EdgeS002G028082P03LogH4)) = N3.frac (165664441251006251797170194617481467382478297380071) (1146788911951452724205816744932936235325068435917277) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (1146788911951452724205816744932936235325068435917277 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (1146788911951452724205816744932936235325068435917277 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (165664441251006251797170194617481467382478297380071 : Int) * 1146788911951452724205816744932936235325068435917277 = (165664441251006251797170194617481467382478297380071 : Int) * 1146788911951452724205816744932936235325068435917277 := rfl
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS002G028082P03LogY ^ 2) * q11EdgeS002G028082P03LogH4)) = q11EdgeS002G028082P03LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G028082P03LogY ^ 2) 3 2 q11EdgeS002G028082P03LogH4 q11EdgeS002G028082P03LogH3 q11EdgeS002G028082P03LogH4_exact hBridge32
theorem q11EdgeS002G028082P03LogH2_exact : hsum (q11EdgeS002G028082P03LogY ^ 2) 2 4 = q11EdgeS002G028082P03LogH2 := by
  have hBridge1 : q11EdgeS002G028082P03LogY = N3.frac (-234540639651) (1964482615901) := rfl
  have hInt2 : (1964482615901 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1964482615901 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3859191948177235898041801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-234540639651 : Int) * (-234540639651 : Int) * (3859191948177235898041801 : Int) = (55009311647900233401801 : Int) * 1964482615901 * 1964482615901 := rfl
  have hBridge6 : (q11EdgeS002G028082P03LogY * q11EdgeS002G028082P03LogY) = N3.frac (55009311647900233401801) (3859191948177235898041801) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G028082P03LogY ^ 2) = (q11EdgeS002G028082P03LogY * q11EdgeS002G028082P03LogY) := pow_two q11EdgeS002G028082P03LogY
  have hBridge8 : (q11EdgeS002G028082P03LogY ^ 2) = N3.frac (55009311647900233401801) (3859191948177235898041801) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G028082P03LogH2 = N3.frac (4471243969650738793436651977789316086738367892486024240743770492610288635232) (22128392676309897414159241280482021311500452598202144431048366142497620479385) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G028082P03LogH3 = N3.frac (165664441251006251797170194617481467382478297380071) (1146788911951452724205816744932936235325068435917277) := rfl
  have hInt19 : (3859191948177235898041801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1146788911951452724205816744932936235325068435917277 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (4425678535261979482831848256096404262300090519640428886209673228499524095877 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (55009311647900233401801 : Int) * (165664441251006251797170194617481467382478297380071 : Int) * (4425678535261979482831848256096404262300090519640428886209673228499524095877 : Int) = (9113086877751862120960744338582364887655474569119070906819452822152907871 : Int) * 3859191948177235898041801 * 1146788911951452724205816744932936235325068435917277 := rfl
  have hBridge23 : ((q11EdgeS002G028082P03LogY ^ 2) * q11EdgeS002G028082P03LogH3) = N3.frac (9113086877751862120960744338582364887655474569119070906819452822152907871) (4425678535261979482831848256096404262300090519640428886209673228499524095877) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (4425678535261979482831848256096404262300090519640428886209673228499524095877 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (22128392676309897414159241280482021311500452598202144431048366142497620479385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 4425678535261979482831848256096404262300090519640428886209673228499524095877 + (9113086877751862120960744338582364887655474569119070906819452822152907871 : Int) * 5) * (22128392676309897414159241280482021311500452598202144431048366142497620479385 : Int) = (4471243969650738793436651977789316086738367892486024240743770492610288635232 : Int) * 5 * 4425678535261979482831848256096404262300090519640428886209673228499524095877 := rfl
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS002G028082P03LogY ^ 2) * q11EdgeS002G028082P03LogH3)) = N3.frac (4471243969650738793436651977789316086738367892486024240743770492610288635232) (22128392676309897414159241280482021311500452598202144431048366142497620479385) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (22128392676309897414159241280482021311500452598202144431048366142497620479385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (22128392676309897414159241280482021311500452598202144431048366142497620479385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (4471243969650738793436651977789316086738367892486024240743770492610288635232 : Int) * 22128392676309897414159241280482021311500452598202144431048366142497620479385 = (4471243969650738793436651977789316086738367892486024240743770492610288635232 : Int) * 22128392676309897414159241280482021311500452598202144431048366142497620479385 := rfl
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS002G028082P03LogY ^ 2) * q11EdgeS002G028082P03LogH3)) = q11EdgeS002G028082P03LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G028082P03LogY ^ 2) 2 3 q11EdgeS002G028082P03LogH3 q11EdgeS002G028082P03LogH2 q11EdgeS002G028082P03LogH3_exact hBridge32
theorem q11EdgeS002G028082P03LogH1_exact : hsum (q11EdgeS002G028082P03LogY ^ 2) 1 5 = q11EdgeS002G028082P03LogH1 := by
  have hBridge1 : q11EdgeS002G028082P03LogY = N3.frac (-234540639651) (1964482615901) := rfl
  have hInt2 : (1964482615901 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1964482615901 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3859191948177235898041801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-234540639651 : Int) * (-234540639651 : Int) * (3859191948177235898041801 : Int) = (55009311647900233401801 : Int) * 1964482615901 * 1964482615901 := rfl
  have hBridge6 : (q11EdgeS002G028082P03LogY * q11EdgeS002G028082P03LogY) = N3.frac (55009311647900233401801) (3859191948177235898041801) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G028082P03LogY ^ 2) = (q11EdgeS002G028082P03LogY * q11EdgeS002G028082P03LogY) := pow_two q11EdgeS002G028082P03LogY
  have hBridge8 : (q11EdgeS002G028082P03LogY ^ 2) = N3.frac (55009311647900233401801) (3859191948177235898041801) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G028082P03LogH1 = N3.frac (86135595001460208191239853391927326567812946151700764574610486352695451429516289947081648175331330881) (256193144527557816004910286228522741807783353490305233443377149465507924971789319420888601989166317155) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G028082P03LogH2 = N3.frac (4471243969650738793436651977789316086738367892486024240743770492610288635232) (22128392676309897414159241280482021311500452598202144431048366142497620479385) := rfl
  have hInt19 : (3859191948177235898041801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (22128392676309897414159241280482021311500452598202144431048366142497620479385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (85397714842519272001636762076174247269261117830101744481125716488502641657263106473629533996388772385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (55009311647900233401801 : Int) * (4471243969650738793436651977789316086738367892486024240743770492610288635232 : Int) * (85397714842519272001636762076174247269261117830101744481125716488502641657263106473629533996388772385 : Int) = (245960052980312063201030438584359766183942773866340031161589954730936590751061157817371392980852832 : Int) * 3859191948177235898041801 * 22128392676309897414159241280482021311500452598202144431048366142497620479385 := rfl
  have hBridge23 : ((q11EdgeS002G028082P03LogY ^ 2) * q11EdgeS002G028082P03LogH2) = N3.frac (245960052980312063201030438584359766183942773866340031161589954730936590751061157817371392980852832) (85397714842519272001636762076174247269261117830101744481125716488502641657263106473629533996388772385) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (85397714842519272001636762076174247269261117830101744481125716488502641657263106473629533996388772385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (256193144527557816004910286228522741807783353490305233443377149465507924971789319420888601989166317155 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 85397714842519272001636762076174247269261117830101744481125716488502641657263106473629533996388772385 + (245960052980312063201030438584359766183942773866340031161589954730936590751061157817371392980852832 : Int) * 3) * (256193144527557816004910286228522741807783353490305233443377149465507924971789319420888601989166317155 : Int) = (86135595001460208191239853391927326567812946151700764574610486352695451429516289947081648175331330881 : Int) * 3 * 85397714842519272001636762076174247269261117830101744481125716488502641657263106473629533996388772385 := rfl
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS002G028082P03LogY ^ 2) * q11EdgeS002G028082P03LogH2)) = N3.frac (86135595001460208191239853391927326567812946151700764574610486352695451429516289947081648175331330881) (256193144527557816004910286228522741807783353490305233443377149465507924971789319420888601989166317155) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (256193144527557816004910286228522741807783353490305233443377149465507924971789319420888601989166317155 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (256193144527557816004910286228522741807783353490305233443377149465507924971789319420888601989166317155 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (86135595001460208191239853391927326567812946151700764574610486352695451429516289947081648175331330881 : Int) * 256193144527557816004910286228522741807783353490305233443377149465507924971789319420888601989166317155 = (86135595001460208191239853391927326567812946151700764574610486352695451429516289947081648175331330881 : Int) * 256193144527557816004910286228522741807783353490305233443377149465507924971789319420888601989166317155 := rfl
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS002G028082P03LogY ^ 2) * q11EdgeS002G028082P03LogH2)) = q11EdgeS002G028082P03LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G028082P03LogY ^ 2) 1 4 q11EdgeS002G028082P03LogH2 q11EdgeS002G028082P03LogH1 q11EdgeS002G028082P03LogH2_exact hBridge32
theorem q11EdgeS002G028082P03LogH0_exact : hsum (q11EdgeS002G028082P03LogY ^ 2) 0 6 = q11EdgeS002G028082P03LogH0 := by
  have hBridge1 : q11EdgeS002G028082P03LogY = N3.frac (-234540639651) (1964482615901) := rfl
  have hInt2 : (1964482615901 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1964482615901 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3859191948177235898041801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-234540639651 : Int) * (-234540639651 : Int) * (3859191948177235898041801 : Int) = (55009311647900233401801 : Int) * 1964482615901 * 1964482615901 := rfl
  have hBridge6 : (q11EdgeS002G028082P03LogY * q11EdgeS002G028082P03LogY) = N3.frac (55009311647900233401801) (3859191948177235898041801) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G028082P03LogY ^ 2) = (q11EdgeS002G028082P03LogY * q11EdgeS002G028082P03LogY) := pow_two q11EdgeS002G028082P03LogY
  have hBridge8 : (q11EdgeS002G028082P03LogY ^ 2) = N3.frac (55009311647900233401801) (3859191948177235898041801) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G028082P03LogH0 = N3.frac (331145593442790217275091887660593734084994100743451602844784654228556665585884340451427025869464482372780897107854890255237612) (329566173512986003224369976658811914791816999250195586047518081149055172694227864664930905755894410356672436961356123804465385) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G028082P03LogH1 = N3.frac (86135595001460208191239853391927326567812946151700764574610486352695451429516289947081648175331330881) (256193144527557816004910286228522741807783353490305233443377149465507924971789319420888601989166317155) := rfl
  have hInt19 : (3859191948177235898041801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (256193144527557816004910286228522741807783353490305233443377149465507924971789319420888601989166317155 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (329566173512986003224369976658811914791816999250195586047518081149055172694227864664930905755894410356672436961356123804465385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (55009311647900233401801 : Int) * (86135595001460208191239853391927326567812946151700764574610486352695451429516289947081648175331330881 : Int) * (329566173512986003224369976658811914791816999250195586047518081149055172694227864664930905755894410356672436961356123804465385 : Int) = (1579419929804214050721911001781819293177101493256016797266573079501492891656475786496120113570072016108460146498766450772227 : Int) * 3859191948177235898041801 * 256193144527557816004910286228522741807783353490305233443377149465507924971789319420888601989166317155 := rfl
  have hBridge23 : ((q11EdgeS002G028082P03LogY ^ 2) * q11EdgeS002G028082P03LogH1) = N3.frac (1579419929804214050721911001781819293177101493256016797266573079501492891656475786496120113570072016108460146498766450772227) (329566173512986003224369976658811914791816999250195586047518081149055172694227864664930905755894410356672436961356123804465385) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (329566173512986003224369976658811914791816999250195586047518081149055172694227864664930905755894410356672436961356123804465385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (329566173512986003224369976658811914791816999250195586047518081149055172694227864664930905755894410356672436961356123804465385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 329566173512986003224369976658811914791816999250195586047518081149055172694227864664930905755894410356672436961356123804465385 + (1579419929804214050721911001781819293177101493256016797266573079501492891656475786496120113570072016108460146498766450772227 : Int) * 1) * (329566173512986003224369976658811914791816999250195586047518081149055172694227864664930905755894410356672436961356123804465385 : Int) = (331145593442790217275091887660593734084994100743451602844784654228556665585884340451427025869464482372780897107854890255237612 : Int) * 1 * 329566173512986003224369976658811914791816999250195586047518081149055172694227864664930905755894410356672436961356123804465385 := rfl
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS002G028082P03LogY ^ 2) * q11EdgeS002G028082P03LogH1)) = N3.frac (331145593442790217275091887660593734084994100743451602844784654228556665585884340451427025869464482372780897107854890255237612) (329566173512986003224369976658811914791816999250195586047518081149055172694227864664930905755894410356672436961356123804465385) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (329566173512986003224369976658811914791816999250195586047518081149055172694227864664930905755894410356672436961356123804465385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (329566173512986003224369976658811914791816999250195586047518081149055172694227864664930905755894410356672436961356123804465385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (331145593442790217275091887660593734084994100743451602844784654228556665585884340451427025869464482372780897107854890255237612 : Int) * 329566173512986003224369976658811914791816999250195586047518081149055172694227864664930905755894410356672436961356123804465385 = (331145593442790217275091887660593734084994100743451602844784654228556665585884340451427025869464482372780897107854890255237612 : Int) * 329566173512986003224369976658811914791816999250195586047518081149055172694227864664930905755894410356672436961356123804465385 := rfl
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS002G028082P03LogY ^ 2) * q11EdgeS002G028082P03LogH1)) = q11EdgeS002G028082P03LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G028082P03LogY ^ 2) 0 5 q11EdgeS002G028082P03LogH1 q11EdgeS002G028082P03LogH0 q11EdgeS002G028082P03LogH1_exact hBridge32
theorem q11EdgeS002G028082P03LogP0_exact : (q11EdgeS002G028082P03LogY ^ 2) ^ (0 : Nat) = q11EdgeS002G028082P03LogP0 := by
  have hBridge1 : q11EdgeS002G028082P03LogP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS002G028082P03LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS002G028082P03LogP1_exact : (q11EdgeS002G028082P03LogY ^ 2) ^ (1 : Nat) = q11EdgeS002G028082P03LogP1 := by
  have hBridge1 : q11EdgeS002G028082P03LogP1 = N3.frac (55009311647900233401801) (3859191948177235898041801) := rfl
  have hBridge2 : q11EdgeS002G028082P03LogP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS002G028082P03LogY = N3.frac (-234540639651) (1964482615901) := rfl
  have hInt4 : (1964482615901 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1964482615901 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3859191948177235898041801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-234540639651 : Int) * (-234540639651 : Int) * (3859191948177235898041801 : Int) = (55009311647900233401801 : Int) * 1964482615901 * 1964482615901 := rfl
  have hBridge8 : (q11EdgeS002G028082P03LogY * q11EdgeS002G028082P03LogY) = N3.frac (55009311647900233401801) (3859191948177235898041801) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G028082P03LogY ^ 2) = (q11EdgeS002G028082P03LogY * q11EdgeS002G028082P03LogY) := pow_two q11EdgeS002G028082P03LogY
  have hBridge10 : (q11EdgeS002G028082P03LogY ^ 2) = N3.frac (55009311647900233401801) (3859191948177235898041801) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3859191948177235898041801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (3859191948177235898041801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) * (55009311647900233401801 : Int) * (3859191948177235898041801 : Int) = (55009311647900233401801 : Int) * 1 * 3859191948177235898041801 := rfl
  have hBridge15 : (q11EdgeS002G028082P03LogP0 * (q11EdgeS002G028082P03LogY ^ 2)) = N3.frac (55009311647900233401801) (3859191948177235898041801) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (3859191948177235898041801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (3859191948177235898041801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (55009311647900233401801 : Int) * 3859191948177235898041801 = (55009311647900233401801 : Int) * 3859191948177235898041801 := rfl
  have hBridge19 : (q11EdgeS002G028082P03LogP0 * (q11EdgeS002G028082P03LogY ^ 2)) = q11EdgeS002G028082P03LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G028082P03LogY ^ 2) 0 q11EdgeS002G028082P03LogP0 q11EdgeS002G028082P03LogP1 q11EdgeS002G028082P03LogP0_exact hBridge19
theorem q11EdgeS002G028082P03LogP2_exact : (q11EdgeS002G028082P03LogY ^ 2) ^ (2 : Nat) = q11EdgeS002G028082P03LogP2 := by
  have hBridge1 : q11EdgeS002G028082P03LogP2 = N3.frac (3026024367975812292119230780330212200710043601) (14893362492876009405270347336791379679546343323601) := rfl
  have hBridge2 : q11EdgeS002G028082P03LogP1 = N3.frac (55009311647900233401801) (3859191948177235898041801) := rfl
  have hBridge3 : q11EdgeS002G028082P03LogY = N3.frac (-234540639651) (1964482615901) := rfl
  have hInt4 : (1964482615901 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1964482615901 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3859191948177235898041801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-234540639651 : Int) * (-234540639651 : Int) * (3859191948177235898041801 : Int) = (55009311647900233401801 : Int) * 1964482615901 * 1964482615901 := rfl
  have hBridge8 : (q11EdgeS002G028082P03LogY * q11EdgeS002G028082P03LogY) = N3.frac (55009311647900233401801) (3859191948177235898041801) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G028082P03LogY ^ 2) = (q11EdgeS002G028082P03LogY * q11EdgeS002G028082P03LogY) := pow_two q11EdgeS002G028082P03LogY
  have hBridge10 : (q11EdgeS002G028082P03LogY ^ 2) = N3.frac (55009311647900233401801) (3859191948177235898041801) := hBridge9.trans hBridge8
  have hInt11 : (3859191948177235898041801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3859191948177235898041801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (14893362492876009405270347336791379679546343323601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (55009311647900233401801 : Int) * (55009311647900233401801 : Int) * (14893362492876009405270347336791379679546343323601 : Int) = (3026024367975812292119230780330212200710043601 : Int) * 3859191948177235898041801 * 3859191948177235898041801 := rfl
  have hBridge15 : (q11EdgeS002G028082P03LogP1 * (q11EdgeS002G028082P03LogY ^ 2)) = N3.frac (3026024367975812292119230780330212200710043601) (14893362492876009405270347336791379679546343323601) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (14893362492876009405270347336791379679546343323601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (14893362492876009405270347336791379679546343323601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (3026024367975812292119230780330212200710043601 : Int) * 14893362492876009405270347336791379679546343323601 = (3026024367975812292119230780330212200710043601 : Int) * 14893362492876009405270347336791379679546343323601 := rfl
  have hBridge19 : (q11EdgeS002G028082P03LogP1 * (q11EdgeS002G028082P03LogY ^ 2)) = q11EdgeS002G028082P03LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G028082P03LogY ^ 2) 1 q11EdgeS002G028082P03LogP1 q11EdgeS002G028082P03LogP2 q11EdgeS002G028082P03LogP1_exact hBridge19
theorem q11EdgeS002G028082P03LogP3_exact : (q11EdgeS002G028082P03LogY ^ 2) ^ (3 : Nat) = q11EdgeS002G028082P03LogP3 := by
  have hBridge1 : q11EdgeS002G028082P03LogP3 = N3.frac (166459517512121793145875754581320366787368557817908517985555261925401) (57476344613791941335478548780472782627273902852473102418307444525967845401) := rfl
  have hBridge2 : q11EdgeS002G028082P03LogP2 = N3.frac (3026024367975812292119230780330212200710043601) (14893362492876009405270347336791379679546343323601) := rfl
  have hBridge3 : q11EdgeS002G028082P03LogY = N3.frac (-234540639651) (1964482615901) := rfl
  have hInt4 : (1964482615901 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1964482615901 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3859191948177235898041801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-234540639651 : Int) * (-234540639651 : Int) * (3859191948177235898041801 : Int) = (55009311647900233401801 : Int) * 1964482615901 * 1964482615901 := rfl
  have hBridge8 : (q11EdgeS002G028082P03LogY * q11EdgeS002G028082P03LogY) = N3.frac (55009311647900233401801) (3859191948177235898041801) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G028082P03LogY ^ 2) = (q11EdgeS002G028082P03LogY * q11EdgeS002G028082P03LogY) := pow_two q11EdgeS002G028082P03LogY
  have hBridge10 : (q11EdgeS002G028082P03LogY ^ 2) = N3.frac (55009311647900233401801) (3859191948177235898041801) := hBridge9.trans hBridge8
  have hInt11 : (14893362492876009405270347336791379679546343323601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3859191948177235898041801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (57476344613791941335478548780472782627273902852473102418307444525967845401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3026024367975812292119230780330212200710043601 : Int) * (55009311647900233401801 : Int) * (57476344613791941335478548780472782627273902852473102418307444525967845401 : Int) = (166459517512121793145875754581320366787368557817908517985555261925401 : Int) * 14893362492876009405270347336791379679546343323601 * 3859191948177235898041801 := rfl
  have hBridge15 : (q11EdgeS002G028082P03LogP2 * (q11EdgeS002G028082P03LogY ^ 2)) = N3.frac (166459517512121793145875754581320366787368557817908517985555261925401) (57476344613791941335478548780472782627273902852473102418307444525967845401) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (57476344613791941335478548780472782627273902852473102418307444525967845401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (57476344613791941335478548780472782627273902852473102418307444525967845401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (166459517512121793145875754581320366787368557817908517985555261925401 : Int) * 57476344613791941335478548780472782627273902852473102418307444525967845401 = (166459517512121793145875754581320366787368557817908517985555261925401 : Int) * 57476344613791941335478548780472782627273902852473102418307444525967845401 := rfl
  have hBridge19 : (q11EdgeS002G028082P03LogP2 * (q11EdgeS002G028082P03LogY ^ 2)) = q11EdgeS002G028082P03LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G028082P03LogY ^ 2) 2 q11EdgeS002G028082P03LogP2 q11EdgeS002G028082P03LogP3 q11EdgeS002G028082P03LogP2_exact hBridge19
theorem q11EdgeS002G028082P03LogP4_exact : (q11EdgeS002G028082P03LogY ^ 2) ^ (4 : Nat) = q11EdgeS002G028082P03LogP4 := by
  have hBridge1 : q11EdgeS002G028082P03LogP4 = N3.frac (9156823475583414237094038450602279837334735024337465798044877186260247679668426315321047201) (221812246344205901302952628769283759140937968389874660989936925944162705603280796035401387003607201) := rfl
  have hBridge2 : q11EdgeS002G028082P03LogP3 = N3.frac (166459517512121793145875754581320366787368557817908517985555261925401) (57476344613791941335478548780472782627273902852473102418307444525967845401) := rfl
  have hBridge3 : q11EdgeS002G028082P03LogY = N3.frac (-234540639651) (1964482615901) := rfl
  have hInt4 : (1964482615901 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1964482615901 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3859191948177235898041801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-234540639651 : Int) * (-234540639651 : Int) * (3859191948177235898041801 : Int) = (55009311647900233401801 : Int) * 1964482615901 * 1964482615901 := rfl
  have hBridge8 : (q11EdgeS002G028082P03LogY * q11EdgeS002G028082P03LogY) = N3.frac (55009311647900233401801) (3859191948177235898041801) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G028082P03LogY ^ 2) = (q11EdgeS002G028082P03LogY * q11EdgeS002G028082P03LogY) := pow_two q11EdgeS002G028082P03LogY
  have hBridge10 : (q11EdgeS002G028082P03LogY ^ 2) = N3.frac (55009311647900233401801) (3859191948177235898041801) := hBridge9.trans hBridge8
  have hInt11 : (57476344613791941335478548780472782627273902852473102418307444525967845401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3859191948177235898041801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (221812246344205901302952628769283759140937968389874660989936925944162705603280796035401387003607201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (166459517512121793145875754581320366787368557817908517985555261925401 : Int) * (55009311647900233401801 : Int) * (221812246344205901302952628769283759140937968389874660989936925944162705603280796035401387003607201 : Int) = (9156823475583414237094038450602279837334735024337465798044877186260247679668426315321047201 : Int) * 57476344613791941335478548780472782627273902852473102418307444525967845401 * 3859191948177235898041801 := rfl
  have hBridge15 : (q11EdgeS002G028082P03LogP3 * (q11EdgeS002G028082P03LogY ^ 2)) = N3.frac (9156823475583414237094038450602279837334735024337465798044877186260247679668426315321047201) (221812246344205901302952628769283759140937968389874660989936925944162705603280796035401387003607201) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (221812246344205901302952628769283759140937968389874660989936925944162705603280796035401387003607201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (221812246344205901302952628769283759140937968389874660989936925944162705603280796035401387003607201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (9156823475583414237094038450602279837334735024337465798044877186260247679668426315321047201 : Int) * 221812246344205901302952628769283759140937968389874660989936925944162705603280796035401387003607201 = (9156823475583414237094038450602279837334735024337465798044877186260247679668426315321047201 : Int) * 221812246344205901302952628769283759140937968389874660989936925944162705603280796035401387003607201 := rfl
  have hBridge19 : (q11EdgeS002G028082P03LogP3 * (q11EdgeS002G028082P03LogY ^ 2)) = q11EdgeS002G028082P03LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G028082P03LogY ^ 2) 3 q11EdgeS002G028082P03LogP3 q11EdgeS002G028082P03LogP4 q11EdgeS002G028082P03LogP3_exact hBridge19
theorem q11EdgeS002G028082P03LogP5_exact : (q11EdgeS002G028082P03LogY ^ 2) ^ (5 : Nat) = q11EdgeS002G028082P03LogP5 := by
  have hBridge1 : q11EdgeS002G028082P03LogP5 = N3.frac (503710556273177007259718421836775127815773690487195787218952469792419860102537408671516100703779824254209919409001) (856016035098664943439922017295615363095628569481027496227319691296247201803189258869950404560764702225123212886639282609001) := rfl
  have hBridge2 : q11EdgeS002G028082P03LogP4 = N3.frac (9156823475583414237094038450602279837334735024337465798044877186260247679668426315321047201) (221812246344205901302952628769283759140937968389874660989936925944162705603280796035401387003607201) := rfl
  have hBridge3 : q11EdgeS002G028082P03LogY = N3.frac (-234540639651) (1964482615901) := rfl
  have hInt4 : (1964482615901 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1964482615901 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3859191948177235898041801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-234540639651 : Int) * (-234540639651 : Int) * (3859191948177235898041801 : Int) = (55009311647900233401801 : Int) * 1964482615901 * 1964482615901 := rfl
  have hBridge8 : (q11EdgeS002G028082P03LogY * q11EdgeS002G028082P03LogY) = N3.frac (55009311647900233401801) (3859191948177235898041801) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G028082P03LogY ^ 2) = (q11EdgeS002G028082P03LogY * q11EdgeS002G028082P03LogY) := pow_two q11EdgeS002G028082P03LogY
  have hBridge10 : (q11EdgeS002G028082P03LogY ^ 2) = N3.frac (55009311647900233401801) (3859191948177235898041801) := hBridge9.trans hBridge8
  have hInt11 : (221812246344205901302952628769283759140937968389874660989936925944162705603280796035401387003607201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3859191948177235898041801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (856016035098664943439922017295615363095628569481027496227319691296247201803189258869950404560764702225123212886639282609001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9156823475583414237094038450602279837334735024337465798044877186260247679668426315321047201 : Int) * (55009311647900233401801 : Int) * (856016035098664943439922017295615363095628569481027496227319691296247201803189258869950404560764702225123212886639282609001 : Int) = (503710556273177007259718421836775127815773690487195787218952469792419860102537408671516100703779824254209919409001 : Int) * 221812246344205901302952628769283759140937968389874660989936925944162705603280796035401387003607201 * 3859191948177235898041801 := rfl
  have hBridge15 : (q11EdgeS002G028082P03LogP4 * (q11EdgeS002G028082P03LogY ^ 2)) = N3.frac (503710556273177007259718421836775127815773690487195787218952469792419860102537408671516100703779824254209919409001) (856016035098664943439922017295615363095628569481027496227319691296247201803189258869950404560764702225123212886639282609001) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (856016035098664943439922017295615363095628569481027496227319691296247201803189258869950404560764702225123212886639282609001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (856016035098664943439922017295615363095628569481027496227319691296247201803189258869950404560764702225123212886639282609001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (503710556273177007259718421836775127815773690487195787218952469792419860102537408671516100703779824254209919409001 : Int) * 856016035098664943439922017295615363095628569481027496227319691296247201803189258869950404560764702225123212886639282609001 = (503710556273177007259718421836775127815773690487195787218952469792419860102537408671516100703779824254209919409001 : Int) * 856016035098664943439922017295615363095628569481027496227319691296247201803189258869950404560764702225123212886639282609001 := rfl
  have hBridge19 : (q11EdgeS002G028082P03LogP4 * (q11EdgeS002G028082P03LogY ^ 2)) = q11EdgeS002G028082P03LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G028082P03LogY ^ 2) 4 q11EdgeS002G028082P03LogP4 q11EdgeS002G028082P03LogP5 q11EdgeS002G028082P03LogP4_exact hBridge19
theorem q11EdgeS002G028082P03LogP6_exact : (q11EdgeS002G028082P03LogY ^ 2) ^ (6 : Nat) = q11EdgeS002G028082P03LogP6 := by
  have hBridge1 : q11EdgeS002G028082P03LogP6 = N3.frac (27708770970368381926741508314181405959483660538510532850446900172252811221753582512071009203672678678779429409935767389479770025689010801) (3303530190163369905992116197030008626049838229925763659386258202361739931806170415808450077282590854927626410906624992339474152401104483770236850801) := rfl
  have hBridge2 : q11EdgeS002G028082P03LogP5 = N3.frac (503710556273177007259718421836775127815773690487195787218952469792419860102537408671516100703779824254209919409001) (856016035098664943439922017295615363095628569481027496227319691296247201803189258869950404560764702225123212886639282609001) := rfl
  have hBridge3 : q11EdgeS002G028082P03LogY = N3.frac (-234540639651) (1964482615901) := rfl
  have hInt4 : (1964482615901 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1964482615901 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3859191948177235898041801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-234540639651 : Int) * (-234540639651 : Int) * (3859191948177235898041801 : Int) = (55009311647900233401801 : Int) * 1964482615901 * 1964482615901 := rfl
  have hBridge8 : (q11EdgeS002G028082P03LogY * q11EdgeS002G028082P03LogY) = N3.frac (55009311647900233401801) (3859191948177235898041801) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G028082P03LogY ^ 2) = (q11EdgeS002G028082P03LogY * q11EdgeS002G028082P03LogY) := pow_two q11EdgeS002G028082P03LogY
  have hBridge10 : (q11EdgeS002G028082P03LogY ^ 2) = N3.frac (55009311647900233401801) (3859191948177235898041801) := hBridge9.trans hBridge8
  have hInt11 : (856016035098664943439922017295615363095628569481027496227319691296247201803189258869950404560764702225123212886639282609001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3859191948177235898041801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (3303530190163369905992116197030008626049838229925763659386258202361739931806170415808450077282590854927626410906624992339474152401104483770236850801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (503710556273177007259718421836775127815773690487195787218952469792419860102537408671516100703779824254209919409001 : Int) * (55009311647900233401801 : Int) * (3303530190163369905992116197030008626049838229925763659386258202361739931806170415808450077282590854927626410906624992339474152401104483770236850801 : Int) = (27708770970368381926741508314181405959483660538510532850446900172252811221753582512071009203672678678779429409935767389479770025689010801 : Int) * 856016035098664943439922017295615363095628569481027496227319691296247201803189258869950404560764702225123212886639282609001 * 3859191948177235898041801 := rfl
  have hBridge15 : (q11EdgeS002G028082P03LogP5 * (q11EdgeS002G028082P03LogY ^ 2)) = N3.frac (27708770970368381926741508314181405959483660538510532850446900172252811221753582512071009203672678678779429409935767389479770025689010801) (3303530190163369905992116197030008626049838229925763659386258202361739931806170415808450077282590854927626410906624992339474152401104483770236850801) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (3303530190163369905992116197030008626049838229925763659386258202361739931806170415808450077282590854927626410906624992339474152401104483770236850801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (3303530190163369905992116197030008626049838229925763659386258202361739931806170415808450077282590854927626410906624992339474152401104483770236850801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (27708770970368381926741508314181405959483660538510532850446900172252811221753582512071009203672678678779429409935767389479770025689010801 : Int) * 3303530190163369905992116197030008626049838229925763659386258202361739931806170415808450077282590854927626410906624992339474152401104483770236850801 = (27708770970368381926741508314181405959483660538510532850446900172252811221753582512071009203672678678779429409935767389479770025689010801 : Int) * 3303530190163369905992116197030008626049838229925763659386258202361739931806170415808450077282590854927626410906624992339474152401104483770236850801 := rfl
  have hBridge19 : (q11EdgeS002G028082P03LogP5 * (q11EdgeS002G028082P03LogY ^ 2)) = q11EdgeS002G028082P03LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G028082P03LogY ^ 2) 5 q11EdgeS002G028082P03LogP5 q11EdgeS002G028082P03LogP6 q11EdgeS002G028082P03LogP5_exact hBridge19
def q11EdgeS002G028082P03LogPositive : QI := ⟨((1260445981775 : Rat) / 1099511627776), ((630222990891 : Rat) / 549755813888)⟩
theorem q11EdgeS002G028082P03LogPositive_exact : logPos q11EdgeS002G028082P03LogArgument q11EdgeS002G028082P03LogK = q11EdgeS002G028082P03LogPositive := by
  refine q11LogPos082_exact q11EdgeS002G028082P03LogArgument q11EdgeS002G028082P03LogK q11EdgeS002G028082P03LogDown q11EdgeS002G028082P03LogUp q11EdgeS002G028082P03LogY q11EdgeS002G028082P03LogH0 q11EdgeS002G028082P03LogP6 q11EdgeS002G028082P03LogPositive
    q11EdgeS002G028082P03LogDown_exact q11EdgeS002G028082P03LogUp_exact q11EdgeS002G028082P03LogY_exact q11EdgeS002G028082P03LogH0_exact q11EdgeS002G028082P03LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G028082P03LogDown = N3.frac (864970988125) (1099511627776) := rfl
  have hBridge5 : q11EdgeS002G028082P03LogUp = N3.frac (432485494063) (549755813888) := rfl
  have hBridge6 : q11EdgeS002G028082P03LogY = N3.frac (-234540639651) (1964482615901) := rfl
  have hBridge7 : q11EdgeS002G028082P03LogH0 = N3.frac (331145593442790217275091887660593734084994100743451602844784654228556665585884340451427025869464482372780897107854890255237612) (329566173512986003224369976658811914791816999250195586047518081149055172694227864664930905755894410356672436961356123804465385) := rfl
  have hBridge8 : q11EdgeS002G028082P03LogP6 = N3.frac (27708770970368381926741508314181405959483660538510532850446900172252811221753582512071009203672678678779429409935767389479770025689010801) (3303530190163369905992116197030008626049838229925763659386258202361739931806170415808450077282590854927626410906624992339474152401104483770236850801) := rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt11 : (0 : Int) * 1099511627776 < (864970988125 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 864970988124 rfl
  have hBridge12 : (0 : Rat) < q11EdgeS002G028082P03LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (1964482615901 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1964482615900 rfl
  have hInt14 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt15 : (-234540639651 : Int) * 1 < (0 : Int) * 1964482615901 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 234540639650 rfl
  have hBridge16 : q11EdgeS002G028082P03LogY < (0 : Rat) := by simpa only [hBridge6, hBridge1] using N3.lt hInt13 hInt14 hInt15
  have hBridge17 : (-q11EdgeS002G028082P03LogY) = N3.frac (234540639651) (1964482615901) := (congrArg (fun a : Rat => -a) hBridge6).trans (N3.neg (-234540639651) (1964482615901))
  have hInt18 : (1964482615901 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (329566173512986003224369976658811914791816999250195586047518081149055172694227864664930905755894410356672436961356123804465385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (647427018655273602407809152379349142132975374515904380464512057344291901548932061580328870596760749007419815391629397739841775749605086885 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (-234540639651 : Int) * (331145593442790217275091887660593734084994100743451602844784654228556665585884340451427025869464482372780897107854890255237612 : Int) * (647427018655273602407809152379349142132975374515904380464512057344291901548932061580328870596760749007419815391629397739841775749605086885 : Int) = (-77667099303682008833905321561716688378737117588930673580777004072114542297013011885981948743172724124537645839349901896951836171473753412 : Int) * 1964482615901 * 329566173512986003224369976658811914791816999250195586047518081149055172694227864664930905755894410356672436961356123804465385 := rfl
  have hBridge22 : (q11EdgeS002G028082P03LogY * q11EdgeS002G028082P03LogH0) = N3.frac (-77667099303682008833905321561716688378737117588930673580777004072114542297013011885981948743172724124537645839349901896951836171473753412) (647427018655273602407809152379349142132975374515904380464512057344291901548932061580328870596760749007419815391629397739841775749605086885) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (647427018655273602407809152379349142132975374515904380464512057344291901548932061580328870596760749007419815391629397739841775749605086885 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (647427018655273602407809152379349142132975374515904380464512057344291901548932061580328870596760749007419815391629397739841775749605086885 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (2 : Int) * (-77667099303682008833905321561716688378737117588930673580777004072114542297013011885981948743172724124537645839349901896951836171473753412 : Int) * (647427018655273602407809152379349142132975374515904380464512057344291901548932061580328870596760749007419815391629397739841775749605086885 : Int) = (-155334198607364017667810643123433376757474235177861347161554008144229084594026023771963897486345448249075291678699803793903672342947506824 : Int) * 1 * 647427018655273602407809152379349142132975374515904380464512057344291901548932061580328870596760749007419815391629397739841775749605086885 := rfl
  have hBridge27 : ((2 : Rat) * (q11EdgeS002G028082P03LogY * q11EdgeS002G028082P03LogH0)) = N3.frac (-155334198607364017667810643123433376757474235177861347161554008144229084594026023771963897486345448249075291678699803793903672342947506824) (647427018655273602407809152379349142132975374515904380464512057344291901548932061580328870596760749007419815391629397739841775749605086885) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge22).trans (N3.mul hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (1964482615901 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (3303530190163369905992116197030008626049838229925763659386258202361739931806170415808450077282590854927626410906624992339474152401104483770236850801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (6489727629680064891472892881424263272698981098322439694626198865547808677512435010140380891560469696294923527730702582002274268731696476478575087707896727186701 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (234540639651 : Int) * (27708770970368381926741508314181405959483660538510532850446900172252811221753582512071009203672678678779429409935767389479770025689010801 : Int) * (6489727629680064891472892881424263272698981098322439694626198865547808677512435010140380891560469696294923527730702582002274268731696476478575087707896727186701 : Int) = (6498832867333260264203821182140641628187801132385207493544664287610316425633036048281941927362498195753516933747136378352131709949477295267987870451 : Int) * 1964482615901 * 3303530190163369905992116197030008626049838229925763659386258202361739931806170415808450077282590854927626410906624992339474152401104483770236850801 := rfl
  have hBridge32 : ((-q11EdgeS002G028082P03LogY) * q11EdgeS002G028082P03LogP6) = N3.frac (6498832867333260264203821182140641628187801132385207493544664287610316425633036048281941927362498195753516933747136378352131709949477295267987870451) (6489727629680064891472892881424263272698981098322439694626198865547808677512435010140380891560469696294923527730702582002274268731696476478575087707896727186701) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge8).trans (N3.mul hInt28 hInt29 hInt30 hInt31)
  have hInt33 : (1964482615901 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1964482615901 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (3859191948177235898041801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (-234540639651 : Int) * (-234540639651 : Int) * (3859191948177235898041801 : Int) = (55009311647900233401801 : Int) * 1964482615901 * 1964482615901 := rfl
  have hBridge37 : (q11EdgeS002G028082P03LogY * q11EdgeS002G028082P03LogY) = N3.frac (55009311647900233401801) (3859191948177235898041801) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt33 hInt34 hInt35 hInt36)
  have hBridge38 : (q11EdgeS002G028082P03LogY ^ 2) = (q11EdgeS002G028082P03LogY * q11EdgeS002G028082P03LogY) := pow_two q11EdgeS002G028082P03LogY
  have hBridge39 : (q11EdgeS002G028082P03LogY ^ 2) = N3.frac (55009311647900233401801) (3859191948177235898041801) := hBridge38.trans hBridge37
  have hInt40 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (3859191948177235898041801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : (3859191948177235898041801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt43 : ((1 : Int) * 3859191948177235898041801 - (55009311647900233401801 : Int) * 1) * (3859191948177235898041801 : Int) = (3804182636529335664640000 : Int) * 1 * 3859191948177235898041801 := rfl
  have hBridge44 : ((1 : Rat) - (q11EdgeS002G028082P03LogY ^ 2)) = N3.frac (3804182636529335664640000) (3859191948177235898041801) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge39).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (6489727629680064891472892881424263272698981098322439694626198865547808677512435010140380891560469696294923527730702582002274268731696476478575087707896727186701 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (3859191948177235898041801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (6397222396852847063207112466636319099960412307300188823713152068170549214014294545517255083097446729058435328265113981560722020361650949506606160373497200640000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt48 : (3804182636529335664640000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (6498832867333260264203821182140641628187801132385207493544664287610316425633036048281941927362498195753516933747136378352131709949477295267987870451 : Int) * 3859191948177235898041801 * (6397222396852847063207112466636319099960412307300188823713152068170549214014294545517255083097446729058435328265113981560722020361650949506606160373497200640000 : Int) = (6498832867333260264203821182140641628187801132385207493544664287610316425633036048281941927362498195753516933747136378352131709949477295267987870451 : Int) * 6489727629680064891472892881424263272698981098322439694626198865547808677512435010140380891560469696294923527730702582002274268731696476478575087707896727186701 * (3804182636529335664640000 : Int) := rfl
  have hBridge50 : (((-q11EdgeS002G028082P03LogY) * q11EdgeS002G028082P03LogP6) / ((1 : Rat) - (q11EdgeS002G028082P03LogY ^ 2))) = N3.frac (6498832867333260264203821182140641628187801132385207493544664287610316425633036048281941927362498195753516933747136378352131709949477295267987870451) (6397222396852847063207112466636319099960412307300188823713152068170549214014294545517255083097446729058435328265113981560722020361650949506606160373497200640000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge32 hBridge44).trans (N3.div hInt45 hInt48 hInt46 hInt47 hInt49)
  have hInt51 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt52 : (6397222396852847063207112466636319099960412307300188823713152068170549214014294545517255083097446729058435328265113981560722020361650949506606160373497200640000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt53 : (3198611198426423531603556233318159549980206153650094411856576034085274607007147272758627541548723364529217664132556990780361010180825474753303080186748600320000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (2 : Int) * (6498832867333260264203821182140641628187801132385207493544664287610316425633036048281941927362498195753516933747136378352131709949477295267987870451 : Int) * (3198611198426423531603556233318159549980206153650094411856576034085274607007147272758627541548723364529217664132556990780361010180825474753303080186748600320000 : Int) = (6498832867333260264203821182140641628187801132385207493544664287610316425633036048281941927362498195753516933747136378352131709949477295267987870451 : Int) * 1 * 6397222396852847063207112466636319099960412307300188823713152068170549214014294545517255083097446729058435328265113981560722020361650949506606160373497200640000 := rfl
  have hBridge55 : ((2 : Rat) * (((-q11EdgeS002G028082P03LogY) * q11EdgeS002G028082P03LogP6) / ((1 : Rat) - (q11EdgeS002G028082P03LogY ^ 2)))) = N3.frac (6498832867333260264203821182140641628187801132385207493544664287610316425633036048281941927362498195753516933747136378352131709949477295267987870451) (3198611198426423531603556233318159549980206153650094411856576034085274607007147272758627541548723364529217664132556990780361010180825474753303080186748600320000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge50).trans (N3.mul hInt51 hInt52 hInt53 hInt54)
  have hInt56 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge57 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt56
  have hBridge58 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge60 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge61 : (q11EdgeS002G028082P03LogK : Rat) = (2 : Rat) := by simp only [q11EdgeS002G028082P03LogK, Int.cast_ofNat]
  have hBridge62 : (q11EdgeS002G028082P03LogK : Rat) = N3.frac (2) (1) := hBridge61.trans hBridge60
  have hInt63 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt64 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt65 : (0 : Int) * 1 ≤ (2 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hBridge66 : (0 : Rat) ≤ (q11EdgeS002G028082P03LogK : Rat) := by simpa only [hBridge1, hBridge62] using N3.le hInt63 hInt64 hInt65
  have hInt67 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt68 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : ((432485494063 : Int) * 1099511627776 - (864970988125 : Int) * 549755813888) * (1099511627776 : Int) = (1 : Int) * 549755813888 * 1099511627776 := rfl
  have hBridge71 : (q11EdgeS002G028082P03LogUp - q11EdgeS002G028082P03LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt67 hInt68 hInt69 hInt70)
  have hInt72 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt73 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (864970988125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (864970988125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : (1 : Int) * 1099511627776 * (864970988125 : Int) = (1 : Int) * 1099511627776 * (864970988125 : Int) := rfl
  have hBridge77 : ((q11EdgeS002G028082P03LogUp - q11EdgeS002G028082P03LogDown) / q11EdgeS002G028082P03LogDown) = N3.frac (1) (864970988125) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge71 hBridge4).trans (N3.div hInt72 hInt75 hInt73 hInt74 hInt76)
  have hInt78 : (647427018655273602407809152379349142132975374515904380464512057344291901548932061580328870596760749007419815391629397739841775749605086885 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt79 : (3198611198426423531603556233318159549980206153650094411856576034085274607007147272758627541548723364529217664132556990780361010180825474753303080186748600320000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt80 : (246293062278834611933473829965498285348475873831057269712956354624566144739550340002414320699251699068749760138206888290087797783923561556004337174379642224640000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt81 : ((-155334198607364017667810643123433376757474235177861347161554008144229084594026023771963897486345448249075291678699803793903672342947506824 : Int) * 3198611198426423531603556233318159549980206153650094411856576034085274607007147272758627541548723364529217664132556990780361010180825474753303080186748600320000 - (6498832867333260264203821182140641628187801132385207493544664287610316425633036048281941927362498195753516933747136378352131709949477295267987870451 : Int) * 647427018655273602407809152379349142132975374515904380464512057344291901548932061580328870596760749007419815391629397739841775749605086885) * (246293062278834611933473829965498285348475873831057269712956354624566144739550340002414320699251699068749760138206888290087797783923561556004337174379642224640000 : Int) = (-59091966120633761031207986980020624838528621477938226772503715914203522707651032808716327006040544608485744444503828647450698996728907791580431012266932616360727 : Int) * 647427018655273602407809152379349142132975374515904380464512057344291901548932061580328870596760749007419815391629397739841775749605086885 * 3198611198426423531603556233318159549980206153650094411856576034085274607007147272758627541548723364529217664132556990780361010180825474753303080186748600320000 := rfl
  have hBridge82 : (((2 : Rat) * (q11EdgeS002G028082P03LogY * q11EdgeS002G028082P03LogH0)) - ((2 : Rat) * (((-q11EdgeS002G028082P03LogY) * q11EdgeS002G028082P03LogP6) / ((1 : Rat) - (q11EdgeS002G028082P03LogY ^ 2))))) = N3.frac (-59091966120633761031207986980020624838528621477938226772503715914203522707651032808716327006040544608485744444503828647450698996728907791580431012266932616360727) (246293062278834611933473829965498285348475873831057269712956354624566144739550340002414320699251699068749760138206888290087797783923561556004337174379642224640000) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge27 hBridge55).trans (N3.sub hInt78 hInt79 hInt80 hInt81)
  have hInt83 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt84 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt85 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt86 : (2 : Int) * (693147180559945309417 : Int) * (500000000000000000000 : Int) = (693147180559945309417 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge87 : ((q11EdgeS002G028082P03LogK : Rat) * L2.lo) = N3.frac (693147180559945309417) (500000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge58).trans (N3.mul hInt83 hInt84 hInt85 hInt86)
  have hInt88 : (246293062278834611933473829965498285348475873831057269712956354624566144739550340002414320699251699068749760138206888290087797783923561556004337174379642224640000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt90 : (187906694243495645090846122715376499441891383232923331995358546924260059157982131959849793013955458884239013777318487770147550799502228970340223063949312000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt91 : ((-59091966120633761031207986980020624838528621477938226772503715914203522707651032808716327006040544608485744444503828647450698996728907791580431012266932616360727 : Int) * 500000000000000000000 + (693147180559945309417 : Int) * 246293062278834611933473829965498285348475873831057269712956354624566144739550340002414320699251699068749760138206888290087797783923561556004337174379642224640000) * (187906694243495645090846122715376499441891383232923331995358546924260059157982131959849793013955458884239013777318487770147550799502228970340223063949312000000000000000000000 : Int) = (215410398330280074153839473363696969153701846815642258263357642803443587280173805270274105974397446207342545438593529887476834465219693170968335659500801853240636086581120333 : Int) * 246293062278834611933473829965498285348475873831057269712956354624566144739550340002414320699251699068749760138206888290087797783923561556004337174379642224640000 * 500000000000000000000 := rfl
  have hBridge92 : ((((2 : Rat) * (q11EdgeS002G028082P03LogY * q11EdgeS002G028082P03LogH0)) - ((2 : Rat) * (((-q11EdgeS002G028082P03LogY) * q11EdgeS002G028082P03LogP6) / ((1 : Rat) - (q11EdgeS002G028082P03LogY ^ 2))))) + ((q11EdgeS002G028082P03LogK : Rat) * L2.lo)) = N3.frac (215410398330280074153839473363696969153701846815642258263357642803443587280173805270274105974397446207342545438593529887476834465219693170968335659500801853240636086581120333) (187906694243495645090846122715376499441891383232923331995358546924260059157982131959849793013955458884239013777318487770147550799502228970340223063949312000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge82 hBridge87).trans (N3.add hInt88 hInt89 hInt90 hInt91)
  have hInt93 : (647427018655273602407809152379349142132975374515904380464512057344291901548932061580328870596760749007419815391629397739841775749605086885 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (3198611198426423531603556233318159549980206153650094411856576034085274607007147272758627541548723364529217664132556990780361010180825474753303080186748600320000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt95 : (246293062278834611933473829965498285348475873831057269712956354624566144739550340002414320699251699068749760138206888290087797783923561556004337174379642224640000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt96 : ((-155334198607364017667810643123433376757474235177861347161554008144229084594026023771963897486345448249075291678699803793903672342947506824 : Int) * 3198611198426423531603556233318159549980206153650094411856576034085274607007147272758627541548723364529217664132556990780361010180825474753303080186748600320000 + (6498832867333260264203821182140641628187801132385207493544664287610316425633036048281941927362498195753516933747136378352131709949477295267987870451 : Int) * 647427018655273602407809152379349142132975374515904380464512057344291901548932061580328870596760749007419815391629397739841775749605086885) * (246293062278834611933473829965498285348475873831057269712956354624566144739550340002414320699251699068749760138206888290087797783923561556004337174379642224640000 : Int) = (-59091966119632940769638664899333236376478962667197305398116393960197644407359044079168839454605125551671919722357787039653639994462679508248211508795662484311273 : Int) * 647427018655273602407809152379349142132975374515904380464512057344291901548932061580328870596760749007419815391629397739841775749605086885 * 3198611198426423531603556233318159549980206153650094411856576034085274607007147272758627541548723364529217664132556990780361010180825474753303080186748600320000 := rfl
  have hBridge97 : (((2 : Rat) * (q11EdgeS002G028082P03LogY * q11EdgeS002G028082P03LogH0)) + ((2 : Rat) * (((-q11EdgeS002G028082P03LogY) * q11EdgeS002G028082P03LogP6) / ((1 : Rat) - (q11EdgeS002G028082P03LogY ^ 2))))) = N3.frac (-59091966119632940769638664899333236376478962667197305398116393960197644407359044079168839454605125551671919722357787039653639994462679508248211508795662484311273) (246293062278834611933473829965498285348475873831057269712956354624566144739550340002414320699251699068749760138206888290087797783923561556004337174379642224640000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge27 hBridge55).trans (N3.add hInt93 hInt94 hInt95 hInt96)
  have hInt98 : (246293062278834611933473829965498285348475873831057269712956354624566144739550340002414320699251699068749760138206888290087797783923561556004337174379642224640000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (864970988125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt100 : (246293062278834611933473829965498285348475873831057269712956354624566144739550340002414320699251699068749760138206888290087797783923561556004337174379642224640000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt101 : ((-59091966119632940769638664899333236376478962667197305398116393960197644407359044079168839454605125551671919722357787039653639994462679508248211508795662484311273 : Int) * 864970988125 + (1 : Int) * 246293062278834611933473829965498285348475873831057269712956354624566144739550340002414320699251699068749760138206888290087797783923561556004337174379642224640000) * (246293062278834611933473829965498285348475873831057269712956354624566144739550340002414320699251699068749760138206888290087797783923561556004337174379642224640000 : Int) = (-59091966119348199355579535860457214906836335067711682622644351858851522620490163661435175203908076404675418892096197784644420851249132321758957648127623980584169 : Int) * 246293062278834611933473829965498285348475873831057269712956354624566144739550340002414320699251699068749760138206888290087797783923561556004337174379642224640000 * 864970988125 := rfl
  have hBridge102 : ((((2 : Rat) * (q11EdgeS002G028082P03LogY * q11EdgeS002G028082P03LogH0)) + ((2 : Rat) * (((-q11EdgeS002G028082P03LogY) * q11EdgeS002G028082P03LogP6) / ((1 : Rat) - (q11EdgeS002G028082P03LogY ^ 2))))) + ((q11EdgeS002G028082P03LogUp - q11EdgeS002G028082P03LogDown) / q11EdgeS002G028082P03LogDown)) = N3.frac (-59091966119348199355579535860457214906836335067711682622644351858851522620490163661435175203908076404675418892096197784644420851249132321758957648127623980584169) (246293062278834611933473829965498285348475873831057269712956354624566144739550340002414320699251699068749760138206888290087797783923561556004337174379642224640000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge97 hBridge77).trans (N3.add hInt98 hInt99 hInt100 hInt101)
  have hInt103 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt105 : (250000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt106 : (2 : Int) * (693147180559945309418 : Int) * (250000000000000000000 : Int) = (346573590279972654709 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge107 : ((q11EdgeS002G028082P03LogK : Rat) * L2.hi) = N3.frac (346573590279972654709) (250000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge59).trans (N3.mul hInt103 hInt104 hInt105 hInt106)
  have hInt108 : (246293062278834611933473829965498285348475873831057269712956354624566144739550340002414320699251699068749760138206888290087797783923561556004337174379642224640000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (250000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt110 : (187906694243495645090846122715376499441891383232923331995358546924260059157982131959849793013955458884239013777318487770147550799502228970340223063949312000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt111 : ((-59091966119348199355579535860457214906836335067711682622644351858851522620490163661435175203908076404675418892096197784644420851249132321758957648127623980584169 : Int) * 250000000000000000000 + (346573590279972654709 : Int) * 246293062278834611933473829965498285348475873831057269712956354624566144739550340002414320699251699068749760138206888290087797783923561556004337174379642224640000) * (187906694243495645090846122715376499441891383232923331995358546924260059157982131959849793013955458884239013777318487770147550799502228970340223063949312000000000000000000000 : Int) = (215410398331260879875977715890034462405929045660672120263293796827959971120037988205248993129252463971483745842803532222791606243903309234202015590918004428076273502923862707 : Int) * 246293062278834611933473829965498285348475873831057269712956354624566144739550340002414320699251699068749760138206888290087797783923561556004337174379642224640000 * 250000000000000000000 := rfl
  have hBridge112 : (((((2 : Rat) * (q11EdgeS002G028082P03LogY * q11EdgeS002G028082P03LogH0)) + ((2 : Rat) * (((-q11EdgeS002G028082P03LogY) * q11EdgeS002G028082P03LogP6) / ((1 : Rat) - (q11EdgeS002G028082P03LogY ^ 2))))) + ((q11EdgeS002G028082P03LogUp - q11EdgeS002G028082P03LogDown) / q11EdgeS002G028082P03LogDown)) + ((q11EdgeS002G028082P03LogK : Rat) * L2.hi)) = N3.frac (215410398331260879875977715890034462405929045660672120263293796827959971120037988205248993129252463971483745842803532222791606243903309234202015590918004428076273502923862707) (187906694243495645090846122715376499441891383232923331995358546924260059157982131959849793013955458884239013777318487770147550799502228970340223063949312000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge102 hBridge107).trans (N3.add hInt108 hInt109 hInt110 hInt111)
  have hInt113 : 0 < (187906694243495645090846122715376499441891383232923331995358546924260059157982131959849793013955458884239013777318487770147550799502228970340223063949312000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt114 : (1260445981775 : Int) * 187906694243495645090846122715376499441891383232923331995358546924260059157982131959849793013955458884239013777318487770147550799502228970340223063949312000000000000000000000 ≤ (215410398330280074153839473363696969153701846815642258263357642803443587280173805270274105974397446207342545438593529887476834465219693170968335659500801853240636086581120333 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 165187518397524986886187891586854626509398861842975312978253837810261058874652648607238010747309944097263354299400176255130120041335991519183952558060444186454088006561169408 rfl
  have hInt115 : (215410398330280074153839473363696969153701846815642258263357642803443587280173805270274105974397446207342545438593529887476834465219693170968335659500801853240636086581120333 : Int) * 1099511627776 < ((1260445981775 : Int)+1) * 187906694243495645090846122715376499441891383232923331995358546924260059157982131959849793013955458884239013777318487770147550799502228970340223063949312000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 22719175845970658204658231128521872932492521389948019017104709113999000283329483352611782266645514786975659477918311515017430758166237451156270505888867813545911993438830591 rfl
  have hBridge116 : (rdn ((((2 : Rat) * (q11EdgeS002G028082P03LogY * q11EdgeS002G028082P03LogH0)) - ((2 : Rat) * (((-q11EdgeS002G028082P03LogY) * q11EdgeS002G028082P03LogP6) / ((1 : Rat) - (q11EdgeS002G028082P03LogY ^ 2))))) + ((q11EdgeS002G028082P03LogK : Rat) * L2.lo))) = N3.frac (1260445981775) 1099511627776 := root129_rdn_cert (1260445981775 : Int) hInt113 hBridge92 hInt114 hInt115
  have hInt117 : 0 < (187906694243495645090846122715376499441891383232923331995358546924260059157982131959849793013955458884239013777318487770147550799502228970340223063949312000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt118 : ((1260445981782 : Int)-1) * 187906694243495645090846122715376499441891383232923331995358546924260059157982131959849793013955458884239013777318487770147550799502228970340223063949312000000000000000000000 < (215410398331260879875977715890034462405929045660672120263293796827959971120037988205248993129252463971483745842803532222791606243903309234202015590918004428076273502923862707 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 116154649016785315774314912590339169337661297323882840575165163214989801521239194164693215795864489931398102678195337352614331432206985356255059800234723483993780367111749631 rfl
  have hInt119 : (215410398331260879875977715890034462405929045660672120263293796827959971120037988205248993129252463971483745842803532222791606243903309234202015590918004428076273502923862707 : Int) * 1099511627776 ≤ (1260445981782 : Int) * 187906694243495645090846122715376499441891383232923331995358546924260059157982131959849793013955458884239013777318487770147550799502228970340223063949312000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 71752045226710329316531210125037330104230085909040491420193383709270257636742937795156577218090968952840911099123150417533219367295243614085163263714588516006219632888250368 rfl
  have hBridge120 : (rup (((((2 : Rat) * (q11EdgeS002G028082P03LogY * q11EdgeS002G028082P03LogH0)) + ((2 : Rat) * (((-q11EdgeS002G028082P03LogY) * q11EdgeS002G028082P03LogP6) / ((1 : Rat) - (q11EdgeS002G028082P03LogY ^ 2))))) + ((q11EdgeS002G028082P03LogUp - q11EdgeS002G028082P03LogDown) / q11EdgeS002G028082P03LogDown)) + ((q11EdgeS002G028082P03LogK : Rat) * L2.hi))) = N3.frac (1260445981782) 1099511627776 := root129_rup_cert (1260445981782 : Int) hInt117 hBridge112 hInt118 hInt119
  have hBridge121 : q11EdgeS002G028082P03LogPositive.lo = N3.frac (1260445981775) (1099511627776) := rfl
  have hBridge122 : q11EdgeS002G028082P03LogPositive.hi = N3.frac (630222990891) (549755813888) := rfl
  have hInt123 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt124 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt125 : (1260445981775 : Int) * 1099511627776 = (1260445981775 : Int) * 1099511627776 := rfl
  have hBridge126 : (rdn ((((2 : Rat) * (q11EdgeS002G028082P03LogY * q11EdgeS002G028082P03LogH0)) - ((2 : Rat) * (((-q11EdgeS002G028082P03LogY) * q11EdgeS002G028082P03LogP6) / ((1 : Rat) - (q11EdgeS002G028082P03LogY ^ 2))))) + ((q11EdgeS002G028082P03LogK : Rat) * L2.lo))) = q11EdgeS002G028082P03LogPositive.lo := by simpa only [hBridge116, hBridge121] using N3.eq hInt123 hInt124 hInt125
  have hInt127 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt128 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt129 : (1260445981782 : Int) * 549755813888 = (630222990891 : Int) * 1099511627776 := rfl
  have hBridge130 : (rup (((((2 : Rat) * (q11EdgeS002G028082P03LogY * q11EdgeS002G028082P03LogH0)) + ((2 : Rat) * (((-q11EdgeS002G028082P03LogY) * q11EdgeS002G028082P03LogP6) / ((1 : Rat) - (q11EdgeS002G028082P03LogY ^ 2))))) + ((q11EdgeS002G028082P03LogUp - q11EdgeS002G028082P03LogDown) / q11EdgeS002G028082P03LogDown)) + ((q11EdgeS002G028082P03LogK : Rat) * L2.hi))) = q11EdgeS002G028082P03LogPositive.hi := by simpa only [hBridge120, hBridge122] using N3.eq hInt127 hInt128 hInt129
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge66, abs_of_neg hBridge16]
  exact ⟨hBridge126, hBridge130⟩
def q11EdgeS002G028082P03LogValue : QI := ⟨((1260445981775 : Rat) / 1099511627776), ((630222990891 : Rat) / 549755813888)⟩
theorem q11EdgeS002G028082P03LogValue_exact : logI q11EdgeS002G028082P03LogArgument = q11EdgeS002G028082P03LogValue := by
  refine q11LogI082_exact q11EdgeS002G028082P03LogArgument q11EdgeS002G028082P03LogK q11EdgeS002G028082P03LogPositive q11EdgeS002G028082P03LogValue q11EdgeS002G028082P03LogK_exact q11EdgeS002G028082P03LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G028082P03LogArgument = N3.frac (1217149679322696851318398338463565629921) (386796275115499003650958878539626562500) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (386796275115499003650958878539626562500 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 386796275115499003650958878539626562499 rfl
  have hInt7 : (0 : Int) * 386796275115499003650958878539626562500 < (1217149679322696851318398338463565629921 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1217149679322696851318398338463565629920 rfl
  have hBridge8 : (0 : Rat) < q11EdgeS002G028082P03LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS002G028082P03LogPositive.lo = N3.frac (1260445981775) (1099511627776) := rfl
  have hBridge10 : q11EdgeS002G028082P03LogPositive.hi = N3.frac (630222990891) (549755813888) := rfl
  have hBridge11 : q11EdgeS002G028082P03LogValue.lo = N3.frac (1260445981775) (1099511627776) := rfl
  have hBridge12 : q11EdgeS002G028082P03LogValue.hi = N3.frac (630222990891) (549755813888) := rfl
  have hInt13 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1260445981775 : Int) * 1099511627776 = (1260445981775 : Int) * 1099511627776 := rfl
  have hBridge16 : q11EdgeS002G028082P03LogPositive.lo = q11EdgeS002G028082P03LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (630222990891 : Int) * 549755813888 = (630222990891 : Int) * 549755813888 := rfl
  have hBridge20 : q11EdgeS002G028082P03LogPositive.hi = q11EdgeS002G028082P03LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS002G028082P03AtanMagnitude : Rat := ((34687629200048317839 : Rat) / 3730691598437500000)
def q11EdgeS002G028082P03AtanReduced : Rat := ((3730691598437500000 : Rat) / 34687629200048317839)
def q11EdgeS002G028082P03AtanRatio : Rat := ((3730691598437500000 : Rat) / 34687629200048317839)
def q11EdgeS002G028082P03AtanDown : Rat := ((59126825423 : Rat) / 549755813888)
def q11EdgeS002G028082P03AtanUp : Rat := ((118253650847 : Rat) / 1099511627776)
def q11EdgeS002G028082P03AtanIndex : Nat := 0
theorem q11EdgeS002G028082P03AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS002G028082P03AtanArgument = q11EdgeS002G028082P03AtanMagnitude := by
  have hBridge1 : q11EdgeS002G028082P03AtanArgument = N3.frac (34687629200048317839) (3730691598437500000) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (3730691598437500000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 3730691598437499999 rfl
  have hInt5 : (0 : Int) * 3730691598437500000 ≤ (34687629200048317839 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 34687629200048317839 rfl
  have hBridge6 : (0 : Rat) ≤ q11EdgeS002G028082P03AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS002G028082P03AtanMagnitude = N3.frac (34687629200048317839) (3730691598437500000) := rfl
  have hInt8 : (3730691598437500000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (3730691598437500000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (34687629200048317839 : Int) * 3730691598437500000 = (34687629200048317839 : Int) * 3730691598437500000 := rfl
  have hBridge11 : q11EdgeS002G028082P03AtanArgument = q11EdgeS002G028082P03AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS002G028082P03AtanReduced_exact : q11AtanPArg082 q11EdgeS002G028082P03AtanMagnitude = q11EdgeS002G028082P03AtanReduced := by
  have hBridge1 : q11EdgeS002G028082P03AtanMagnitude = N3.frac (34687629200048317839) (3730691598437500000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (3730691598437500000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 3730691598437499999 rfl
  have hInt5 : (1 : Int) * 3730691598437500000 < (34687629200048317839 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 30956937601610817838 rfl
  have hBridge6 : (1 : Rat) < q11EdgeS002G028082P03AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (3730691598437500000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (34687629200048317839 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (34687629200048317839 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) * 3730691598437500000 * (34687629200048317839 : Int) = (3730691598437500000 : Int) * 1 * (34687629200048317839 : Int) := rfl
  have hBridge12 : ((1 : Rat) / q11EdgeS002G028082P03AtanMagnitude) = N3.frac (3730691598437500000) (34687629200048317839) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS002G028082P03AtanReduced = N3.frac (3730691598437500000) (34687629200048317839) := rfl
  have hInt14 : (34687629200048317839 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (34687629200048317839 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3730691598437500000 : Int) * 34687629200048317839 = (3730691598437500000 : Int) * 34687629200048317839 := rfl
  have hBridge17 : ((1 : Rat) / q11EdgeS002G028082P03AtanMagnitude) = q11EdgeS002G028082P03AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS002G028082P03AtanIndex_exact : atIdx q11EdgeS002G028082P03AtanReduced = q11EdgeS002G028082P03AtanIndex := by
  have hBridge1 : q11EdgeS002G028082P03AtanReduced = N3.frac (3730691598437500000) (34687629200048317839) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (34687629200048317839 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 34687629200048317838 rfl
  have hInt11 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt12 : (3730691598437500000 : Int) * 8 < (1 : Int) * 34687629200048317839 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 4842096412548317838 rfl
  have hBridge13 : q11EdgeS002G028082P03AtanReduced < ((1 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge9] using N3.lt hInt10 hInt11 hInt12
  simp only [atIdx, if_pos hBridge13, q11EdgeS002G028082P03AtanIndex]
theorem q11EdgeS002G028082P03AtanRatio_exact : (q11EdgeS002G028082P03AtanReduced - (q11EdgeS002G028082P03AtanIndex : Rat) / 4) / (1 + q11EdgeS002G028082P03AtanReduced * ((q11EdgeS002G028082P03AtanIndex : Rat) / 4)) = q11EdgeS002G028082P03AtanRatio := by
  have hBridge1 : q11EdgeS002G028082P03AtanReduced = N3.frac (3730691598437500000) (34687629200048317839) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge3 : (q11EdgeS002G028082P03AtanIndex : Rat) = (0 : Rat) := by simp only [q11EdgeS002G028082P03AtanIndex, Nat.cast_zero]
  have hBridge4 : (q11EdgeS002G028082P03AtanIndex : Rat) = N3.frac (0) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (0 : Int) * 1 * (1 : Int) = (0 : Int) * 1 * (4 : Int) := rfl
  have hBridge11 : ((q11EdgeS002G028082P03AtanIndex : Rat) / (4 : Rat)) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (34687629200048317839 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (34687629200048317839 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : ((3730691598437500000 : Int) * 1 - (0 : Int) * 34687629200048317839) * (34687629200048317839 : Int) = (3730691598437500000 : Int) * 34687629200048317839 * 1 := rfl
  have hBridge16 : (q11EdgeS002G028082P03AtanReduced - ((q11EdgeS002G028082P03AtanIndex : Rat) / (4 : Rat))) = N3.frac (3730691598437500000) (34687629200048317839) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (34687629200048317839 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (3730691598437500000 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 34687629200048317839 * 1 := rfl
  have hBridge22 : (q11EdgeS002G028082P03AtanReduced * ((q11EdgeS002G028082P03AtanIndex : Rat) / (4 : Rat))) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : ((1 : Int) * 1 + (0 : Int) * 1) * (1 : Int) = (1 : Int) * 1 * 1 := rfl
  have hBridge27 : ((1 : Rat) + (q11EdgeS002G028082P03AtanReduced * ((q11EdgeS002G028082P03AtanIndex : Rat) / (4 : Rat)))) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (34687629200048317839 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (34687629200048317839 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (3730691598437500000 : Int) * 1 * (34687629200048317839 : Int) = (3730691598437500000 : Int) * 34687629200048317839 * (1 : Int) := rfl
  have hBridge33 : ((q11EdgeS002G028082P03AtanReduced - ((q11EdgeS002G028082P03AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS002G028082P03AtanReduced * ((q11EdgeS002G028082P03AtanIndex : Rat) / (4 : Rat))))) = N3.frac (3730691598437500000) (34687629200048317839) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS002G028082P03AtanRatio = N3.frac (3730691598437500000) (34687629200048317839) := rfl
  have hInt35 : (34687629200048317839 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (34687629200048317839 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (3730691598437500000 : Int) * 34687629200048317839 = (3730691598437500000 : Int) * 34687629200048317839 := rfl
  have hBridge38 : ((q11EdgeS002G028082P03AtanReduced - ((q11EdgeS002G028082P03AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS002G028082P03AtanReduced * ((q11EdgeS002G028082P03AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS002G028082P03AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS002G028082P03AtanDown_exact : rdn q11EdgeS002G028082P03AtanRatio = q11EdgeS002G028082P03AtanDown := by
  have hBridge1 : q11EdgeS002G028082P03AtanRatio = N3.frac (3730691598437500000) (34687629200048317839) := rfl
  have hInt2 : 0 < (34687629200048317839 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : (118253650846 : Int) * 34687629200048317839 ≤ (3730691598437500000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 30234899137260758206 rfl
  have hInt4 : (3730691598437500000 : Int) * 1099511627776 < ((118253650846 : Int)+1) * 34687629200048317839 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 4452730062787559632 rfl
  have hBridge5 : (rdn q11EdgeS002G028082P03AtanRatio) = N3.frac (118253650846) 1099511627776 := root129_rdn_cert (118253650846 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS002G028082P03AtanDown = N3.frac (59126825423) (549755813888) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (118253650846 : Int) * 549755813888 = (59126825423 : Int) * 1099511627776 := rfl
  have hBridge10 : (rdn q11EdgeS002G028082P03AtanRatio) = q11EdgeS002G028082P03AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS002G028082P03AtanUp_exact : rup q11EdgeS002G028082P03AtanRatio = q11EdgeS002G028082P03AtanUp := by
  have hBridge1 : q11EdgeS002G028082P03AtanRatio = N3.frac (3730691598437500000) (34687629200048317839) := rfl
  have hInt2 : 0 < (34687629200048317839 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : ((118253650847 : Int)-1) * 34687629200048317839 < (3730691598437500000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 30234899137260758205 rfl
  have hInt4 : (3730691598437500000 : Int) * 1099511627776 ≤ (118253650847 : Int) * 34687629200048317839 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 4452730062787559633 rfl
  have hBridge5 : (rup q11EdgeS002G028082P03AtanRatio) = N3.frac (118253650847) 1099511627776 := root129_rup_cert (118253650847 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS002G028082P03AtanUp = N3.frac (118253650847) (1099511627776) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (118253650847 : Int) * 1099511627776 = (118253650847 : Int) * 1099511627776 := rfl
  have hBridge10 : (rup q11EdgeS002G028082P03AtanRatio) = q11EdgeS002G028082P03AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS002G028082P03AtanH0 : Rat := ((8704330125805262301247019099645687279015715422834755570553358432564189981523233737622995580553562247607013443325780440357 : Rat) / (3465 * 2 ^ 390))
def q11EdgeS002G028082P03AtanH1 : Rat := ((9570636587907242940561205946114768608217371482835144391291340596249924205500247924789959358987707 : Rat) / (3465 * 2 ^ 312))
def q11EdgeS002G028082P03AtanH2 : Rat := ((18974978015824409041900531758958648649062759568146865867854696873963963237 : Rat) / (3465 * 2 ^ 234))
def q11EdgeS002G028082P03AtanH3 : Rat := ((8962453500915648204670092235360579615191284007295 : Rat) / (693 * 2 ^ 156))
def q11EdgeS002G028082P03AtanH4 : Rat := ((3293082170578812958281623 : Rat) / (99 * 2 ^ 78))
def q11EdgeS002G028082P03AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS002G028082P03AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS002G028082P03AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS002G028082P03AtanP1 : Rat := ((3495981484601919128929 : Rat) / (1 * 2 ^ 78))
def q11EdgeS002G028082P03AtanP2 : Rat := ((12221886540679438515564692139042646124687041 : Rat) / (1 * 2 ^ 156))
def q11EdgeS002G028082P03AtanP3 : Rat := ((42727489053120717130365446277362956639150853938103665241454509089 : Rat) / (1 * 2 ^ 234))
def q11EdgeS002G028082P03AtanP4 : Rat := ((149374510613241212496737019403251002716676911441808575137309220467692220647830193335681 : Rat) / (1 * 2 ^ 312))
def q11EdgeS002G028082P03AtanP5 : Rat := ((522210523375364139426819846490513970875928795356838501269035283356537636148490160116892590577122768415015649 : Rat) / (1 * 2 ^ 390))
def q11EdgeS002G028082P03AtanP6 : Rat := ((1825638320784550716541412932036534331165741996881076508849874383564336525162384499612755711950501797312150706633702329409983609921 : Rat) / (1 * 2 ^ 468))
theorem q11EdgeS002G028082P03AtanH6_exact : hsum (-q11EdgeS002G028082P03AtanDown ^ 2) 6 0 = q11EdgeS002G028082P03AtanH6 := by
  have hBridge1 : q11EdgeS002G028082P03AtanDown = N3.frac (59126825423) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (59126825423 : Int) * (59126825423 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (3495981484601919128929 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS002G028082P03AtanDown * q11EdgeS002G028082P03AtanDown) = N3.frac (3495981484601919128929) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G028082P03AtanDown ^ 2) = (q11EdgeS002G028082P03AtanDown * q11EdgeS002G028082P03AtanDown) := pow_two q11EdgeS002G028082P03AtanDown
  have hBridge8 : (q11EdgeS002G028082P03AtanDown ^ 2) = N3.frac (3495981484601919128929) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G028082P03AtanDown ^ 2)) = N3.frac (-3495981484601919128929) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (3495981484601919128929) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G028082P03AtanH6 = N3.frac (0) (1) := rfl
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge15 : (0 : Rat) = q11EdgeS002G028082P03AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS002G028082P03AtanH5_exact : hsum (-q11EdgeS002G028082P03AtanDown ^ 2) 5 1 = q11EdgeS002G028082P03AtanH5 := by
  have hBridge1 : q11EdgeS002G028082P03AtanDown = N3.frac (59126825423) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (59126825423 : Int) * (59126825423 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (3495981484601919128929 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS002G028082P03AtanDown * q11EdgeS002G028082P03AtanDown) = N3.frac (3495981484601919128929) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G028082P03AtanDown ^ 2) = (q11EdgeS002G028082P03AtanDown * q11EdgeS002G028082P03AtanDown) := pow_two q11EdgeS002G028082P03AtanDown
  have hBridge8 : (q11EdgeS002G028082P03AtanDown ^ 2) = N3.frac (3495981484601919128929) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G028082P03AtanDown ^ 2)) = N3.frac (-3495981484601919128929) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (3495981484601919128929) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G028082P03AtanH5 = N3.frac (1) (11) := rfl
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G028082P03AtanH6 = N3.frac (0) (1) := rfl
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (-3495981484601919128929 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS002G028082P03AtanDown ^ 2)) * q11EdgeS002G028082P03AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS002G028082P03AtanDown ^ 2)) * q11EdgeS002G028082P03AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS002G028082P03AtanDown ^ 2)) * q11EdgeS002G028082P03AtanH6)) = q11EdgeS002G028082P03AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G028082P03AtanDown ^ 2) 5 0 q11EdgeS002G028082P03AtanH6 q11EdgeS002G028082P03AtanH5 q11EdgeS002G028082P03AtanH6_exact hBridge33
private theorem root158SharedFracBridge_0e708a53e8d2285b : q11EdgeS002G028082P03AtanH4 = N3.frac (3293082170578812958281623) (((99 * 2 ^ 78 : Nat) : Int)) := by simp only [q11EdgeS002G028082P03AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G028082P03AtanH4_exact : hsum (-q11EdgeS002G028082P03AtanDown ^ 2) 4 2 = q11EdgeS002G028082P03AtanH4 := by
  have hBridge1 : q11EdgeS002G028082P03AtanDown = N3.frac (59126825423) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (59126825423 : Int) * (59126825423 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (3495981484601919128929 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS002G028082P03AtanDown * q11EdgeS002G028082P03AtanDown) = N3.frac (3495981484601919128929) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G028082P03AtanDown ^ 2) = (q11EdgeS002G028082P03AtanDown * q11EdgeS002G028082P03AtanDown) := pow_two q11EdgeS002G028082P03AtanDown
  have hBridge8 : (q11EdgeS002G028082P03AtanDown ^ 2) = N3.frac (3495981484601919128929) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G028082P03AtanDown ^ 2)) = N3.frac (-3495981484601919128929) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (3495981484601919128929) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G028082P03AtanH4 = N3.frac (3293082170578812958281623) (((99 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_0e708a53e8d2285b
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G028082P03AtanH5 = N3.frac (1) (11) := rfl
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (((11 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-3495981484601919128929 : Int) * (1 : Int) * (((11 * 2 ^ 78 : Nat) : Int) : Int) = (-3495981484601919128929 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS002G028082P03AtanDown ^ 2)) * q11EdgeS002G028082P03AtanH5) = N3.frac (-3495981484601919128929) (((11 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 78 : Nat) : Int) + (-3495981484601919128929 : Int) * 9) * (((99 * 2 ^ 78 : Nat) : Int) : Int) = (3293082170578812958281623 : Int) * 9 * ((11 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS002G028082P03AtanDown ^ 2)) * q11EdgeS002G028082P03AtanH5)) = N3.frac (3293082170578812958281623) (((99 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (3293082170578812958281623 : Int) * ((99 * 2 ^ 78 : Nat) : Int) = (3293082170578812958281623 : Int) * ((99 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS002G028082P03AtanDown ^ 2)) * q11EdgeS002G028082P03AtanH5)) = q11EdgeS002G028082P03AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G028082P03AtanDown ^ 2) 4 1 q11EdgeS002G028082P03AtanH5 q11EdgeS002G028082P03AtanH4 q11EdgeS002G028082P03AtanH5_exact hBridge33
private theorem root158SharedFracBridge_4daa42c91e8563c6 : q11EdgeS002G028082P03AtanH3 = N3.frac (8962453500915648204670092235360579615191284007295) (((693 * 2 ^ 156 : Nat) : Int)) := by simp only [q11EdgeS002G028082P03AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G028082P03AtanH3_exact : hsum (-q11EdgeS002G028082P03AtanDown ^ 2) 3 3 = q11EdgeS002G028082P03AtanH3 := by
  have hBridge1 : q11EdgeS002G028082P03AtanDown = N3.frac (59126825423) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (59126825423 : Int) * (59126825423 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (3495981484601919128929 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS002G028082P03AtanDown * q11EdgeS002G028082P03AtanDown) = N3.frac (3495981484601919128929) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G028082P03AtanDown ^ 2) = (q11EdgeS002G028082P03AtanDown * q11EdgeS002G028082P03AtanDown) := pow_two q11EdgeS002G028082P03AtanDown
  have hBridge8 : (q11EdgeS002G028082P03AtanDown ^ 2) = N3.frac (3495981484601919128929) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G028082P03AtanDown ^ 2)) = N3.frac (-3495981484601919128929) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (3495981484601919128929) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G028082P03AtanH3 = N3.frac (8962453500915648204670092235360579615191284007295) (((693 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_4daa42c91e8563c6
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G028082P03AtanH4 = N3.frac (3293082170578812958281623) (((99 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_0e708a53e8d2285b
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((99 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt23 : (-3495981484601919128929 : Int) * (3293082170578812958281623 : Int) * (((99 * 2 ^ 156 : Nat) : Int) : Int) = (-11512554295616228816458238153060224132828371767 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((99 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS002G028082P03AtanDown ^ 2)) * q11EdgeS002G028082P03AtanH4) = N3.frac (-11512554295616228816458238153060224132828371767) (((99 * 2 ^ 156 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((99 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt27 : (((693 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt28 : ((1 : Int) * ((99 * 2 ^ 156 : Nat) : Int) + (-11512554295616228816458238153060224132828371767 : Int) * 7) * (((693 * 2 ^ 156 : Nat) : Int) : Int) = (8962453500915648204670092235360579615191284007295 : Int) * 7 * ((99 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS002G028082P03AtanDown ^ 2)) * q11EdgeS002G028082P03AtanH4)) = N3.frac (8962453500915648204670092235360579615191284007295) (((693 * 2 ^ 156 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((693 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt31 : (((693 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt32 : (8962453500915648204670092235360579615191284007295 : Int) * ((693 * 2 ^ 156 : Nat) : Int) = (8962453500915648204670092235360579615191284007295 : Int) * ((693 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS002G028082P03AtanDown ^ 2)) * q11EdgeS002G028082P03AtanH4)) = q11EdgeS002G028082P03AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G028082P03AtanDown ^ 2) 3 2 q11EdgeS002G028082P03AtanH4 q11EdgeS002G028082P03AtanH3 q11EdgeS002G028082P03AtanH4_exact hBridge33
private theorem root158SharedFracBridge_47b54bd0e9142c7b : q11EdgeS002G028082P03AtanH2 = N3.frac (18974978015824409041900531758958648649062759568146865867854696873963963237) (((3465 * 2 ^ 234 : Nat) : Int)) := by simp only [q11EdgeS002G028082P03AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G028082P03AtanH2_exact : hsum (-q11EdgeS002G028082P03AtanDown ^ 2) 2 4 = q11EdgeS002G028082P03AtanH2 := by
  have hBridge1 : q11EdgeS002G028082P03AtanDown = N3.frac (59126825423) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (59126825423 : Int) * (59126825423 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (3495981484601919128929 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS002G028082P03AtanDown * q11EdgeS002G028082P03AtanDown) = N3.frac (3495981484601919128929) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G028082P03AtanDown ^ 2) = (q11EdgeS002G028082P03AtanDown * q11EdgeS002G028082P03AtanDown) := pow_two q11EdgeS002G028082P03AtanDown
  have hBridge8 : (q11EdgeS002G028082P03AtanDown ^ 2) = N3.frac (3495981484601919128929) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G028082P03AtanDown ^ 2)) = N3.frac (-3495981484601919128929) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (3495981484601919128929) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G028082P03AtanH2 = N3.frac (18974978015824409041900531758958648649062759568146865867854696873963963237) (((3465 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_47b54bd0e9142c7b
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G028082P03AtanH3 = N3.frac (8962453500915648204670092235360579615191284007295) (((693 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_4daa42c91e8563c6
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((693 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt22 : (((693 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt23 : (-3495981484601919128929 : Int) * (8962453500915648204670092235360579615191284007295 : Int) * (((693 * 2 ^ 234 : Nat) : Int) : Int) = (-31332571495806755373722298254653181026342900541889132611164054881537055 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((693 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS002G028082P03AtanDown ^ 2)) * q11EdgeS002G028082P03AtanH3) = N3.frac (-31332571495806755373722298254653181026342900541889132611164054881537055) (((693 * 2 ^ 234 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((693 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt27 : (((3465 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((693 * 2 ^ 234 : Nat) : Int) + (-31332571495806755373722298254653181026342900541889132611164054881537055 : Int) * 5) * (((3465 * 2 ^ 234 : Nat) : Int) : Int) = (18974978015824409041900531758958648649062759568146865867854696873963963237 : Int) * 5 * ((693 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS002G028082P03AtanDown ^ 2)) * q11EdgeS002G028082P03AtanH3)) = N3.frac (18974978015824409041900531758958648649062759568146865867854696873963963237) (((3465 * 2 ^ 234 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (18974978015824409041900531758958648649062759568146865867854696873963963237 : Int) * ((3465 * 2 ^ 234 : Nat) : Int) = (18974978015824409041900531758958648649062759568146865867854696873963963237 : Int) * ((3465 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS002G028082P03AtanDown ^ 2)) * q11EdgeS002G028082P03AtanH3)) = q11EdgeS002G028082P03AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G028082P03AtanDown ^ 2) 2 3 q11EdgeS002G028082P03AtanH3 q11EdgeS002G028082P03AtanH2 q11EdgeS002G028082P03AtanH3_exact hBridge33
private theorem root158SharedFracBridge_825bae40ad2ededd : q11EdgeS002G028082P03AtanH1 = N3.frac (9570636587907242940561205946114768608217371482835144391291340596249924205500247924789959358987707) (((3465 * 2 ^ 312 : Nat) : Int)) := by simp only [q11EdgeS002G028082P03AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G028082P03AtanH1_exact : hsum (-q11EdgeS002G028082P03AtanDown ^ 2) 1 5 = q11EdgeS002G028082P03AtanH1 := by
  have hBridge1 : q11EdgeS002G028082P03AtanDown = N3.frac (59126825423) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (59126825423 : Int) * (59126825423 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (3495981484601919128929 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS002G028082P03AtanDown * q11EdgeS002G028082P03AtanDown) = N3.frac (3495981484601919128929) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G028082P03AtanDown ^ 2) = (q11EdgeS002G028082P03AtanDown * q11EdgeS002G028082P03AtanDown) := pow_two q11EdgeS002G028082P03AtanDown
  have hBridge8 : (q11EdgeS002G028082P03AtanDown ^ 2) = N3.frac (3495981484601919128929) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G028082P03AtanDown ^ 2)) = N3.frac (-3495981484601919128929) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (3495981484601919128929) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G028082P03AtanH1 = N3.frac (9570636587907242940561205946114768608217371482835144391291340596249924205500247924789959358987707) (((3465 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_825bae40ad2ededd
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G028082P03AtanH2 = N3.frac (18974978015824409041900531758958648649062759568146865867854696873963963237) (((3465 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_47b54bd0e9142c7b
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-3495981484601919128929 : Int) * (18974978015824409041900531758958648649062759568146865867854696873963963237 : Int) * (((3465 * 2 ^ 312 : Nat) : Int) : Int) = (-66336171814050595244458392267390346337799311391160098118163532791731197924126431758951619183173 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((3465 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS002G028082P03AtanDown ^ 2)) * q11EdgeS002G028082P03AtanH2) = N3.frac (-66336171814050595244458392267390346337799311391160098118163532791731197924126431758951619183173) (((3465 * 2 ^ 312 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((3465 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 312 : Nat) : Int) + (-66336171814050595244458392267390346337799311391160098118163532791731197924126431758951619183173 : Int) * 3) * (((3465 * 2 ^ 312 : Nat) : Int) : Int) = (9570636587907242940561205946114768608217371482835144391291340596249924205500247924789959358987707 : Int) * 3 * ((3465 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS002G028082P03AtanDown ^ 2)) * q11EdgeS002G028082P03AtanH2)) = N3.frac (9570636587907242940561205946114768608217371482835144391291340596249924205500247924789959358987707) (((3465 * 2 ^ 312 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (9570636587907242940561205946114768608217371482835144391291340596249924205500247924789959358987707 : Int) * ((3465 * 2 ^ 312 : Nat) : Int) = (9570636587907242940561205946114768608217371482835144391291340596249924205500247924789959358987707 : Int) * ((3465 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS002G028082P03AtanDown ^ 2)) * q11EdgeS002G028082P03AtanH2)) = q11EdgeS002G028082P03AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G028082P03AtanDown ^ 2) 1 4 q11EdgeS002G028082P03AtanH2 q11EdgeS002G028082P03AtanH1 q11EdgeS002G028082P03AtanH2_exact hBridge33
private theorem root158SharedFracBridge_eadef7c6a4196080 : q11EdgeS002G028082P03AtanH0 = N3.frac (8704330125805262301247019099645687279015715422834755570553358432564189981523233737622995580553562247607013443325780440357) (((3465 * 2 ^ 390 : Nat) : Int)) := by simp only [q11EdgeS002G028082P03AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G028082P03AtanH0_exact : hsum (-q11EdgeS002G028082P03AtanDown ^ 2) 0 6 = q11EdgeS002G028082P03AtanH0 := by
  have hBridge1 : q11EdgeS002G028082P03AtanDown = N3.frac (59126825423) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (59126825423 : Int) * (59126825423 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (3495981484601919128929 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS002G028082P03AtanDown * q11EdgeS002G028082P03AtanDown) = N3.frac (3495981484601919128929) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G028082P03AtanDown ^ 2) = (q11EdgeS002G028082P03AtanDown * q11EdgeS002G028082P03AtanDown) := pow_two q11EdgeS002G028082P03AtanDown
  have hBridge8 : (q11EdgeS002G028082P03AtanDown ^ 2) = N3.frac (3495981484601919128929) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G028082P03AtanDown ^ 2)) = N3.frac (-3495981484601919128929) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (3495981484601919128929) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G028082P03AtanH0 = N3.frac (8704330125805262301247019099645687279015715422834755570553358432564189981523233737622995580553562247607013443325780440357) (((3465 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_eadef7c6a4196080
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G028082P03AtanH1 = N3.frac (9570636587907242940561205946114768608217371482835144391291340596249924205500247924789959358987707) (((3465 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_825bae40ad2ededd
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-3495981484601919128929 : Int) * (9570636587907242940561205946114768608217371482835144391291340596249924205500247924789959358987707 : Int) * (((3465 * 2 ^ 390 : Nat) : Int) : Int) = (-33458768307177408867980832962160518398767557783661882530855112761341278523987687564232104129716644898264379804659075803 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((3465 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS002G028082P03AtanDown ^ 2)) * q11EdgeS002G028082P03AtanH1) = N3.frac (-33458768307177408867980832962160518398767557783661882530855112761341278523987687564232104129716644898264379804659075803) (((3465 * 2 ^ 390 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((3465 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 390 : Nat) : Int) + (-33458768307177408867980832962160518398767557783661882530855112761341278523987687564232104129716644898264379804659075803 : Int) * 1) * (((3465 * 2 ^ 390 : Nat) : Int) : Int) = (8704330125805262301247019099645687279015715422834755570553358432564189981523233737622995580553562247607013443325780440357 : Int) * 1 * ((3465 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS002G028082P03AtanDown ^ 2)) * q11EdgeS002G028082P03AtanH1)) = N3.frac (8704330125805262301247019099645687279015715422834755570553358432564189981523233737622995580553562247607013443325780440357) (((3465 * 2 ^ 390 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (8704330125805262301247019099645687279015715422834755570553358432564189981523233737622995580553562247607013443325780440357 : Int) * ((3465 * 2 ^ 390 : Nat) : Int) = (8704330125805262301247019099645687279015715422834755570553358432564189981523233737622995580553562247607013443325780440357 : Int) * ((3465 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS002G028082P03AtanDown ^ 2)) * q11EdgeS002G028082P03AtanH1)) = q11EdgeS002G028082P03AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G028082P03AtanDown ^ 2) 0 5 q11EdgeS002G028082P03AtanH1 q11EdgeS002G028082P03AtanH0 q11EdgeS002G028082P03AtanH1_exact hBridge33
theorem q11EdgeS002G028082P03AtanP0_exact : (q11EdgeS002G028082P03AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS002G028082P03AtanP0 := by
  have hBridge1 : q11EdgeS002G028082P03AtanP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS002G028082P03AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_4e12910dd49ec63d : q11EdgeS002G028082P03AtanP1 = N3.frac (3495981484601919128929) (((1 * 2 ^ 78 : Nat) : Int)) := by simp only [q11EdgeS002G028082P03AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G028082P03AtanP1_exact : (q11EdgeS002G028082P03AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS002G028082P03AtanP1 := by
  have hBridge1 : q11EdgeS002G028082P03AtanP1 = N3.frac (3495981484601919128929) (((1 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_4e12910dd49ec63d
  have hBridge2 : q11EdgeS002G028082P03AtanP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS002G028082P03AtanDown = N3.frac (59126825423) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (59126825423 : Int) * (59126825423 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (3495981484601919128929 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS002G028082P03AtanDown * q11EdgeS002G028082P03AtanDown) = N3.frac (3495981484601919128929) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G028082P03AtanDown ^ 2) = (q11EdgeS002G028082P03AtanDown * q11EdgeS002G028082P03AtanDown) := pow_two q11EdgeS002G028082P03AtanDown
  have hBridge10 : (q11EdgeS002G028082P03AtanDown ^ 2) = N3.frac (3495981484601919128929) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (3495981484601919128929 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (3495981484601919128929 : Int) * 1 * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G028082P03AtanP0 * (q11EdgeS002G028082P03AtanDown ^ 2)) = N3.frac (3495981484601919128929) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (3495981484601919128929 : Int) * ((1 * 2 ^ 78 : Nat) : Int) = (3495981484601919128929 : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G028082P03AtanP0 * (q11EdgeS002G028082P03AtanDown ^ 2)) = q11EdgeS002G028082P03AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G028082P03AtanDown ^ 2) 0 q11EdgeS002G028082P03AtanP0 q11EdgeS002G028082P03AtanP1 q11EdgeS002G028082P03AtanP0_exact hBridge19
private theorem root158SharedFracBridge_52d9cb2639f75c41 : q11EdgeS002G028082P03AtanP2 = N3.frac (12221886540679438515564692139042646124687041) (((1 * 2 ^ 156 : Nat) : Int)) := by simp only [q11EdgeS002G028082P03AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G028082P03AtanP2_exact : (q11EdgeS002G028082P03AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS002G028082P03AtanP2 := by
  have hBridge1 : q11EdgeS002G028082P03AtanP2 = N3.frac (12221886540679438515564692139042646124687041) (((1 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_52d9cb2639f75c41
  have hBridge2 : q11EdgeS002G028082P03AtanP1 = N3.frac (3495981484601919128929) (((1 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_4e12910dd49ec63d
  have hBridge3 : q11EdgeS002G028082P03AtanDown = N3.frac (59126825423) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (59126825423 : Int) * (59126825423 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (3495981484601919128929 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS002G028082P03AtanDown * q11EdgeS002G028082P03AtanDown) = N3.frac (3495981484601919128929) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G028082P03AtanDown ^ 2) = (q11EdgeS002G028082P03AtanDown * q11EdgeS002G028082P03AtanDown) := pow_two q11EdgeS002G028082P03AtanDown
  have hBridge10 : (q11EdgeS002G028082P03AtanDown ^ 2) = N3.frac (3495981484601919128929) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (3495981484601919128929 : Int) * (3495981484601919128929 : Int) * (((1 * 2 ^ 156 : Nat) : Int) : Int) = (12221886540679438515564692139042646124687041 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G028082P03AtanP1 * (q11EdgeS002G028082P03AtanDown ^ 2)) = N3.frac (12221886540679438515564692139042646124687041) (((1 * 2 ^ 156 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (12221886540679438515564692139042646124687041 : Int) * ((1 * 2 ^ 156 : Nat) : Int) = (12221886540679438515564692139042646124687041 : Int) * ((1 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G028082P03AtanP1 * (q11EdgeS002G028082P03AtanDown ^ 2)) = q11EdgeS002G028082P03AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G028082P03AtanDown ^ 2) 1 q11EdgeS002G028082P03AtanP1 q11EdgeS002G028082P03AtanP2 q11EdgeS002G028082P03AtanP1_exact hBridge19
private theorem root158SharedFracBridge_75d4a952ed53ec40 : q11EdgeS002G028082P03AtanP3 = N3.frac (42727489053120717130365446277362956639150853938103665241454509089) (((1 * 2 ^ 234 : Nat) : Int)) := by simp only [q11EdgeS002G028082P03AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G028082P03AtanP3_exact : (q11EdgeS002G028082P03AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS002G028082P03AtanP3 := by
  have hBridge1 : q11EdgeS002G028082P03AtanP3 = N3.frac (42727489053120717130365446277362956639150853938103665241454509089) (((1 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_75d4a952ed53ec40
  have hBridge2 : q11EdgeS002G028082P03AtanP2 = N3.frac (12221886540679438515564692139042646124687041) (((1 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_52d9cb2639f75c41
  have hBridge3 : q11EdgeS002G028082P03AtanDown = N3.frac (59126825423) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (59126825423 : Int) * (59126825423 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (3495981484601919128929 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS002G028082P03AtanDown * q11EdgeS002G028082P03AtanDown) = N3.frac (3495981484601919128929) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G028082P03AtanDown ^ 2) = (q11EdgeS002G028082P03AtanDown * q11EdgeS002G028082P03AtanDown) := pow_two q11EdgeS002G028082P03AtanDown
  have hBridge10 : (q11EdgeS002G028082P03AtanDown ^ 2) = N3.frac (3495981484601919128929) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (12221886540679438515564692139042646124687041 : Int) * (3495981484601919128929 : Int) * (((1 * 2 ^ 234 : Nat) : Int) : Int) = (42727489053120717130365446277362956639150853938103665241454509089 : Int) * ((1 * 2 ^ 156 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G028082P03AtanP2 * (q11EdgeS002G028082P03AtanDown ^ 2)) = N3.frac (42727489053120717130365446277362956639150853938103665241454509089) (((1 * 2 ^ 234 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (42727489053120717130365446277362956639150853938103665241454509089 : Int) * ((1 * 2 ^ 234 : Nat) : Int) = (42727489053120717130365446277362956639150853938103665241454509089 : Int) * ((1 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G028082P03AtanP2 * (q11EdgeS002G028082P03AtanDown ^ 2)) = q11EdgeS002G028082P03AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G028082P03AtanDown ^ 2) 2 q11EdgeS002G028082P03AtanP2 q11EdgeS002G028082P03AtanP3 q11EdgeS002G028082P03AtanP2_exact hBridge19
private theorem root158SharedFracBridge_60ad4fd6e1bfbb12 : q11EdgeS002G028082P03AtanP4 = N3.frac (149374510613241212496737019403251002716676911441808575137309220467692220647830193335681) (((1 * 2 ^ 312 : Nat) : Int)) := by simp only [q11EdgeS002G028082P03AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G028082P03AtanP4_exact : (q11EdgeS002G028082P03AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS002G028082P03AtanP4 := by
  have hBridge1 : q11EdgeS002G028082P03AtanP4 = N3.frac (149374510613241212496737019403251002716676911441808575137309220467692220647830193335681) (((1 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_60ad4fd6e1bfbb12
  have hBridge2 : q11EdgeS002G028082P03AtanP3 = N3.frac (42727489053120717130365446277362956639150853938103665241454509089) (((1 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_75d4a952ed53ec40
  have hBridge3 : q11EdgeS002G028082P03AtanDown = N3.frac (59126825423) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (59126825423 : Int) * (59126825423 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (3495981484601919128929 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS002G028082P03AtanDown * q11EdgeS002G028082P03AtanDown) = N3.frac (3495981484601919128929) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G028082P03AtanDown ^ 2) = (q11EdgeS002G028082P03AtanDown * q11EdgeS002G028082P03AtanDown) := pow_two q11EdgeS002G028082P03AtanDown
  have hBridge10 : (q11EdgeS002G028082P03AtanDown ^ 2) = N3.frac (3495981484601919128929) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (42727489053120717130365446277362956639150853938103665241454509089 : Int) * (3495981484601919128929 : Int) * (((1 * 2 ^ 312 : Nat) : Int) : Int) = (149374510613241212496737019403251002716676911441808575137309220467692220647830193335681 : Int) * ((1 * 2 ^ 234 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G028082P03AtanP3 * (q11EdgeS002G028082P03AtanDown ^ 2)) = N3.frac (149374510613241212496737019403251002716676911441808575137309220467692220647830193335681) (((1 * 2 ^ 312 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (149374510613241212496737019403251002716676911441808575137309220467692220647830193335681 : Int) * ((1 * 2 ^ 312 : Nat) : Int) = (149374510613241212496737019403251002716676911441808575137309220467692220647830193335681 : Int) * ((1 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G028082P03AtanP3 * (q11EdgeS002G028082P03AtanDown ^ 2)) = q11EdgeS002G028082P03AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G028082P03AtanDown ^ 2) 3 q11EdgeS002G028082P03AtanP3 q11EdgeS002G028082P03AtanP4 q11EdgeS002G028082P03AtanP3_exact hBridge19
private theorem root158SharedFracBridge_ecd8ea07c5d0e39c : q11EdgeS002G028082P03AtanP5 = N3.frac (522210523375364139426819846490513970875928795356838501269035283356537636148490160116892590577122768415015649) (((1 * 2 ^ 390 : Nat) : Int)) := by simp only [q11EdgeS002G028082P03AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G028082P03AtanP5_exact : (q11EdgeS002G028082P03AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS002G028082P03AtanP5 := by
  have hBridge1 : q11EdgeS002G028082P03AtanP5 = N3.frac (522210523375364139426819846490513970875928795356838501269035283356537636148490160116892590577122768415015649) (((1 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_ecd8ea07c5d0e39c
  have hBridge2 : q11EdgeS002G028082P03AtanP4 = N3.frac (149374510613241212496737019403251002716676911441808575137309220467692220647830193335681) (((1 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_60ad4fd6e1bfbb12
  have hBridge3 : q11EdgeS002G028082P03AtanDown = N3.frac (59126825423) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (59126825423 : Int) * (59126825423 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (3495981484601919128929 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS002G028082P03AtanDown * q11EdgeS002G028082P03AtanDown) = N3.frac (3495981484601919128929) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G028082P03AtanDown ^ 2) = (q11EdgeS002G028082P03AtanDown * q11EdgeS002G028082P03AtanDown) := pow_two q11EdgeS002G028082P03AtanDown
  have hBridge10 : (q11EdgeS002G028082P03AtanDown ^ 2) = N3.frac (3495981484601919128929) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (149374510613241212496737019403251002716676911441808575137309220467692220647830193335681 : Int) * (3495981484601919128929 : Int) * (((1 * 2 ^ 390 : Nat) : Int) : Int) = (522210523375364139426819846490513970875928795356838501269035283356537636148490160116892590577122768415015649 : Int) * ((1 * 2 ^ 312 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G028082P03AtanP4 * (q11EdgeS002G028082P03AtanDown ^ 2)) = N3.frac (522210523375364139426819846490513970875928795356838501269035283356537636148490160116892590577122768415015649) (((1 * 2 ^ 390 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (522210523375364139426819846490513970875928795356838501269035283356537636148490160116892590577122768415015649 : Int) * ((1 * 2 ^ 390 : Nat) : Int) = (522210523375364139426819846490513970875928795356838501269035283356537636148490160116892590577122768415015649 : Int) * ((1 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G028082P03AtanP4 * (q11EdgeS002G028082P03AtanDown ^ 2)) = q11EdgeS002G028082P03AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G028082P03AtanDown ^ 2) 4 q11EdgeS002G028082P03AtanP4 q11EdgeS002G028082P03AtanP5 q11EdgeS002G028082P03AtanP4_exact hBridge19
private theorem root158SharedFracBridge_8ce85b9ea2b38ac0 : q11EdgeS002G028082P03AtanP6 = N3.frac (1825638320784550716541412932036534331165741996881076508849874383564336525162384499612755711950501797312150706633702329409983609921) (((1 * 2 ^ 468 : Nat) : Int)) := by simp only [q11EdgeS002G028082P03AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G028082P03AtanP6_exact : (q11EdgeS002G028082P03AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS002G028082P03AtanP6 := by
  have hBridge1 : q11EdgeS002G028082P03AtanP6 = N3.frac (1825638320784550716541412932036534331165741996881076508849874383564336525162384499612755711950501797312150706633702329409983609921) (((1 * 2 ^ 468 : Nat) : Int)) := root158SharedFracBridge_8ce85b9ea2b38ac0
  have hBridge2 : q11EdgeS002G028082P03AtanP5 = N3.frac (522210523375364139426819846490513970875928795356838501269035283356537636148490160116892590577122768415015649) (((1 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_ecd8ea07c5d0e39c
  have hBridge3 : q11EdgeS002G028082P03AtanDown = N3.frac (59126825423) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (59126825423 : Int) * (59126825423 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (3495981484601919128929 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS002G028082P03AtanDown * q11EdgeS002G028082P03AtanDown) = N3.frac (3495981484601919128929) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G028082P03AtanDown ^ 2) = (q11EdgeS002G028082P03AtanDown * q11EdgeS002G028082P03AtanDown) := pow_two q11EdgeS002G028082P03AtanDown
  have hBridge10 : (q11EdgeS002G028082P03AtanDown ^ 2) = N3.frac (3495981484601919128929) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (522210523375364139426819846490513970875928795356838501269035283356537636148490160116892590577122768415015649 : Int) * (3495981484601919128929 : Int) * (((1 * 2 ^ 468 : Nat) : Int) : Int) = (1825638320784550716541412932036534331165741996881076508849874383564336525162384499612755711950501797312150706633702329409983609921 : Int) * ((1 * 2 ^ 390 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G028082P03AtanP5 * (q11EdgeS002G028082P03AtanDown ^ 2)) = N3.frac (1825638320784550716541412932036534331165741996881076508849874383564336525162384499612755711950501797312150706633702329409983609921) (((1 * 2 ^ 468 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (1825638320784550716541412932036534331165741996881076508849874383564336525162384499612755711950501797312150706633702329409983609921 : Int) * ((1 * 2 ^ 468 : Nat) : Int) = (1825638320784550716541412932036534331165741996881076508849874383564336525162384499612755711950501797312150706633702329409983609921 : Int) * ((1 * 2 ^ 468 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G028082P03AtanP5 * (q11EdgeS002G028082P03AtanDown ^ 2)) = q11EdgeS002G028082P03AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G028082P03AtanDown ^ 2) 5 q11EdgeS002G028082P03AtanP5 q11EdgeS002G028082P03AtanP6 q11EdgeS002G028082P03AtanP5_exact hBridge19
def q11EdgeS002G028082P03AtanSeries : QI := ⟨((2022101400682389946323112698666835572459392724151894393126782014530417159137657385163713180995726587824581186212295850947771239517341169357712033246865272697 : Rat) / (45045 * 2 ^ 507)), ((2022101400700303424842889206820938767068389840579926809153536501972550779696071845202949785909906180132166021983767409366960602225444738335781549285625024647 : Rat) / (45045 * 2 ^ 507))⟩
def q11EdgeS002G028082P03AtanShifted : QI := ⟨((2022101400682389946323112698666835572459392724151894393126782014530417159137657385163713180995726587824581186212295850947771239517341169357712033246865272697 : Rat) / (45045 * 2 ^ 507)), ((2022101400700303424842889206820938767068389840579926809153536501972550779696071845202949785909906180132166021983767409366960602225444738335781549285625024647 : Rat) / (45045 * 2 ^ 507))⟩
def q11EdgeS002G028082P03AtanPositive : QI := ⟨((526894684061606076155138218628821778446222003197726043413979051135414107850272107508393589537543289752402883821363154439509063597927328944879746987285654141553129143851221 : Rat) / (859165191650390625 * 2 ^ 507)), ((526894684061947748644574262011676611846018171707398893192462968708562833870350201423032231408117681577418975217868826592693207517824030237932039591432035000341730016962347 : Rat) / (859165191650390625 * 2 ^ 507))⟩
def q11EdgeS002G028082P03AtanValue : QI := ⟨((804653996289 : Rat) / 549755813888), ((402326998145 : Rat) / 274877906944)⟩
private theorem root158SharedFracBridge_82505e1c0b4b8d53 : q11EdgeS002G028082P03AtanSeries.lo = N3.frac (2022101400682389946323112698666835572459392724151894393126782014530417159137657385163713180995726587824581186212295850947771239517341169357712033246865272697) (((45045 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS002G028082P03AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_e9f482e8da537ecf : q11EdgeS002G028082P03AtanSeries.hi = N3.frac (2022101400700303424842889206820938767068389840579926809153536501972550779696071845202949785909906180132166021983767409366960602225444738335781549285625024647) (((45045 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS002G028082P03AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G028082P03AtanSeries_exact : atser q11EdgeS002G028082P03AtanRatio = q11EdgeS002G028082P03AtanSeries := by
  refine q11Atser082_exact q11EdgeS002G028082P03AtanRatio q11EdgeS002G028082P03AtanDown q11EdgeS002G028082P03AtanUp q11EdgeS002G028082P03AtanH0 q11EdgeS002G028082P03AtanP6 q11EdgeS002G028082P03AtanSeries
    q11EdgeS002G028082P03AtanDown_exact q11EdgeS002G028082P03AtanUp_exact q11EdgeS002G028082P03AtanH0_exact q11EdgeS002G028082P03AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G028082P03AtanDown = N3.frac (59126825423) (549755813888) := rfl
  have hBridge5 : q11EdgeS002G028082P03AtanUp = N3.frac (118253650847) (1099511627776) := rfl
  have hBridge6 : q11EdgeS002G028082P03AtanH0 = N3.frac (8704330125805262301247019099645687279015715422834755570553358432564189981523233737622995580553562247607013443325780440357) (((3465 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_eadef7c6a4196080
  have hBridge7 : q11EdgeS002G028082P03AtanP6 = N3.frac (1825638320784550716541412932036534331165741996881076508849874383564336525162384499612755711950501797312150706633702329409983609921) (((1 * 2 ^ 468 : Nat) : Int)) := root158SharedFracBridge_8ce85b9ea2b38ac0
  have hInt8 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt9 : 0 < (549755813888 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 549755813887 rfl
  have hInt10 : (0 : Int) * 549755813888 ≤ (59126825423 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 59126825423 rfl
  have hBridge11 : (0 : Rat) ≤ q11EdgeS002G028082P03AtanDown := by simpa only [hBridge1, hBridge4] using N3.le hInt8 hInt9 hInt10
  have hInt12 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((3465 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt14 : (((3465 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt15 : (59126825423 : Int) * (8704330125805262301247019099645687279015715422834755570553358432564189981523233737622995580553562247607013443325780440357 : Int) * (((3465 * 2 ^ 429 : Nat) : Int) : Int) = (514659407772647371380555733503897192901214097079399220396985183548567779278929836822858646681691008715023383373937524612216402796011 : Int) * 549755813888 * ((3465 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS002G028082P03AtanDown * q11EdgeS002G028082P03AtanH0) = N3.frac (514659407772647371380555733503897192901214097079399220396985183548567779278929836822858646681691008715023383373937524612216402796011) (((3465 * 2 ^ 429 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hInt17 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt19 : (((1 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (59126825423 : Int) * (1825638320784550716541412932036534331165741996881076508849874383564336525162384499612755711950501797312150706633702329409983609921 : Int) * (((1 * 2 ^ 507 : Nat) : Int) : Int) = (107944198278567002612433680782278729256782895127846821231072837192488266212098755035004618084443394586923265467797005639172539497090297821583 : Int) * 549755813888 * ((1 * 2 ^ 468 : Nat) : Int) := rfl
  have hBridge21 : (q11EdgeS002G028082P03AtanDown * q11EdgeS002G028082P03AtanP6) = N3.frac (107944198278567002612433680782278729256782895127846821231072837192488266212098755035004618084443394586923265467797005639172539497090297821583) (((1 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt23 : (((1 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (((13 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt26 : (13 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (107944198278567002612433680782278729256782895127846821231072837192488266212098755035004618084443394586923265467797005639172539497090297821583 : Int) * 1 * (((13 * 2 ^ 507 : Nat) : Int) : Int) = (107944198278567002612433680782278729256782895127846821231072837192488266212098755035004618084443394586923265467797005639172539497090297821583 : Int) * ((1 * 2 ^ 507 : Nat) : Int) * (13 : Int) := rfl
  have hBridge28 : ((q11EdgeS002G028082P03AtanDown * q11EdgeS002G028082P03AtanP6) / (13 : Rat)) = N3.frac (107944198278567002612433680782278729256782895127846821231072837192488266212098755035004618084443394586923265467797005639172539497090297821583) (((13 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge21 hBridge22).trans (N3.div hInt23 hInt26 hInt24 hInt25 hInt27)
  have hInt29 : (((3465 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt30 : (((13 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt31 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt32 : ((514659407772647371380555733503897192901214097079399220396985183548567779278929836822858646681691008715023383373937524612216402796011 : Int) * ((13 * 2 ^ 507 : Nat) : Int) - (107944198278567002612433680782278729256782895127846821231072837192488266212098755035004618084443394586923265467797005639172539497090297821583 : Int) * ((3465 * 2 ^ 429 : Nat) : Int)) * (((45045 * 2 ^ 507 : Nat) : Int) : Int) = (2022101400682389946323112698666835572459392724151894393126782014530417159137657385163713180995726587824581186212295850947771239517341169357712033246865272697 : Int) * ((3465 * 2 ^ 429 : Nat) : Int) * ((13 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge33 : ((q11EdgeS002G028082P03AtanDown * q11EdgeS002G028082P03AtanH0) - ((q11EdgeS002G028082P03AtanDown * q11EdgeS002G028082P03AtanP6) / (13 : Rat))) = N3.frac (2022101400682389946323112698666835572459392724151894393126782014530417159137657385163713180995726587824581186212295850947771239517341169357712033246865272697) (((45045 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge28).trans (N3.sub hInt29 hInt30 hInt31 hInt32)
  have hInt34 : (((3465 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt35 : (((13 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt36 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt37 : ((514659407772647371380555733503897192901214097079399220396985183548567779278929836822858646681691008715023383373937524612216402796011 : Int) * ((13 * 2 ^ 507 : Nat) : Int) + (107944198278567002612433680782278729256782895127846821231072837192488266212098755035004618084443394586923265467797005639172539497090297821583 : Int) * ((3465 * 2 ^ 429 : Nat) : Int)) * (((45045 * 2 ^ 507 : Nat) : Int) : Int) = (2022101400683137999617183167994939737867213915745643898590017993001548493899401328848563025368119169827906378936783229177463072766420635056426869010768842887 : Int) * ((3465 * 2 ^ 429 : Nat) : Int) * ((13 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge38 : ((q11EdgeS002G028082P03AtanDown * q11EdgeS002G028082P03AtanH0) + ((q11EdgeS002G028082P03AtanDown * q11EdgeS002G028082P03AtanP6) / (13 : Rat))) = N3.frac (2022101400683137999617183167994939737867213915745643898590017993001548493899401328848563025368119169827906378936783229177463072766420635056426869010768842887) (((45045 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge28).trans (N3.add hInt34 hInt35 hInt36 hInt37)
  have hInt39 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((118253650847 : Int) * 549755813888 - (59126825423 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 549755813888 := rfl
  have hBridge43 : (q11EdgeS002G028082P03AtanUp - q11EdgeS002G028082P03AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt45 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt47 : ((2022101400683137999617183167994939737867213915745643898590017993001548493899401328848563025368119169827906378936783229177463072766420635056426869010768842887 : Int) * 1099511627776 + (1 : Int) * ((45045 * 2 ^ 507 : Nat) : Int)) * (((45045 * 2 ^ 507 : Nat) : Int) : Int) = (2022101400700303424842889206820938767068389840579926809153536501972550779696071845202949785909906180132166021983767409366960602225444738335781549285625024647 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) * 1099511627776 := rfl
  have hBridge48 : (((q11EdgeS002G028082P03AtanDown * q11EdgeS002G028082P03AtanH0) + ((q11EdgeS002G028082P03AtanDown * q11EdgeS002G028082P03AtanP6) / (13 : Rat))) + (q11EdgeS002G028082P03AtanUp - q11EdgeS002G028082P03AtanDown)) = N3.frac (2022101400700303424842889206820938767068389840579926809153536501972550779696071845202949785909906180132166021983767409366960602225444738335781549285625024647) (((45045 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge38 hBridge43).trans (N3.add hInt44 hInt45 hInt46 hInt47)
  have hInt49 : (2 : Nat) * 6 + 1 = 13 := rfl
  have hBridge50 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt49
  have hBridge51 : q11EdgeS002G028082P03AtanSeries.lo = N3.frac (2022101400682389946323112698666835572459392724151894393126782014530417159137657385163713180995726587824581186212295850947771239517341169357712033246865272697) (((45045 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_82505e1c0b4b8d53
  have hBridge52 : q11EdgeS002G028082P03AtanSeries.hi = N3.frac (2022101400700303424842889206820938767068389840579926809153536501972550779696071845202949785909906180132166021983767409366960602225444738335781549285625024647) (((45045 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_e9f482e8da537ecf
  have hInt53 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt54 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt55 : (2022101400682389946323112698666835572459392724151894393126782014530417159137657385163713180995726587824581186212295850947771239517341169357712033246865272697 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) = (2022101400682389946323112698666835572459392724151894393126782014530417159137657385163713180995726587824581186212295850947771239517341169357712033246865272697 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge56 : ((q11EdgeS002G028082P03AtanDown * q11EdgeS002G028082P03AtanH0) - ((q11EdgeS002G028082P03AtanDown * q11EdgeS002G028082P03AtanP6) / (13 : Rat))) = q11EdgeS002G028082P03AtanSeries.lo := by simpa only [hBridge33, hBridge51] using N3.eq hInt53 hInt54 hInt55
  have hInt57 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt58 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt59 : (2022101400700303424842889206820938767068389840579926809153536501972550779696071845202949785909906180132166021983767409366960602225444738335781549285625024647 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) = (2022101400700303424842889206820938767068389840579926809153536501972550779696071845202949785909906180132166021983767409366960602225444738335781549285625024647 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge60 : (((q11EdgeS002G028082P03AtanDown * q11EdgeS002G028082P03AtanH0) + ((q11EdgeS002G028082P03AtanDown * q11EdgeS002G028082P03AtanP6) / (13 : Rat))) + (q11EdgeS002G028082P03AtanUp - q11EdgeS002G028082P03AtanDown)) = q11EdgeS002G028082P03AtanSeries.hi := by simpa only [hBridge48, hBridge52] using N3.eq hInt57 hInt58 hInt59
  simp only [q11QIFields082, q11AtserFinish082, abs_of_nonneg hBridge11, nAtan, hBridge50]
  exact ⟨hBridge56, hBridge60⟩
private theorem root158SharedFracBridge_b15b2910d4506f2f : q11EdgeS002G028082P03AtanShifted.lo = N3.frac (2022101400682389946323112698666835572459392724151894393126782014530417159137657385163713180995726587824581186212295850947771239517341169357712033246865272697) (((45045 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS002G028082P03AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_fdebf7cdc649f171 : q11EdgeS002G028082P03AtanShifted.hi = N3.frac (2022101400700303424842889206820938767068389840579926809153536501972550779696071845202949785909906180132166021983767409366960602225444738335781549285625024647) (((45045 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS002G028082P03AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G028082P03AtanShifted_exact : atanS q11EdgeS002G028082P03AtanReduced = q11EdgeS002G028082P03AtanShifted := by
  refine q11AtanS082_exact q11EdgeS002G028082P03AtanReduced q11EdgeS002G028082P03AtanRatio q11EdgeS002G028082P03AtanIndex q11EdgeS002G028082P03AtanSeries q11EdgeS002G028082P03AtanShifted
    q11EdgeS002G028082P03AtanIndex_exact q11EdgeS002G028082P03AtanRatio_exact q11EdgeS002G028082P03AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G028082P03AtanSeries.lo = N3.frac (2022101400682389946323112698666835572459392724151894393126782014530417159137657385163713180995726587824581186212295850947771239517341169357712033246865272697) (((45045 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_82505e1c0b4b8d53
  have hBridge5 : q11EdgeS002G028082P03AtanSeries.hi = N3.frac (2022101400700303424842889206820938767068389840579926809153536501972550779696071845202949785909906180132166021983767409366960602225444738335781549285625024647) (((45045 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_e9f482e8da537ecf
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt8 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt9 : ((0 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) + (2022101400682389946323112698666835572459392724151894393126782014530417159137657385163713180995726587824581186212295850947771239517341169357712033246865272697 : Int) * 1) * (((45045 * 2 ^ 507 : Nat) : Int) : Int) = (2022101400682389946323112698666835572459392724151894393126782014530417159137657385163713180995726587824581186212295850947771239517341169357712033246865272697 : Int) * 1 * ((45045 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge10 : ((0 : Rat) + q11EdgeS002G028082P03AtanSeries.lo) = N3.frac (2022101400682389946323112698666835572459392724151894393126782014530417159137657385163713180995726587824581186212295850947771239517341169357712033246865272697) (((45045 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge4).trans (N3.add hInt6 hInt7 hInt8 hInt9)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt13 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt14 : ((0 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) + (2022101400700303424842889206820938767068389840579926809153536501972550779696071845202949785909906180132166021983767409366960602225444738335781549285625024647 : Int) * 1) * (((45045 * 2 ^ 507 : Nat) : Int) : Int) = (2022101400700303424842889206820938767068389840579926809153536501972550779696071845202949785909906180132166021983767409366960602225444738335781549285625024647 : Int) * 1 * ((45045 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge15 : ((0 : Rat) + q11EdgeS002G028082P03AtanSeries.hi) = N3.frac (2022101400700303424842889206820938767068389840579926809153536501972550779696071845202949785909906180132166021983767409366960602225444738335781549285625024647) (((45045 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge5).trans (N3.add hInt11 hInt12 hInt13 hInt14)
  have hBridge16 : q11EdgeS002G028082P03AtanShifted.lo = N3.frac (2022101400682389946323112698666835572459392724151894393126782014530417159137657385163713180995726587824581186212295850947771239517341169357712033246865272697) (((45045 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_b15b2910d4506f2f
  have hBridge17 : q11EdgeS002G028082P03AtanShifted.hi = N3.frac (2022101400700303424842889206820938767068389840579926809153536501972550779696071845202949785909906180132166021983767409366960602225444738335781549285625024647) (((45045 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_fdebf7cdc649f171
  have hInt18 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt19 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt20 : (2022101400682389946323112698666835572459392724151894393126782014530417159137657385163713180995726587824581186212295850947771239517341169357712033246865272697 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) = (2022101400682389946323112698666835572459392724151894393126782014530417159137657385163713180995726587824581186212295850947771239517341169357712033246865272697 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge21 : ((0 : Rat) + q11EdgeS002G028082P03AtanSeries.lo) = q11EdgeS002G028082P03AtanShifted.lo := by simpa only [hBridge10, hBridge16] using N3.eq hInt18 hInt19 hInt20
  have hInt22 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt23 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt24 : (2022101400700303424842889206820938767068389840579926809153536501972550779696071845202949785909906180132166021983767409366960602225444738335781549285625024647 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) = (2022101400700303424842889206820938767068389840579926809153536501972550779696071845202949785909906180132166021983767409366960602225444738335781549285625024647 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge25 : ((0 : Rat) + q11EdgeS002G028082P03AtanSeries.hi) = q11EdgeS002G028082P03AtanShifted.hi := by simpa only [hBridge15, hBridge17] using N3.eq hInt22 hInt23 hInt24
  simp only [q11QIFields082, q11EdgeS002G028082P03AtanIndex, atTab, add, pt]
  exact ⟨hBridge21, hBridge25⟩
private theorem root158SharedFracBridge_ac8772d35d56ce52 : q11EdgeS002G028082P03AtanPositive.lo = N3.frac (526894684061606076155138218628821778446222003197726043413979051135414107850272107508393589537543289752402883821363154439509063597927328944879746987285654141553129143851221) (((859165191650390625 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS002G028082P03AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_62be34443b357525 : q11EdgeS002G028082P03AtanPositive.hi = N3.frac (526894684061947748644574262011676611846018171707398893192462968708562833870350201423032231408117681577418975217868826592693207517824030237932039591432035000341730016962347) (((859165191650390625 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS002G028082P03AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G028082P03AtanPositive_exact : atanP q11EdgeS002G028082P03AtanMagnitude = q11EdgeS002G028082P03AtanPositive := by
  refine q11AtanP082_exact q11EdgeS002G028082P03AtanMagnitude q11EdgeS002G028082P03AtanReduced q11EdgeS002G028082P03AtanShifted q11EdgeS002G028082P03AtanPositive
    q11EdgeS002G028082P03AtanReduced_exact q11EdgeS002G028082P03AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G028082P03AtanMagnitude = N3.frac (34687629200048317839) (3730691598437500000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (3730691598437500000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 3730691598437499999 rfl
  have hInt7 : (1 : Int) * 3730691598437500000 < (34687629200048317839 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 30956937601610817838 rfl
  have hBridge8 : (1 : Rat) < q11EdgeS002G028082P03AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS002G028082P03AtanShifted.lo = N3.frac (2022101400682389946323112698666835572459392724151894393126782014530417159137657385163713180995726587824581186212295850947771239517341169357712033246865272697) (((45045 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_b15b2910d4506f2f
  have hBridge24 : q11EdgeS002G028082P03AtanShifted.hi = N3.frac (2022101400700303424842889206820938767068389840579926809153536501972550779696071845202949785909906180132166021983767409366960602225444738335781549285625024647) (((45045 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_fdebf7cdc649f171
  have hInt25 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt32 : (((859165191650390625 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt33 : ((157079632679489661923 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) - (2022101400700303424842889206820938767068389840579926809153536501972550779696071845202949785909906180132166021983767409366960602225444738335781549285625024647 : Int) * 100000000000000000000) * (((859165191650390625 * 2 ^ 507 : Nat) : Int) : Int) = (526894684061606076155138218628821778446222003197726043413979051135414107850272107508393589537543289752402883821363154439509063597927328944879746987285654141553129143851221 : Int) * 100000000000000000000 * ((45045 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS002G028082P03AtanShifted.hi) = N3.frac (526894684061606076155138218628821778446222003197726043413979051135414107850272107508393589537543289752402883821363154439509063597927328944879746987285654141553129143851221) (((859165191650390625 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt42 : (((859165191650390625 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt43 : ((314159265358979323847 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) - (2022101400682389946323112698666835572459392724151894393126782014530417159137657385163713180995726587824581186212295850947771239517341169357712033246865272697 : Int) * 200000000000000000000) * (((859165191650390625 * 2 ^ 507 : Nat) : Int) : Int) = (526894684061947748644574262011676611846018171707398893192462968708562833870350201423032231408117681577418975217868826592693207517824030237932039591432035000341730016962347 : Int) * 200000000000000000000 * ((45045 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS002G028082P03AtanShifted.lo) = N3.frac (526894684061947748644574262011676611846018171707398893192462968708562833870350201423032231408117681577418975217868826592693207517824030237932039591432035000341730016962347) (((859165191650390625 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS002G028082P03AtanPositive.lo = N3.frac (526894684061606076155138218628821778446222003197726043413979051135414107850272107508393589537543289752402883821363154439509063597927328944879746987285654141553129143851221) (((859165191650390625 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_ac8772d35d56ce52
  have hBridge46 : q11EdgeS002G028082P03AtanPositive.hi = N3.frac (526894684061947748644574262011676611846018171707398893192462968708562833870350201423032231408117681577418975217868826592693207517824030237932039591432035000341730016962347) (((859165191650390625 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_62be34443b357525
  have hInt47 : (((859165191650390625 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt48 : (((859165191650390625 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt49 : (526894684061606076155138218628821778446222003197726043413979051135414107850272107508393589537543289752402883821363154439509063597927328944879746987285654141553129143851221 : Int) * ((859165191650390625 * 2 ^ 507 : Nat) : Int) = (526894684061606076155138218628821778446222003197726043413979051135414107850272107508393589537543289752402883821363154439509063597927328944879746987285654141553129143851221 : Int) * ((859165191650390625 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS002G028082P03AtanShifted.hi) = q11EdgeS002G028082P03AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((859165191650390625 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt52 : (((859165191650390625 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt53 : (526894684061947748644574262011676611846018171707398893192462968708562833870350201423032231408117681577418975217868826592693207517824030237932039591432035000341730016962347 : Int) * ((859165191650390625 * 2 ^ 507 : Nat) : Int) = (526894684061947748644574262011676611846018171707398893192462968708562833870350201423032231408117681577418975217868826592693207517824030237932039591432035000341730016962347 : Int) * ((859165191650390625 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS002G028082P03AtanShifted.lo) = q11EdgeS002G028082P03AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS002G028082P03AtanValue_exact : atanI q11EdgeS002G028082P03AtanArgument = q11EdgeS002G028082P03AtanValue := by
  refine q11AtanI082_exact q11EdgeS002G028082P03AtanArgument q11EdgeS002G028082P03AtanMagnitude q11EdgeS002G028082P03AtanPositive q11EdgeS002G028082P03AtanValue
    q11EdgeS002G028082P03AtanMagnitude_exact q11EdgeS002G028082P03AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G028082P03AtanArgument = N3.frac (34687629200048317839) (3730691598437500000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (3730691598437500000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 3730691598437499999 rfl
  have hInt7 : (0 : Int) * 3730691598437500000 ≤ (34687629200048317839 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 34687629200048317839 rfl
  have hBridge8 : (0 : Rat) ≤ q11EdgeS002G028082P03AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS002G028082P03AtanPositive.lo = N3.frac (526894684061606076155138218628821778446222003197726043413979051135414107850272107508393589537543289752402883821363154439509063597927328944879746987285654141553129143851221) (((859165191650390625 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_ac8772d35d56ce52
  have hBridge10 : q11EdgeS002G028082P03AtanPositive.hi = N3.frac (526894684061947748644574262011676611846018171707398893192462968708562833870350201423032231408117681577418975217868826592693207517824030237932039591432035000341730016962347) (((859165191650390625 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_62be34443b357525
  have hInt11 : 0 < ((859165191650390625 * 2 ^ 507) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 859165191650390625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt12 : (1609307992578 : Int) * ((859165191650390625 * 2 ^ 507 : Nat) : Int) ≤ (526894684061606076155138218628821778446222003197726043413979051135414107850272107508393589537543289752402883821363154439509063597927328944879746987285654141553129143851221 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 8068576772308184083532259657484560411797797395799119319615978675263366232698300644195834629119438701037444884276720921426356076462693574311969064971345742201263275114496 rfl
  have hInt13 : (526894684061606076155138218628821778446222003197726043413979051135414107850272107508393589537543289752402883821363154439509063597927328944879746987285654141553129143851221 : Int) * 1099511627776 < ((1609307992578 : Int)+1) * ((859165191650390625 * 2 ^ 507 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 351916481657090523276682901215560370768862947145240561935937877955328300903650735793101287706867750651652229643374508079086806328589570903439943838503854257798736724885503 rfl
  have hBridge14 : (rdn q11EdgeS002G028082P03AtanPositive.lo) = N3.frac (1609307992578) 1099511627776 := root129_rdn_cert (1609307992578 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((859165191650390625 * 2 ^ 507) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 859165191650390625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt16 : ((1609307992580 : Int)-1) * ((859165191650390625 * 2 ^ 507 : Nat) : Int) < (526894684061947748644574262011676611846018171707398893192462968708562833870350201423032231408117681577418975217868826592693207517824030237932039591432035000341730016962347 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 23756393369011700850988540103617053909524114028332670354229418121382797820082382152057783917802258113488397921118394759588586168180669770193281187399487210190240871350271 rfl
  have hInt17 : (526894684061947748644574262011676611846018171707398893192462968708562833870350201423032231408117681577418975217868826592693207517824030237932039591432035000341730016962347 : Int) * 1099511627776 ≤ (1609307992580 : Int) * ((859165191650390625 * 2 ^ 507 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 336228665060387006509226620769427877271136630512707010901324438509208869316266654285239338418184931239201276606532834240924576236871594707558631716075712789809759128649728 rfl
  have hBridge18 : (rup q11EdgeS002G028082P03AtanPositive.hi) = N3.frac (1609307992580) 1099511627776 := root129_rup_cert (1609307992580 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS002G028082P03AtanValue.lo = N3.frac (804653996289) (549755813888) := rfl
  have hBridge20 : q11EdgeS002G028082P03AtanValue.hi = N3.frac (402326998145) (274877906944) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1609307992578 : Int) * 549755813888 = (804653996289 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn q11EdgeS002G028082P03AtanPositive.lo) = q11EdgeS002G028082P03AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1609307992580 : Int) * 274877906944 = (402326998145 : Int) * 1099511627776 := rfl
  have hBridge28 : (rup q11EdgeS002G028082P03AtanPositive.hi) = q11EdgeS002G028082P03AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS002G028082P03 : EV := ⟨⟨((-130607195805 : Rat) / 274877906944), ((-130607195803 : Rat) / 274877906944)⟩, ⟨((1260445981775 : Rat) / 2199023255552), ((630222990891 : Rat) / 1099511627776)⟩, ⟨((804653996289 : Rat) / 549755813888), ((402326998145 : Rat) / 274877906944)⟩⟩
theorem q11EdgeS002G028082P03AtU_exact : edge q11EdgeS002G028082P03U q11EdgeS002G028082Y = q11EdgeS002G028082P03 := by
  refine q11Edge082_exact q11EdgeS002G028082P03U q11EdgeS002G028082Y q11EdgeS002G028082P03LogArgument q11EdgeS002G028082P03AtanArgument q11EdgeS002G028082P03LogValue q11EdgeS002G028082P03AtanValue q11EdgeS002G028082P03
    q11EdgeS002G028082P03LogArgument_exact q11EdgeS002G028082P03AtanArgument_exact q11EdgeS002G028082P03LogValue_exact q11EdgeS002G028082P03AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G028082P03U = N3.frac (34687629200048317839) (19667136932342211250) := rfl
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
  have hInt17 : 0 < (19667136932342211250 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 19667136932342211249 rfl
  have hInt18 : (0 : Int) * 19667136932342211250 ≤ (34687629200048317839 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 34687629200048317839 rfl
  have hBridge19 : (0 : Rat) ≤ q11EdgeS002G028082P03U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt21 : 0 < (15733709545873769 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 15733709545873768 rfl
  have hInt22 : (0 : Int) * 15733709545873769 ≤ (2984553278750000 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2984553278750000 rfl
  have hBridge23 : (0 : Rat) ≤ q11EdgeS002G028082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS002G028082P03LogValue.lo = N3.frac (1260445981775) (1099511627776) := rfl
  have hBridge25 : q11EdgeS002G028082P03LogValue.hi = N3.frac (630222990891) (549755813888) := rfl
  have hInt26 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) * (1260445981775 : Int) * (2199023255552 : Int) = (1260445981775 : Int) * 2 * 1099511627776 := rfl
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS002G028082P03LogValue.lo) = N3.frac (1260445981775) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1 : Int) * (630222990891 : Int) * (1099511627776 : Int) = (630222990891 : Int) * 2 * 549755813888 := rfl
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS002G028082P03LogValue.hi) = N3.frac (630222990891) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS002G028082P03AtanValue.lo = N3.frac (804653996289) (549755813888) := rfl
  have hBridge37 : q11EdgeS002G028082P03AtanValue.hi = N3.frac (402326998145) (274877906944) := rfl
  have hInt38 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : ((1260445981775 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (-938577273777 : Int) * 2199023255552 * 1 := rfl
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G028082P03LogValue.lo) - (1 : Rat)) = N3.frac (-938577273777) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (19667136932342211250 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt44 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (43248491484346143743525519360000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (34687629200048317839 : Int) * (-938577273777 : Int) * (43248491484346143743525519360000 : Int) = (-32557020448368809514003416007903 : Int) * 19667136932342211250 * 2199023255552 := rfl
  have hBridge47 : (q11EdgeS002G028082P03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G028082P03LogValue.lo) - (1 : Rat))) = N3.frac (-32557020448368809514003416007903) (43248491484346143743525519360000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (15733709545873769 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt50 : (540606143554326796794068992 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (2984553278750000 : Int) * (804653996289 : Int) * (540606143554326796794068992 : Int) = (150095795180226580159921875 : Int) * 15733709545873769 * 549755813888 := rfl
  have hBridge52 : (q11EdgeS002G028082Y * q11EdgeS002G028082P03AtanValue.lo) = N3.frac (150095795180226580159921875) (540606143554326796794068992) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (43248491484346143743525519360000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (540606143554326796794068992 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt55 : (43248491484346143743525519360000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt56 : ((-32557020448368809514003416007903 : Int) * 540606143554326796794068992 + (150095795180226580159921875 : Int) * 43248491484346143743525519360000) * (43248491484346143743525519360000 : Int) = (-20549356833950683101209666007903 : Int) * 43248491484346143743525519360000 * 540606143554326796794068992 := rfl
  have hBridge57 : ((q11EdgeS002G028082P03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G028082P03LogValue.lo) - (1 : Rat))) + (q11EdgeS002G028082Y * q11EdgeS002G028082P03AtanValue.lo)) = N3.frac (-20549356833950683101209666007903) (43248491484346143743525519360000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt59 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt60 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt61 : ((630222990891 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (-469288636885 : Int) * 1099511627776 * 1 := rfl
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G028082P03LogValue.hi) - (1 : Rat)) = N3.frac (-469288636885) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (19667136932342211250 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt64 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt65 : (4324849148434614374352551936000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt66 : (34687629200048317839 : Int) * (-469288636885 : Int) * (4324849148434614374352551936000 : Int) = (-3255702044812599610960307778303 : Int) * 19667136932342211250 * 1099511627776 := rfl
  have hBridge67 : (q11EdgeS002G028082P03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G028082P03LogValue.hi) - (1 : Rat))) = N3.frac (-3255702044812599610960307778303) (4324849148434614374352551936000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (15733709545873769 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : (270303071777163398397034496 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt71 : (2984553278750000 : Int) * (402326998145 : Int) * (270303071777163398397034496 : Int) = (75047897590206557369921875 : Int) * 15733709545873769 * 274877906944 := rfl
  have hBridge72 : (q11EdgeS002G028082Y * q11EdgeS002G028082P03AtanValue.hi) = N3.frac (75047897590206557369921875) (270303071777163398397034496) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (4324849148434614374352551936000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (270303071777163398397034496 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (4324849148434614374352551936000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : ((-3255702044812599610960307778303 : Int) * 270303071777163398397034496 + (75047897590206557369921875 : Int) * 4324849148434614374352551936000) * (4324849148434614374352551936000 : Int) = (-2054935683369294693041557778303 : Int) * 4324849148434614374352551936000 * 270303071777163398397034496 := rfl
  have hBridge77 : ((q11EdgeS002G028082P03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G028082P03LogValue.hi) - (1 : Rat))) + (q11EdgeS002G028082Y * q11EdgeS002G028082P03AtanValue.hi)) = N3.frac (-2054935683369294693041557778303) (4324849148434614374352551936000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (43248491484346143743525519360000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt79 : (-522428783220 : Int) * 43248491484346143743525519360000 ≤ (-20549356833950683101209666007903 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 20502235711077205248629928886272 rfl
  have hInt80 : (-20549356833950683101209666007903 : Int) * 1099511627776 < ((-522428783220 : Int)+1) * 43248491484346143743525519360000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 22746255773268938494895590473727 rfl
  have hBridge81 : (rdn ((q11EdgeS002G028082P03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G028082P03LogValue.lo) - (1 : Rat))) + (q11EdgeS002G028082Y * q11EdgeS002G028082P03AtanValue.lo))) = N3.frac (-522428783220) 1099511627776 := root129_rdn_cert (-522428783220 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (4324849148434614374352551936000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt83 : ((-522428783212 : Int)-1) * 4324849148434614374352551936000 < (-2054935683369294693041557778303 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 114671200721529369181785423871 rfl
  have hInt84 : (-2054935683369294693041557778303 : Int) * 1099511627776 ≤ (-522428783212 : Int) * 4324849148434614374352551936000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 4210177947713085005170766512128 rfl
  have hBridge85 : (rup ((q11EdgeS002G028082P03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G028082P03LogValue.hi) - (1 : Rat))) + (q11EdgeS002G028082Y * q11EdgeS002G028082P03AtanValue.hi))) = N3.frac (-522428783212) 1099511627776 := root129_rup_cert (-522428783212 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS002G028082P03.g.lo = N3.frac (-130607195805) (274877906944) := rfl
  have hInt87 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (-522428783220 : Int) * 274877906944 = (-130607195805 : Int) * 1099511627776 := rfl
  have hBridge90 : (rdn ((q11EdgeS002G028082P03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G028082P03LogValue.lo) - (1 : Rat))) + (q11EdgeS002G028082Y * q11EdgeS002G028082P03AtanValue.lo))) = q11EdgeS002G028082P03.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS002G028082P03.g.hi = N3.frac (-130607195803) (274877906944) := rfl
  have hInt92 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (-522428783212 : Int) * 274877906944 = (-130607195803 : Int) * 1099511627776 := rfl
  have hBridge95 : (rup ((q11EdgeS002G028082P03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G028082P03LogValue.hi) - (1 : Rat))) + (q11EdgeS002G028082Y * q11EdgeS002G028082P03AtanValue.hi))) = q11EdgeS002G028082P03.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS002G028082P03.l.lo = N3.frac (1260445981775) (2199023255552) := rfl
  have hInt97 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (1260445981775 : Int) * 2199023255552 = (1260445981775 : Int) * 2199023255552 := rfl
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS002G028082P03LogValue.lo) = q11EdgeS002G028082P03.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS002G028082P03.l.hi = N3.frac (630222990891) (1099511627776) := rfl
  have hInt102 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (630222990891 : Int) * 1099511627776 = (630222990891 : Int) * 1099511627776 := rfl
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS002G028082P03LogValue.hi) = q11EdgeS002G028082P03.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS002G028082P03.a.lo = N3.frac (804653996289) (549755813888) := rfl
  have hInt107 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (804653996289 : Int) * 549755813888 = (804653996289 : Int) * 549755813888 := rfl
  have hBridge110 : q11EdgeS002G028082P03AtanValue.lo = q11EdgeS002G028082P03.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS002G028082P03.a.hi = N3.frac (402326998145) (274877906944) := rfl
  have hInt112 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt113 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt114 : (402326998145 : Int) * 274877906944 = (402326998145 : Int) * 274877906944 := rfl
  have hBridge115 : q11EdgeS002G028082P03AtanValue.hi = q11EdgeS002G028082P03.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS002G028082P03_exact : edge (q11EdgeS002G028082X - pinnedEdge 3) q11EdgeS002G028082Y = q11EdgeS002G028082P03 := by
  rw [q11EdgeS002G028082P03U_exact]
  exact q11EdgeS002G028082P03AtU_exact

end Li2Lean.P0.Q11Data
end
