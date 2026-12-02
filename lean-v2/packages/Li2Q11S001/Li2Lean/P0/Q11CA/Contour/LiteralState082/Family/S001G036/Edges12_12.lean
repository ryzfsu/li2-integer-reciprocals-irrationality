/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
import N3IntBridge
public import Li2Lean.P0.Q11CA.Contour.LiteralState082.S001G036.Coordinates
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
def q11EdgeS001G036082F03U : Rat := ((115585136152855626981 : Rat) / 19598645412518845000)
def q11EdgeS001G036082F03LogArgument : Rat := ((13366826595622416542896667156754615174361 : Rat) / 384106902005645968101847480134025000000)
def q11EdgeS001G036082F03AtanArgument : Rat := ((115585136152855626981 : Rat) / 2627336321875000000)
theorem q11EdgeS001G036082F03U_exact : q11EdgeS001G036082X + frequencyEdge 3 = q11EdgeS001G036082F03U := by
  have hBridge1 : q11EdgeS001G036082X = N3.frac (46989877209039669481) (19598645412518845000) := rfl
  have hBridge2 : frequencyEdge 3 = N3.frac (7) (2) := by simp only [frequencyEdge, frequencyEdge2Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (19598645412518845000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (19598645412518845000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((46989877209039669481 : Int) * 2 + (7 : Int) * 19598645412518845000) * (19598645412518845000 : Int) = (115585136152855626981 : Int) * 19598645412518845000 * 2 := rfl
  have hBridge7 : (q11EdgeS001G036082X + frequencyEdge 3) = N3.frac (115585136152855626981) (19598645412518845000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge2).trans (N3.add hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS001G036082F03U = N3.frac (115585136152855626981) (19598645412518845000) := rfl
  have hInt9 : (19598645412518845000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (19598645412518845000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (115585136152855626981 : Int) * 19598645412518845000 = (115585136152855626981 : Int) * 19598645412518845000 := rfl
  have hBridge12 : (q11EdgeS001G036082X + frequencyEdge 3) = q11EdgeS001G036082F03U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS001G036082F03LogArgument_exact : q11EdgeS001G036082F03U ^ 2 + q11EdgeS001G036082Y ^ 2 = q11EdgeS001G036082F03LogArgument := by
  have hBridge1 : q11EdgeS001G036082F03U = N3.frac (115585136152855626981) (19598645412518845000) := rfl
  have hInt2 : (19598645412518845000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (19598645412518845000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (384106902005645968101847480134025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (115585136152855626981 : Int) * (115585136152855626981 : Int) * (384106902005645968101847480134025000000 : Int) = (13359923699474172889293151531754615174361 : Int) * 19598645412518845000 * 19598645412518845000 := rfl
  have hBridge6 : (q11EdgeS001G036082F03U * q11EdgeS001G036082F03U) = N3.frac (13359923699474172889293151531754615174361) (384106902005645968101847480134025000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G036082F03U ^ 2) = (q11EdgeS001G036082F03U * q11EdgeS001G036082F03U) := pow_two q11EdgeS001G036082F03U
  have hBridge8 : (q11EdgeS001G036082F03U ^ 2) = N3.frac (13359923699474172889293151531754615174361) (384106902005645968101847480134025000000) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G036082Y = N3.frac (525467264375000) (3919729082503769) := rfl
  have hInt10 : (3919729082503769 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (3919729082503769 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (15364276080225838724073899205361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (525467264375000 : Int) * (525467264375000 : Int) * (15364276080225838724073899205361 : Int) = (276115845929746144140625000000 : Int) * 3919729082503769 * 3919729082503769 := rfl
  have hBridge14 : (q11EdgeS001G036082Y * q11EdgeS001G036082Y) = N3.frac (276115845929746144140625000000) (15364276080225838724073899205361) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge9).trans (N3.mul hInt10 hInt11 hInt12 hInt13)
  have hBridge15 : (q11EdgeS001G036082Y ^ 2) = (q11EdgeS001G036082Y * q11EdgeS001G036082Y) := pow_two q11EdgeS001G036082Y
  have hBridge16 : (q11EdgeS001G036082Y ^ 2) = N3.frac (276115845929746144140625000000) (15364276080225838724073899205361) := hBridge15.trans hBridge14
  have hInt17 : (384106902005645968101847480134025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (15364276080225838724073899205361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (384106902005645968101847480134025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : ((13359923699474172889293151531754615174361 : Int) * 15364276080225838724073899205361 + (276115845929746144140625000000 : Int) * 384106902005645968101847480134025000000) * (384106902005645968101847480134025000000 : Int) = (13366826595622416542896667156754615174361 : Int) * 384106902005645968101847480134025000000 * 15364276080225838724073899205361 := rfl
  have hBridge21 : ((q11EdgeS001G036082F03U ^ 2) + (q11EdgeS001G036082Y ^ 2)) = N3.frac (13366826595622416542896667156754615174361) (384106902005645968101847480134025000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS001G036082F03LogArgument = N3.frac (13366826595622416542896667156754615174361) (384106902005645968101847480134025000000) := rfl
  have hInt23 : (384106902005645968101847480134025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (384106902005645968101847480134025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (13366826595622416542896667156754615174361 : Int) * 384106902005645968101847480134025000000 = (13366826595622416542896667156754615174361 : Int) * 384106902005645968101847480134025000000 := rfl
  have hBridge26 : ((q11EdgeS001G036082F03U ^ 2) + (q11EdgeS001G036082Y ^ 2)) = q11EdgeS001G036082F03LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS001G036082F03AtanArgument_exact : q11EdgeS001G036082F03U / q11EdgeS001G036082Y = q11EdgeS001G036082F03AtanArgument := by
  have hBridge1 : q11EdgeS001G036082F03U = N3.frac (115585136152855626981) (19598645412518845000) := rfl
  have hBridge2 : q11EdgeS001G036082Y = N3.frac (525467264375000) (3919729082503769) := rfl
  have hInt3 : (19598645412518845000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3919729082503769 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2627336321875000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (525467264375000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (115585136152855626981 : Int) * 3919729082503769 * (2627336321875000000 : Int) = (115585136152855626981 : Int) * 19598645412518845000 * (525467264375000 : Int) := rfl
  have hBridge8 : (q11EdgeS001G036082F03U / q11EdgeS001G036082Y) = N3.frac (115585136152855626981) (2627336321875000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS001G036082F03AtanArgument = N3.frac (115585136152855626981) (2627336321875000000) := rfl
  have hInt10 : (2627336321875000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (2627336321875000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (115585136152855626981 : Int) * 2627336321875000000 = (115585136152855626981 : Int) * 2627336321875000000 := rfl
  have hBridge13 : (q11EdgeS001G036082F03U / q11EdgeS001G036082Y) = q11EdgeS001G036082F03AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS001G036082F03LogK : Int := 5
def q11EdgeS001G036082F03LogDown : Rat := ((149463815359 : Rat) / 137438953472)
def q11EdgeS001G036082F03LogUp : Rat := ((1195710522873 : Rat) / 1099511627776)
def q11EdgeS001G036082F03LogY : Rat := ((12024861887 : Rat) / 286902768831)
theorem q11EdgeS001G036082F03LogK_exact : logRed q11EdgeS001G036082F03LogArgument = q11EdgeS001G036082F03LogK := by
  have hBridge1 : q11EdgeS001G036082F03LogArgument = N3.frac (13366826595622416542896667156754615174361) (384106902005645968101847480134025000000) := rfl
  have hInt2 : (384106902005645968101847480134025000000 : Nat) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.natNe0 _ rfl
  have hInt3 : (-53940451301980275142512937244786060759 : Int) * 13366826595622416542896667156754615174361 + (1877114561801307122105763009675526045005 : Int) * 384106902005645968101847480134025000000 = 1 := rfl
  have hBridge4 : q11EdgeS001G036082F03LogArgument.num = (13366826595622416542896667156754615174361 : Int) ∧ q11EdgeS001G036082F03LogArgument.den = (384106902005645968101847480134025000000 : Nat) := N3.canonical hInt2 (-53940451301980275142512937244786060759) (1877114561801307122105763009675526045005) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 133 ≤ 13366826595622416542896667156754615174361 := Nat.le_of_ble_eq_true rfl
  have hInt6 : (13366826595622416542896667156754615174361 : Nat) < 2 ^ (133 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge7 : Nat.log2 13366826595622416542896667156754615174361 = 133 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 128 ≤ 384106902005645968101847480134025000000 := Nat.le_of_ble_eq_true rfl
  have hInt9 : (384106902005645968101847480134025000000 : Nat) < 2 ^ (128 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge10 : Nat.log2 384106902005645968101847480134025000000 = 128 := N3.log2 hInt8 hInt9
  have hBridge11 : (32 : Rat) = N3.frac (32) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (32 : Int)
  have hInt12 : 0 ≤ (5 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 5 rfl
  have hInt13 : ((2 : Int) ^ 5) = 32 := rfl
  have hBridge14 : pow2z (5 : Int) = (32 : Rat) := by rw [root129_pow2z_nonneg _ hInt12]; exact_mod_cast hInt13
  have hBridge15 : pow2z (5 : Int) = (32 : Rat) := hBridge14
  have hBridge16 : pow2z (5 : Int) = N3.frac (32) (1) := hBridge15.trans hBridge11
  have hInt17 : (384106902005645968101847480134025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (12291420864180670979259119364288800000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (32 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (13366826595622416542896667156754615174361 : Int) * 1 * (12291420864180670979259119364288800000000 : Int) = (13366826595622416542896667156754615174361 : Int) * 384106902005645968101847480134025000000 * (32 : Int) := rfl
  have hBridge22 : (q11EdgeS001G036082F03LogArgument / pow2z (5 : Int)) = N3.frac (13366826595622416542896667156754615174361) (12291420864180670979259119364288800000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt39 : 0 < (12291420864180670979259119364288800000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 12291420864180670979259119364288799999999 rfl
  have hInt40 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt41 : (13366826595622416542896667156754615174361 : Int) * 3 ≤ (4 : Int) * 12291420864180670979259119364288800000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 9065203669855434288346475986891354476917 rfl
  have hBridge42 : (q11EdgeS001G036082F03LogArgument / pow2z (5 : Int)) ≤ ((4 : Rat) / (3 : Rat)) := by simpa only [hBridge22, hBridge30] using N3.le hInt39 hInt40 hInt41
  have hInt43 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt44 : 0 < (12291420864180670979259119364288800000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 12291420864180670979259119364288799999999 rfl
  have hInt45 : (2 : Int) * 12291420864180670979259119364288800000000 ≤ (13366826595622416542896667156754615174361 : Int) * 3 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 15517638058505907670171762741686245523083 rfl
  have hBridge46 : ((2 : Rat) / (3 : Rat)) ≤ (q11EdgeS001G036082F03LogArgument / pow2z (5 : Int)) := by simpa only [hBridge38, hBridge22] using N3.le hInt43 hInt44 hInt45
  have hInt47 : (133 : Int) - 128 = 5 := rfl
  have he : (Nat.log2 q11EdgeS001G036082F03LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS001G036082F03LogArgument.den : Int) = 5 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 13366826595622416542896667156754615174361 : Int) - (Nat.log2 384106902005645968101847480134025000000 : Int)) = 5
    rw [hBridge7, hBridge10]
    exact hInt47
  exact root129_logRed_middle q11EdgeS001G036082F03LogArgument (5) he hBridge42 hBridge46
theorem q11EdgeS001G036082F03LogDown_exact : rdn (q11EdgeS001G036082F03LogArgument / pow2z q11EdgeS001G036082F03LogK) = q11EdgeS001G036082F03LogDown := by
  have hBridge1 : (32 : Rat) = N3.frac (32) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (32 : Int)
  have hInt2 : 0 ≤ (5 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 5 rfl
  have hInt3 : ((2 : Int) ^ 5) = 32 := rfl
  have hBridge4 : pow2z (5 : Int) = (32 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (5 : Int) = (32 : Rat) := hBridge4
  have hBridge6 : pow2z (5 : Int) = N3.frac (32) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS001G036082F03LogK = pow2z (5 : Int) := by simp only [q11EdgeS001G036082F03LogK]
  have hBridge8 : pow2z q11EdgeS001G036082F03LogK = N3.frac (32) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G036082F03LogArgument = N3.frac (13366826595622416542896667156754615174361) (384106902005645968101847480134025000000) := rfl
  have hInt10 : (384106902005645968101847480134025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (12291420864180670979259119364288800000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (32 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (13366826595622416542896667156754615174361 : Int) * 1 * (12291420864180670979259119364288800000000 : Int) = (13366826595622416542896667156754615174361 : Int) * 384106902005645968101847480134025000000 * (32 : Int) := rfl
  have hBridge15 : (q11EdgeS001G036082F03LogArgument / pow2z q11EdgeS001G036082F03LogK) = N3.frac (13366826595622416542896667156754615174361) (12291420864180670979259119364288800000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (12291420864180670979259119364288800000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : (1195710522872 : Int) * 12291420864180670979259119364288800000000 ≤ (13366826595622416542896667156754615174361 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3051536469307153440523391348699570651136 rfl
  have hInt18 : (13366826595622416542896667156754615174361 : Int) * 1099511627776 < ((1195710522872 : Int)+1) * 12291420864180670979259119364288800000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 9239884394873517538735728015589229348863 rfl
  have hBridge19 : (rdn (q11EdgeS001G036082F03LogArgument / pow2z q11EdgeS001G036082F03LogK)) = N3.frac (1195710522872) 1099511627776 := root129_rdn_cert (1195710522872 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS001G036082F03LogDown = N3.frac (149463815359) (137438953472) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1195710522872 : Int) * 137438953472 = (149463815359 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn (q11EdgeS001G036082F03LogArgument / pow2z q11EdgeS001G036082F03LogK)) = q11EdgeS001G036082F03LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS001G036082F03LogUp_exact : rup (q11EdgeS001G036082F03LogArgument / pow2z q11EdgeS001G036082F03LogK) = q11EdgeS001G036082F03LogUp := by
  have hBridge1 : (32 : Rat) = N3.frac (32) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (32 : Int)
  have hInt2 : 0 ≤ (5 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 5 rfl
  have hInt3 : ((2 : Int) ^ 5) = 32 := rfl
  have hBridge4 : pow2z (5 : Int) = (32 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (5 : Int) = (32 : Rat) := hBridge4
  have hBridge6 : pow2z (5 : Int) = N3.frac (32) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS001G036082F03LogK = pow2z (5 : Int) := by simp only [q11EdgeS001G036082F03LogK]
  have hBridge8 : pow2z q11EdgeS001G036082F03LogK = N3.frac (32) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G036082F03LogArgument = N3.frac (13366826595622416542896667156754615174361) (384106902005645968101847480134025000000) := rfl
  have hInt10 : (384106902005645968101847480134025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (12291420864180670979259119364288800000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (32 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (13366826595622416542896667156754615174361 : Int) * 1 * (12291420864180670979259119364288800000000 : Int) = (13366826595622416542896667156754615174361 : Int) * 384106902005645968101847480134025000000 * (32 : Int) := rfl
  have hBridge15 : (q11EdgeS001G036082F03LogArgument / pow2z q11EdgeS001G036082F03LogK) = N3.frac (13366826595622416542896667156754615174361) (12291420864180670979259119364288800000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (12291420864180670979259119364288800000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : ((1195710522873 : Int)-1) * 12291420864180670979259119364288800000000 < (13366826595622416542896667156754615174361 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 3051536469307153440523391348699570651135 rfl
  have hInt18 : (13366826595622416542896667156754615174361 : Int) * 1099511627776 ≤ (1195710522873 : Int) * 12291420864180670979259119364288800000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 9239884394873517538735728015589229348864 rfl
  have hBridge19 : (rup (q11EdgeS001G036082F03LogArgument / pow2z q11EdgeS001G036082F03LogK)) = N3.frac (1195710522873) 1099511627776 := root129_rup_cert (1195710522873 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS001G036082F03LogUp = N3.frac (1195710522873) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1195710522873 : Int) * 1099511627776 = (1195710522873 : Int) * 1099511627776 := rfl
  have hBridge24 : (rup (q11EdgeS001G036082F03LogArgument / pow2z q11EdgeS001G036082F03LogK)) = q11EdgeS001G036082F03LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS001G036082F03LogY_exact : logCoordinate q11EdgeS001G036082F03LogDown = q11EdgeS001G036082F03LogY := by
  have hBridge1 : q11EdgeS001G036082F03LogDown = N3.frac (149463815359) (137438953472) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((149463815359 : Int) * 1 - (1 : Int) * 137438953472) * (137438953472 : Int) = (12024861887 : Int) * 137438953472 * 1 := rfl
  have hBridge7 : (q11EdgeS001G036082F03LogDown - (1 : Rat)) = N3.frac (12024861887) (137438953472) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : ((149463815359 : Int) * 1 + (1 : Int) * 137438953472) * (137438953472 : Int) = (286902768831 : Int) * 137438953472 * 1 := rfl
  have hBridge13 : (q11EdgeS001G036082F03LogDown + (1 : Rat)) = N3.frac (286902768831) (137438953472) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (286902768831 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (286902768831 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (12024861887 : Int) * 137438953472 * (286902768831 : Int) = (12024861887 : Int) * 137438953472 * (286902768831 : Int) := rfl
  have hBridge19 : ((q11EdgeS001G036082F03LogDown - (1 : Rat)) / (q11EdgeS001G036082F03LogDown + (1 : Rat))) = N3.frac (12024861887) (286902768831) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS001G036082F03LogDown = ((q11EdgeS001G036082F03LogDown - (1 : Rat)) / (q11EdgeS001G036082F03LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS001G036082F03LogDown = N3.frac (12024861887) (286902768831) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS001G036082F03LogY = N3.frac (12024861887) (286902768831) := rfl
  have hInt23 : (286902768831 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (286902768831 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (12024861887 : Int) * 286902768831 = (12024861887 : Int) * 286902768831 := rfl
  have hBridge26 : logCoordinate q11EdgeS001G036082F03LogDown = q11EdgeS001G036082F03LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS001G036082F03LogH0 : Rat := ((69317569783535675621197137292020020633460672655949392688785293632939217430145432803724414640310096584839353426784732 : Rat) / 69276961337417539824163738391399728734731789639236474168703644742504384346449338174445058905212398219268895211194685)
def q11EdgeS001G036082F03LogH1 : Rat := ((280838197966944563488255459346471240802917889429256239699629540054860548295628352110313586463 : Rat) / 841626402309695436749837822235654469761640622775829224559467041193608727773239541367489617085)
def q11EdgeS001G036082F03LogH2 : Rat := ((2047506120434560821914629554257055485387919213978792514698125919656672 : Rat) / 10224683464604831269710449651128602533833636157835418742785227215335485)
def q11EdgeS001G036082F03LogH3 : Rat := ((3553907926569594396723878495238706931005739035 : Rat) / 24843363198792348431882657645352616116619237977)
def q11EdgeS001G036082F03LogH4 : Rat := ((33583206004535159369596 : Rat) / 301815062130612158724057)
def q11EdgeS001G036082F03LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS001G036082F03LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS001G036082F03LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS001G036082F03LogP1 : Rat := ((144597303401425200769 : Rat) / 82313198762894225106561)
def q11EdgeS001G036082F03LogP2 : Rat := ((20908380150963811936004043826431958191361 : Rat) / 6775462690579731390513452085096168031805246721)
def q11EdgeS001G036082F03LogP3 : Rat := ((3023295388321250756400616069659843140100882305267903546356609 : Rat) / 557710007160263523802388162788832865481834699518295567788285120836481)
def q11EdgeS001G036082F03LogP4 : Rat := ((437160360537217515203088973968583863020128951314205619573508865053455866295032321 : Rat) / 45906894671437932913627517576490243805180397605954321339607293156015021514903974983681251841)
def q11EdgeS001G036082F03LogP5 : Rat := ((63212209287676469319629128641917734506341072983721297147347809372364501403675124959194432644769054849 : Rat) / 3778743345677320354045294821349076112803552162140171318292926076863875509806327536787912303920676266505576102428801)
def q11EdgeS001G036082F03LogP6 : Rat := ((9140315005044542404538190136010548955189310434961866797249290414317230989084897213506369364244550445957937747398197978881 : Rat) / 311040452086701190989033534832912871067306661226629429116026307350388362126008413415345293953704216933959758653046300091639451625140463361)
theorem q11EdgeS001G036082F03LogH6_exact : hsum (q11EdgeS001G036082F03LogY ^ 2) 6 0 = q11EdgeS001G036082F03LogH6 := by
  have hBridge1 : q11EdgeS001G036082F03LogY = N3.frac (12024861887) (286902768831) := rfl
  have hInt2 : (286902768831 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (286902768831 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (82313198762894225106561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (12024861887 : Int) * (12024861887 : Int) * (82313198762894225106561 : Int) = (144597303401425200769 : Int) * 286902768831 * 286902768831 := rfl
  have hBridge6 : (q11EdgeS001G036082F03LogY * q11EdgeS001G036082F03LogY) = N3.frac (144597303401425200769) (82313198762894225106561) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G036082F03LogY ^ 2) = (q11EdgeS001G036082F03LogY * q11EdgeS001G036082F03LogY) := pow_two q11EdgeS001G036082F03LogY
  have hBridge8 : (q11EdgeS001G036082F03LogY ^ 2) = N3.frac (144597303401425200769) (82313198762894225106561) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G036082F03LogH6 = N3.frac (0) (1) := rfl
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge14 : (0 : Rat) = q11EdgeS001G036082F03LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS001G036082F03LogH5_exact : hsum (q11EdgeS001G036082F03LogY ^ 2) 5 1 = q11EdgeS001G036082F03LogH5 := by
  have hBridge1 : q11EdgeS001G036082F03LogY = N3.frac (12024861887) (286902768831) := rfl
  have hInt2 : (286902768831 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (286902768831 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (82313198762894225106561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (12024861887 : Int) * (12024861887 : Int) * (82313198762894225106561 : Int) = (144597303401425200769 : Int) * 286902768831 * 286902768831 := rfl
  have hBridge6 : (q11EdgeS001G036082F03LogY * q11EdgeS001G036082F03LogY) = N3.frac (144597303401425200769) (82313198762894225106561) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G036082F03LogY ^ 2) = (q11EdgeS001G036082F03LogY * q11EdgeS001G036082F03LogY) := pow_two q11EdgeS001G036082F03LogY
  have hBridge8 : (q11EdgeS001G036082F03LogY ^ 2) = N3.frac (144597303401425200769) (82313198762894225106561) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G036082F03LogH5 = N3.frac (1) (11) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G036082F03LogH6 = N3.frac (0) (1) := rfl
  have hInt19 : (82313198762894225106561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (144597303401425200769 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 82313198762894225106561 * 1 := rfl
  have hBridge23 : ((q11EdgeS001G036082F03LogY ^ 2) * q11EdgeS001G036082F03LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS001G036082F03LogY ^ 2) * q11EdgeS001G036082F03LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS001G036082F03LogY ^ 2) * q11EdgeS001G036082F03LogH6)) = q11EdgeS001G036082F03LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G036082F03LogY ^ 2) 5 0 q11EdgeS001G036082F03LogH6 q11EdgeS001G036082F03LogH5 q11EdgeS001G036082F03LogH6_exact hBridge32
theorem q11EdgeS001G036082F03LogH4_exact : hsum (q11EdgeS001G036082F03LogY ^ 2) 4 2 = q11EdgeS001G036082F03LogH4 := by
  have hBridge1 : q11EdgeS001G036082F03LogY = N3.frac (12024861887) (286902768831) := rfl
  have hInt2 : (286902768831 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (286902768831 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (82313198762894225106561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (12024861887 : Int) * (12024861887 : Int) * (82313198762894225106561 : Int) = (144597303401425200769 : Int) * 286902768831 * 286902768831 := rfl
  have hBridge6 : (q11EdgeS001G036082F03LogY * q11EdgeS001G036082F03LogY) = N3.frac (144597303401425200769) (82313198762894225106561) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G036082F03LogY ^ 2) = (q11EdgeS001G036082F03LogY * q11EdgeS001G036082F03LogY) := pow_two q11EdgeS001G036082F03LogY
  have hBridge8 : (q11EdgeS001G036082F03LogY ^ 2) = N3.frac (144597303401425200769) (82313198762894225106561) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G036082F03LogH4 = N3.frac (33583206004535159369596) (301815062130612158724057) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G036082F03LogH5 = N3.frac (1) (11) := rfl
  have hInt19 : (82313198762894225106561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (905445186391836476172171 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (144597303401425200769 : Int) * (1 : Int) * (905445186391836476172171 : Int) = (144597303401425200769 : Int) * 82313198762894225106561 * 11 := rfl
  have hBridge23 : ((q11EdgeS001G036082F03LogY ^ 2) * q11EdgeS001G036082F03LogH5) = N3.frac (144597303401425200769) (905445186391836476172171) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (905445186391836476172171 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (301815062130612158724057 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 905445186391836476172171 + (144597303401425200769 : Int) * 9) * (301815062130612158724057 : Int) = (33583206004535159369596 : Int) * 9 * 905445186391836476172171 := rfl
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS001G036082F03LogY ^ 2) * q11EdgeS001G036082F03LogH5)) = N3.frac (33583206004535159369596) (301815062130612158724057) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (301815062130612158724057 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (301815062130612158724057 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (33583206004535159369596 : Int) * 301815062130612158724057 = (33583206004535159369596 : Int) * 301815062130612158724057 := rfl
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS001G036082F03LogY ^ 2) * q11EdgeS001G036082F03LogH5)) = q11EdgeS001G036082F03LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G036082F03LogY ^ 2) 4 1 q11EdgeS001G036082F03LogH5 q11EdgeS001G036082F03LogH4 q11EdgeS001G036082F03LogH5_exact hBridge32
theorem q11EdgeS001G036082F03LogH3_exact : hsum (q11EdgeS001G036082F03LogY ^ 2) 3 3 = q11EdgeS001G036082F03LogH3 := by
  have hBridge1 : q11EdgeS001G036082F03LogY = N3.frac (12024861887) (286902768831) := rfl
  have hInt2 : (286902768831 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (286902768831 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (82313198762894225106561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (12024861887 : Int) * (12024861887 : Int) * (82313198762894225106561 : Int) = (144597303401425200769 : Int) * 286902768831 * 286902768831 := rfl
  have hBridge6 : (q11EdgeS001G036082F03LogY * q11EdgeS001G036082F03LogY) = N3.frac (144597303401425200769) (82313198762894225106561) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G036082F03LogY ^ 2) = (q11EdgeS001G036082F03LogY * q11EdgeS001G036082F03LogY) := pow_two q11EdgeS001G036082F03LogY
  have hBridge8 : (q11EdgeS001G036082F03LogY ^ 2) = N3.frac (144597303401425200769) (82313198762894225106561) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G036082F03LogH3 = N3.frac (3553907926569594396723878495238706931005739035) (24843363198792348431882657645352616116619237977) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G036082F03LogH4 = N3.frac (33583206004535159369596) (301815062130612158724057) := rfl
  have hInt19 : (82313198762894225106561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (301815062130612158724057 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (24843363198792348431882657645352616116619237977 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (144597303401425200769 : Int) * (33583206004535159369596 : Int) * (24843363198792348431882657645352616116619237977 : Int) = (4856041027830335026355974474047485774419324 : Int) * 82313198762894225106561 * 301815062130612158724057 := rfl
  have hBridge23 : ((q11EdgeS001G036082F03LogY ^ 2) * q11EdgeS001G036082F03LogH4) = N3.frac (4856041027830335026355974474047485774419324) (24843363198792348431882657645352616116619237977) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (24843363198792348431882657645352616116619237977 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (24843363198792348431882657645352616116619237977 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 24843363198792348431882657645352616116619237977 + (4856041027830335026355974474047485774419324 : Int) * 7) * (24843363198792348431882657645352616116619237977 : Int) = (3553907926569594396723878495238706931005739035 : Int) * 7 * 24843363198792348431882657645352616116619237977 := rfl
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS001G036082F03LogY ^ 2) * q11EdgeS001G036082F03LogH4)) = N3.frac (3553907926569594396723878495238706931005739035) (24843363198792348431882657645352616116619237977) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (24843363198792348431882657645352616116619237977 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (24843363198792348431882657645352616116619237977 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (3553907926569594396723878495238706931005739035 : Int) * 24843363198792348431882657645352616116619237977 = (3553907926569594396723878495238706931005739035 : Int) * 24843363198792348431882657645352616116619237977 := rfl
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS001G036082F03LogY ^ 2) * q11EdgeS001G036082F03LogH4)) = q11EdgeS001G036082F03LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G036082F03LogY ^ 2) 3 2 q11EdgeS001G036082F03LogH4 q11EdgeS001G036082F03LogH3 q11EdgeS001G036082F03LogH4_exact hBridge32
theorem q11EdgeS001G036082F03LogH2_exact : hsum (q11EdgeS001G036082F03LogY ^ 2) 2 4 = q11EdgeS001G036082F03LogH2 := by
  have hBridge1 : q11EdgeS001G036082F03LogY = N3.frac (12024861887) (286902768831) := rfl
  have hInt2 : (286902768831 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (286902768831 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (82313198762894225106561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (12024861887 : Int) * (12024861887 : Int) * (82313198762894225106561 : Int) = (144597303401425200769 : Int) * 286902768831 * 286902768831 := rfl
  have hBridge6 : (q11EdgeS001G036082F03LogY * q11EdgeS001G036082F03LogY) = N3.frac (144597303401425200769) (82313198762894225106561) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G036082F03LogY ^ 2) = (q11EdgeS001G036082F03LogY * q11EdgeS001G036082F03LogY) := pow_two q11EdgeS001G036082F03LogY
  have hBridge8 : (q11EdgeS001G036082F03LogY ^ 2) = N3.frac (144597303401425200769) (82313198762894225106561) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G036082F03LogH2 = N3.frac (2047506120434560821914629554257055485387919213978792514698125919656672) (10224683464604831269710449651128602533833636157835418742785227215335485) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G036082F03LogH3 = N3.frac (3553907926569594396723878495238706931005739035) (24843363198792348431882657645352616116619237977) := rfl
  have hInt19 : (82313198762894225106561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (24843363198792348431882657645352616116619237977 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (2044936692920966253942089930225720506766727231567083748557045443067097 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (144597303401425200769 : Int) * (3553907926569594396723878495238706931005739035 : Int) * (2044936692920966253942089930225720506766727231567083748557045443067097 : Int) = (513885502718913594507924806266995724238396482341753228216095317915 : Int) * 82313198762894225106561 * 24843363198792348431882657645352616116619237977 := rfl
  have hBridge23 : ((q11EdgeS001G036082F03LogY ^ 2) * q11EdgeS001G036082F03LogH3) = N3.frac (513885502718913594507924806266995724238396482341753228216095317915) (2044936692920966253942089930225720506766727231567083748557045443067097) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (2044936692920966253942089930225720506766727231567083748557045443067097 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (10224683464604831269710449651128602533833636157835418742785227215335485 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 2044936692920966253942089930225720506766727231567083748557045443067097 + (513885502718913594507924806266995724238396482341753228216095317915 : Int) * 5) * (10224683464604831269710449651128602533833636157835418742785227215335485 : Int) = (2047506120434560821914629554257055485387919213978792514698125919656672 : Int) * 5 * 2044936692920966253942089930225720506766727231567083748557045443067097 := rfl
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS001G036082F03LogY ^ 2) * q11EdgeS001G036082F03LogH3)) = N3.frac (2047506120434560821914629554257055485387919213978792514698125919656672) (10224683464604831269710449651128602533833636157835418742785227215335485) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (10224683464604831269710449651128602533833636157835418742785227215335485 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (10224683464604831269710449651128602533833636157835418742785227215335485 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (2047506120434560821914629554257055485387919213978792514698125919656672 : Int) * 10224683464604831269710449651128602533833636157835418742785227215335485 = (2047506120434560821914629554257055485387919213978792514698125919656672 : Int) * 10224683464604831269710449651128602533833636157835418742785227215335485 := rfl
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS001G036082F03LogY ^ 2) * q11EdgeS001G036082F03LogH3)) = q11EdgeS001G036082F03LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G036082F03LogY ^ 2) 2 3 q11EdgeS001G036082F03LogH3 q11EdgeS001G036082F03LogH2 q11EdgeS001G036082F03LogH3_exact hBridge32
theorem q11EdgeS001G036082F03LogH1_exact : hsum (q11EdgeS001G036082F03LogY ^ 2) 1 5 = q11EdgeS001G036082F03LogH1 := by
  have hBridge1 : q11EdgeS001G036082F03LogY = N3.frac (12024861887) (286902768831) := rfl
  have hInt2 : (286902768831 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (286902768831 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (82313198762894225106561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (12024861887 : Int) * (12024861887 : Int) * (82313198762894225106561 : Int) = (144597303401425200769 : Int) * 286902768831 * 286902768831 := rfl
  have hBridge6 : (q11EdgeS001G036082F03LogY * q11EdgeS001G036082F03LogY) = N3.frac (144597303401425200769) (82313198762894225106561) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G036082F03LogY ^ 2) = (q11EdgeS001G036082F03LogY * q11EdgeS001G036082F03LogY) := pow_two q11EdgeS001G036082F03LogY
  have hBridge8 : (q11EdgeS001G036082F03LogY ^ 2) = N3.frac (144597303401425200769) (82313198762894225106561) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G036082F03LogH1 = N3.frac (280838197966944563488255459346471240802917889429256239699629540054860548295628352110313586463) (841626402309695436749837822235654469761640622775829224559467041193608727773239541367489617085) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G036082F03LogH2 = N3.frac (2047506120434560821914629554257055485387919213978792514698125919656672) (10224683464604831269710449651128602533833636157835418742785227215335485) := rfl
  have hInt19 : (82313198762894225106561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (10224683464604831269710449651128602533833636157835418742785227215335485 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (841626402309695436749837822235654469761640622775829224559467041193608727773239541367489617085 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (144597303401425200769 : Int) * (2047506120434560821914629554257055485387919213978792514698125919656672 : Int) * (841626402309695436749837822235654469761640622775829224559467041193608727773239541367489617085 : Int) = (296063863712751238309518601253084215704348503979831513140526323657639037881838321150380768 : Int) * 82313198762894225106561 * 10224683464604831269710449651128602533833636157835418742785227215335485 := rfl
  have hBridge23 : ((q11EdgeS001G036082F03LogY ^ 2) * q11EdgeS001G036082F03LogH2) = N3.frac (296063863712751238309518601253084215704348503979831513140526323657639037881838321150380768) (841626402309695436749837822235654469761640622775829224559467041193608727773239541367489617085) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (841626402309695436749837822235654469761640622775829224559467041193608727773239541367489617085 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (841626402309695436749837822235654469761640622775829224559467041193608727773239541367489617085 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 841626402309695436749837822235654469761640622775829224559467041193608727773239541367489617085 + (296063863712751238309518601253084215704348503979831513140526323657639037881838321150380768 : Int) * 3) * (841626402309695436749837822235654469761640622775829224559467041193608727773239541367489617085 : Int) = (280838197966944563488255459346471240802917889429256239699629540054860548295628352110313586463 : Int) * 3 * 841626402309695436749837822235654469761640622775829224559467041193608727773239541367489617085 := rfl
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS001G036082F03LogY ^ 2) * q11EdgeS001G036082F03LogH2)) = N3.frac (280838197966944563488255459346471240802917889429256239699629540054860548295628352110313586463) (841626402309695436749837822235654469761640622775829224559467041193608727773239541367489617085) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (841626402309695436749837822235654469761640622775829224559467041193608727773239541367489617085 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (841626402309695436749837822235654469761640622775829224559467041193608727773239541367489617085 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (280838197966944563488255459346471240802917889429256239699629540054860548295628352110313586463 : Int) * 841626402309695436749837822235654469761640622775829224559467041193608727773239541367489617085 = (280838197966944563488255459346471240802917889429256239699629540054860548295628352110313586463 : Int) * 841626402309695436749837822235654469761640622775829224559467041193608727773239541367489617085 := rfl
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS001G036082F03LogY ^ 2) * q11EdgeS001G036082F03LogH2)) = q11EdgeS001G036082F03LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G036082F03LogY ^ 2) 1 4 q11EdgeS001G036082F03LogH2 q11EdgeS001G036082F03LogH1 q11EdgeS001G036082F03LogH2_exact hBridge32
theorem q11EdgeS001G036082F03LogH0_exact : hsum (q11EdgeS001G036082F03LogY ^ 2) 0 6 = q11EdgeS001G036082F03LogH0 := by
  have hBridge1 : q11EdgeS001G036082F03LogY = N3.frac (12024861887) (286902768831) := rfl
  have hInt2 : (286902768831 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (286902768831 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (82313198762894225106561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (12024861887 : Int) * (12024861887 : Int) * (82313198762894225106561 : Int) = (144597303401425200769 : Int) * 286902768831 * 286902768831 := rfl
  have hBridge6 : (q11EdgeS001G036082F03LogY * q11EdgeS001G036082F03LogY) = N3.frac (144597303401425200769) (82313198762894225106561) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G036082F03LogY ^ 2) = (q11EdgeS001G036082F03LogY * q11EdgeS001G036082F03LogY) := pow_two q11EdgeS001G036082F03LogY
  have hBridge8 : (q11EdgeS001G036082F03LogY ^ 2) = N3.frac (144597303401425200769) (82313198762894225106561) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G036082F03LogH0 = N3.frac (69317569783535675621197137292020020633460672655949392688785293632939217430145432803724414640310096584839353426784732) (69276961337417539824163738391399728734731789639236474168703644742504384346449338174445058905212398219268895211194685) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G036082F03LogH1 = N3.frac (280838197966944563488255459346471240802917889429256239699629540054860548295628352110313586463) (841626402309695436749837822235654469761640622775829224559467041193608727773239541367489617085) := rfl
  have hInt19 : (82313198762894225106561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (841626402309695436749837822235654469761640622775829224559467041193608727773239541367489617085 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (69276961337417539824163738391399728734731789639236474168703644742504384346449338174445058905212398219268895211194685 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (144597303401425200769 : Int) * (280838197966944563488255459346471240802917889429256239699629540054860548295628352110313586463 : Int) * (69276961337417539824163738391399728734731789639236474168703644742504384346449338174445058905212398219268895211194685 : Int) = (40608446118135797033398900620291898728883016712918520081648890434833083696094629279355735097698365570458215590047 : Int) * 82313198762894225106561 * 841626402309695436749837822235654469761640622775829224559467041193608727773239541367489617085 := rfl
  have hBridge23 : ((q11EdgeS001G036082F03LogY ^ 2) * q11EdgeS001G036082F03LogH1) = N3.frac (40608446118135797033398900620291898728883016712918520081648890434833083696094629279355735097698365570458215590047) (69276961337417539824163738391399728734731789639236474168703644742504384346449338174445058905212398219268895211194685) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (69276961337417539824163738391399728734731789639236474168703644742504384346449338174445058905212398219268895211194685 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (69276961337417539824163738391399728734731789639236474168703644742504384346449338174445058905212398219268895211194685 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 69276961337417539824163738391399728734731789639236474168703644742504384346449338174445058905212398219268895211194685 + (40608446118135797033398900620291898728883016712918520081648890434833083696094629279355735097698365570458215590047 : Int) * 1) * (69276961337417539824163738391399728734731789639236474168703644742504384346449338174445058905212398219268895211194685 : Int) = (69317569783535675621197137292020020633460672655949392688785293632939217430145432803724414640310096584839353426784732 : Int) * 1 * 69276961337417539824163738391399728734731789639236474168703644742504384346449338174445058905212398219268895211194685 := rfl
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS001G036082F03LogY ^ 2) * q11EdgeS001G036082F03LogH1)) = N3.frac (69317569783535675621197137292020020633460672655949392688785293632939217430145432803724414640310096584839353426784732) (69276961337417539824163738391399728734731789639236474168703644742504384346449338174445058905212398219268895211194685) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (69276961337417539824163738391399728734731789639236474168703644742504384346449338174445058905212398219268895211194685 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (69276961337417539824163738391399728734731789639236474168703644742504384346449338174445058905212398219268895211194685 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (69317569783535675621197137292020020633460672655949392688785293632939217430145432803724414640310096584839353426784732 : Int) * 69276961337417539824163738391399728734731789639236474168703644742504384346449338174445058905212398219268895211194685 = (69317569783535675621197137292020020633460672655949392688785293632939217430145432803724414640310096584839353426784732 : Int) * 69276961337417539824163738391399728734731789639236474168703644742504384346449338174445058905212398219268895211194685 := rfl
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS001G036082F03LogY ^ 2) * q11EdgeS001G036082F03LogH1)) = q11EdgeS001G036082F03LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G036082F03LogY ^ 2) 0 5 q11EdgeS001G036082F03LogH1 q11EdgeS001G036082F03LogH0 q11EdgeS001G036082F03LogH1_exact hBridge32
theorem q11EdgeS001G036082F03LogP0_exact : (q11EdgeS001G036082F03LogY ^ 2) ^ (0 : Nat) = q11EdgeS001G036082F03LogP0 := by
  have hBridge1 : q11EdgeS001G036082F03LogP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS001G036082F03LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS001G036082F03LogP1_exact : (q11EdgeS001G036082F03LogY ^ 2) ^ (1 : Nat) = q11EdgeS001G036082F03LogP1 := by
  have hBridge1 : q11EdgeS001G036082F03LogP1 = N3.frac (144597303401425200769) (82313198762894225106561) := rfl
  have hBridge2 : q11EdgeS001G036082F03LogP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS001G036082F03LogY = N3.frac (12024861887) (286902768831) := rfl
  have hInt4 : (286902768831 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (286902768831 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (82313198762894225106561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (12024861887 : Int) * (12024861887 : Int) * (82313198762894225106561 : Int) = (144597303401425200769 : Int) * 286902768831 * 286902768831 := rfl
  have hBridge8 : (q11EdgeS001G036082F03LogY * q11EdgeS001G036082F03LogY) = N3.frac (144597303401425200769) (82313198762894225106561) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G036082F03LogY ^ 2) = (q11EdgeS001G036082F03LogY * q11EdgeS001G036082F03LogY) := pow_two q11EdgeS001G036082F03LogY
  have hBridge10 : (q11EdgeS001G036082F03LogY ^ 2) = N3.frac (144597303401425200769) (82313198762894225106561) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (82313198762894225106561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (82313198762894225106561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) * (144597303401425200769 : Int) * (82313198762894225106561 : Int) = (144597303401425200769 : Int) * 1 * 82313198762894225106561 := rfl
  have hBridge15 : (q11EdgeS001G036082F03LogP0 * (q11EdgeS001G036082F03LogY ^ 2)) = N3.frac (144597303401425200769) (82313198762894225106561) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (82313198762894225106561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (82313198762894225106561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (144597303401425200769 : Int) * 82313198762894225106561 = (144597303401425200769 : Int) * 82313198762894225106561 := rfl
  have hBridge19 : (q11EdgeS001G036082F03LogP0 * (q11EdgeS001G036082F03LogY ^ 2)) = q11EdgeS001G036082F03LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G036082F03LogY ^ 2) 0 q11EdgeS001G036082F03LogP0 q11EdgeS001G036082F03LogP1 q11EdgeS001G036082F03LogP0_exact hBridge19
theorem q11EdgeS001G036082F03LogP2_exact : (q11EdgeS001G036082F03LogY ^ 2) ^ (2 : Nat) = q11EdgeS001G036082F03LogP2 := by
  have hBridge1 : q11EdgeS001G036082F03LogP2 = N3.frac (20908380150963811936004043826431958191361) (6775462690579731390513452085096168031805246721) := rfl
  have hBridge2 : q11EdgeS001G036082F03LogP1 = N3.frac (144597303401425200769) (82313198762894225106561) := rfl
  have hBridge3 : q11EdgeS001G036082F03LogY = N3.frac (12024861887) (286902768831) := rfl
  have hInt4 : (286902768831 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (286902768831 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (82313198762894225106561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (12024861887 : Int) * (12024861887 : Int) * (82313198762894225106561 : Int) = (144597303401425200769 : Int) * 286902768831 * 286902768831 := rfl
  have hBridge8 : (q11EdgeS001G036082F03LogY * q11EdgeS001G036082F03LogY) = N3.frac (144597303401425200769) (82313198762894225106561) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G036082F03LogY ^ 2) = (q11EdgeS001G036082F03LogY * q11EdgeS001G036082F03LogY) := pow_two q11EdgeS001G036082F03LogY
  have hBridge10 : (q11EdgeS001G036082F03LogY ^ 2) = N3.frac (144597303401425200769) (82313198762894225106561) := hBridge9.trans hBridge8
  have hInt11 : (82313198762894225106561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (82313198762894225106561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (6775462690579731390513452085096168031805246721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (144597303401425200769 : Int) * (144597303401425200769 : Int) * (6775462690579731390513452085096168031805246721 : Int) = (20908380150963811936004043826431958191361 : Int) * 82313198762894225106561 * 82313198762894225106561 := rfl
  have hBridge15 : (q11EdgeS001G036082F03LogP1 * (q11EdgeS001G036082F03LogY ^ 2)) = N3.frac (20908380150963811936004043826431958191361) (6775462690579731390513452085096168031805246721) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (6775462690579731390513452085096168031805246721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (6775462690579731390513452085096168031805246721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (20908380150963811936004043826431958191361 : Int) * 6775462690579731390513452085096168031805246721 = (20908380150963811936004043826431958191361 : Int) * 6775462690579731390513452085096168031805246721 := rfl
  have hBridge19 : (q11EdgeS001G036082F03LogP1 * (q11EdgeS001G036082F03LogY ^ 2)) = q11EdgeS001G036082F03LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G036082F03LogY ^ 2) 1 q11EdgeS001G036082F03LogP1 q11EdgeS001G036082F03LogP2 q11EdgeS001G036082F03LogP1_exact hBridge19
theorem q11EdgeS001G036082F03LogP3_exact : (q11EdgeS001G036082F03LogY ^ 2) ^ (3 : Nat) = q11EdgeS001G036082F03LogP3 := by
  have hBridge1 : q11EdgeS001G036082F03LogP3 = N3.frac (3023295388321250756400616069659843140100882305267903546356609) (557710007160263523802388162788832865481834699518295567788285120836481) := rfl
  have hBridge2 : q11EdgeS001G036082F03LogP2 = N3.frac (20908380150963811936004043826431958191361) (6775462690579731390513452085096168031805246721) := rfl
  have hBridge3 : q11EdgeS001G036082F03LogY = N3.frac (12024861887) (286902768831) := rfl
  have hInt4 : (286902768831 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (286902768831 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (82313198762894225106561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (12024861887 : Int) * (12024861887 : Int) * (82313198762894225106561 : Int) = (144597303401425200769 : Int) * 286902768831 * 286902768831 := rfl
  have hBridge8 : (q11EdgeS001G036082F03LogY * q11EdgeS001G036082F03LogY) = N3.frac (144597303401425200769) (82313198762894225106561) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G036082F03LogY ^ 2) = (q11EdgeS001G036082F03LogY * q11EdgeS001G036082F03LogY) := pow_two q11EdgeS001G036082F03LogY
  have hBridge10 : (q11EdgeS001G036082F03LogY ^ 2) = N3.frac (144597303401425200769) (82313198762894225106561) := hBridge9.trans hBridge8
  have hInt11 : (6775462690579731390513452085096168031805246721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (82313198762894225106561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (557710007160263523802388162788832865481834699518295567788285120836481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (20908380150963811936004043826431958191361 : Int) * (144597303401425200769 : Int) * (557710007160263523802388162788832865481834699518295567788285120836481 : Int) = (3023295388321250756400616069659843140100882305267903546356609 : Int) * 6775462690579731390513452085096168031805246721 * 82313198762894225106561 := rfl
  have hBridge15 : (q11EdgeS001G036082F03LogP2 * (q11EdgeS001G036082F03LogY ^ 2)) = N3.frac (3023295388321250756400616069659843140100882305267903546356609) (557710007160263523802388162788832865481834699518295567788285120836481) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (557710007160263523802388162788832865481834699518295567788285120836481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (557710007160263523802388162788832865481834699518295567788285120836481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (3023295388321250756400616069659843140100882305267903546356609 : Int) * 557710007160263523802388162788832865481834699518295567788285120836481 = (3023295388321250756400616069659843140100882305267903546356609 : Int) * 557710007160263523802388162788832865481834699518295567788285120836481 := rfl
  have hBridge19 : (q11EdgeS001G036082F03LogP2 * (q11EdgeS001G036082F03LogY ^ 2)) = q11EdgeS001G036082F03LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G036082F03LogY ^ 2) 2 q11EdgeS001G036082F03LogP2 q11EdgeS001G036082F03LogP3 q11EdgeS001G036082F03LogP2_exact hBridge19
theorem q11EdgeS001G036082F03LogP4_exact : (q11EdgeS001G036082F03LogY ^ 2) ^ (4 : Nat) = q11EdgeS001G036082F03LogP4 := by
  have hBridge1 : q11EdgeS001G036082F03LogP4 = N3.frac (437160360537217515203088973968583863020128951314205619573508865053455866295032321) (45906894671437932913627517576490243805180397605954321339607293156015021514903974983681251841) := rfl
  have hBridge2 : q11EdgeS001G036082F03LogP3 = N3.frac (3023295388321250756400616069659843140100882305267903546356609) (557710007160263523802388162788832865481834699518295567788285120836481) := rfl
  have hBridge3 : q11EdgeS001G036082F03LogY = N3.frac (12024861887) (286902768831) := rfl
  have hInt4 : (286902768831 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (286902768831 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (82313198762894225106561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (12024861887 : Int) * (12024861887 : Int) * (82313198762894225106561 : Int) = (144597303401425200769 : Int) * 286902768831 * 286902768831 := rfl
  have hBridge8 : (q11EdgeS001G036082F03LogY * q11EdgeS001G036082F03LogY) = N3.frac (144597303401425200769) (82313198762894225106561) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G036082F03LogY ^ 2) = (q11EdgeS001G036082F03LogY * q11EdgeS001G036082F03LogY) := pow_two q11EdgeS001G036082F03LogY
  have hBridge10 : (q11EdgeS001G036082F03LogY ^ 2) = N3.frac (144597303401425200769) (82313198762894225106561) := hBridge9.trans hBridge8
  have hInt11 : (557710007160263523802388162788832865481834699518295567788285120836481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (82313198762894225106561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (45906894671437932913627517576490243805180397605954321339607293156015021514903974983681251841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3023295388321250756400616069659843140100882305267903546356609 : Int) * (144597303401425200769 : Int) * (45906894671437932913627517576490243805180397605954321339607293156015021514903974983681251841 : Int) = (437160360537217515203088973968583863020128951314205619573508865053455866295032321 : Int) * 557710007160263523802388162788832865481834699518295567788285120836481 * 82313198762894225106561 := rfl
  have hBridge15 : (q11EdgeS001G036082F03LogP3 * (q11EdgeS001G036082F03LogY ^ 2)) = N3.frac (437160360537217515203088973968583863020128951314205619573508865053455866295032321) (45906894671437932913627517576490243805180397605954321339607293156015021514903974983681251841) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (45906894671437932913627517576490243805180397605954321339607293156015021514903974983681251841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (45906894671437932913627517576490243805180397605954321339607293156015021514903974983681251841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (437160360537217515203088973968583863020128951314205619573508865053455866295032321 : Int) * 45906894671437932913627517576490243805180397605954321339607293156015021514903974983681251841 = (437160360537217515203088973968583863020128951314205619573508865053455866295032321 : Int) * 45906894671437932913627517576490243805180397605954321339607293156015021514903974983681251841 := rfl
  have hBridge19 : (q11EdgeS001G036082F03LogP3 * (q11EdgeS001G036082F03LogY ^ 2)) = q11EdgeS001G036082F03LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G036082F03LogY ^ 2) 3 q11EdgeS001G036082F03LogP3 q11EdgeS001G036082F03LogP4 q11EdgeS001G036082F03LogP3_exact hBridge19
theorem q11EdgeS001G036082F03LogP5_exact : (q11EdgeS001G036082F03LogY ^ 2) ^ (5 : Nat) = q11EdgeS001G036082F03LogP5 := by
  have hBridge1 : q11EdgeS001G036082F03LogP5 = N3.frac (63212209287676469319629128641917734506341072983721297147347809372364501403675124959194432644769054849) (3778743345677320354045294821349076112803552162140171318292926076863875509806327536787912303920676266505576102428801) := rfl
  have hBridge2 : q11EdgeS001G036082F03LogP4 = N3.frac (437160360537217515203088973968583863020128951314205619573508865053455866295032321) (45906894671437932913627517576490243805180397605954321339607293156015021514903974983681251841) := rfl
  have hBridge3 : q11EdgeS001G036082F03LogY = N3.frac (12024861887) (286902768831) := rfl
  have hInt4 : (286902768831 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (286902768831 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (82313198762894225106561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (12024861887 : Int) * (12024861887 : Int) * (82313198762894225106561 : Int) = (144597303401425200769 : Int) * 286902768831 * 286902768831 := rfl
  have hBridge8 : (q11EdgeS001G036082F03LogY * q11EdgeS001G036082F03LogY) = N3.frac (144597303401425200769) (82313198762894225106561) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G036082F03LogY ^ 2) = (q11EdgeS001G036082F03LogY * q11EdgeS001G036082F03LogY) := pow_two q11EdgeS001G036082F03LogY
  have hBridge10 : (q11EdgeS001G036082F03LogY ^ 2) = N3.frac (144597303401425200769) (82313198762894225106561) := hBridge9.trans hBridge8
  have hInt11 : (45906894671437932913627517576490243805180397605954321339607293156015021514903974983681251841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (82313198762894225106561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (3778743345677320354045294821349076112803552162140171318292926076863875509806327536787912303920676266505576102428801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (437160360537217515203088973968583863020128951314205619573508865053455866295032321 : Int) * (144597303401425200769 : Int) * (3778743345677320354045294821349076112803552162140171318292926076863875509806327536787912303920676266505576102428801 : Int) = (63212209287676469319629128641917734506341072983721297147347809372364501403675124959194432644769054849 : Int) * 45906894671437932913627517576490243805180397605954321339607293156015021514903974983681251841 * 82313198762894225106561 := rfl
  have hBridge15 : (q11EdgeS001G036082F03LogP4 * (q11EdgeS001G036082F03LogY ^ 2)) = N3.frac (63212209287676469319629128641917734506341072983721297147347809372364501403675124959194432644769054849) (3778743345677320354045294821349076112803552162140171318292926076863875509806327536787912303920676266505576102428801) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (3778743345677320354045294821349076112803552162140171318292926076863875509806327536787912303920676266505576102428801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (3778743345677320354045294821349076112803552162140171318292926076863875509806327536787912303920676266505576102428801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (63212209287676469319629128641917734506341072983721297147347809372364501403675124959194432644769054849 : Int) * 3778743345677320354045294821349076112803552162140171318292926076863875509806327536787912303920676266505576102428801 = (63212209287676469319629128641917734506341072983721297147347809372364501403675124959194432644769054849 : Int) * 3778743345677320354045294821349076112803552162140171318292926076863875509806327536787912303920676266505576102428801 := rfl
  have hBridge19 : (q11EdgeS001G036082F03LogP4 * (q11EdgeS001G036082F03LogY ^ 2)) = q11EdgeS001G036082F03LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G036082F03LogY ^ 2) 4 q11EdgeS001G036082F03LogP4 q11EdgeS001G036082F03LogP5 q11EdgeS001G036082F03LogP4_exact hBridge19
theorem q11EdgeS001G036082F03LogP6_exact : (q11EdgeS001G036082F03LogY ^ 2) ^ (6 : Nat) = q11EdgeS001G036082F03LogP6 := by
  have hBridge1 : q11EdgeS001G036082F03LogP6 = N3.frac (9140315005044542404538190136010548955189310434961866797249290414317230989084897213506369364244550445957937747398197978881) (311040452086701190989033534832912871067306661226629429116026307350388362126008413415345293953704216933959758653046300091639451625140463361) := rfl
  have hBridge2 : q11EdgeS001G036082F03LogP5 = N3.frac (63212209287676469319629128641917734506341072983721297147347809372364501403675124959194432644769054849) (3778743345677320354045294821349076112803552162140171318292926076863875509806327536787912303920676266505576102428801) := rfl
  have hBridge3 : q11EdgeS001G036082F03LogY = N3.frac (12024861887) (286902768831) := rfl
  have hInt4 : (286902768831 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (286902768831 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (82313198762894225106561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (12024861887 : Int) * (12024861887 : Int) * (82313198762894225106561 : Int) = (144597303401425200769 : Int) * 286902768831 * 286902768831 := rfl
  have hBridge8 : (q11EdgeS001G036082F03LogY * q11EdgeS001G036082F03LogY) = N3.frac (144597303401425200769) (82313198762894225106561) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G036082F03LogY ^ 2) = (q11EdgeS001G036082F03LogY * q11EdgeS001G036082F03LogY) := pow_two q11EdgeS001G036082F03LogY
  have hBridge10 : (q11EdgeS001G036082F03LogY ^ 2) = N3.frac (144597303401425200769) (82313198762894225106561) := hBridge9.trans hBridge8
  have hInt11 : (3778743345677320354045294821349076112803552162140171318292926076863875509806327536787912303920676266505576102428801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (82313198762894225106561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (311040452086701190989033534832912871067306661226629429116026307350388362126008413415345293953704216933959758653046300091639451625140463361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (63212209287676469319629128641917734506341072983721297147347809372364501403675124959194432644769054849 : Int) * (144597303401425200769 : Int) * (311040452086701190989033534832912871067306661226629429116026307350388362126008413415345293953704216933959758653046300091639451625140463361 : Int) = (9140315005044542404538190136010548955189310434961866797249290414317230989084897213506369364244550445957937747398197978881 : Int) * 3778743345677320354045294821349076112803552162140171318292926076863875509806327536787912303920676266505576102428801 * 82313198762894225106561 := rfl
  have hBridge15 : (q11EdgeS001G036082F03LogP5 * (q11EdgeS001G036082F03LogY ^ 2)) = N3.frac (9140315005044542404538190136010548955189310434961866797249290414317230989084897213506369364244550445957937747398197978881) (311040452086701190989033534832912871067306661226629429116026307350388362126008413415345293953704216933959758653046300091639451625140463361) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (311040452086701190989033534832912871067306661226629429116026307350388362126008413415345293953704216933959758653046300091639451625140463361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (311040452086701190989033534832912871067306661226629429116026307350388362126008413415345293953704216933959758653046300091639451625140463361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (9140315005044542404538190136010548955189310434961866797249290414317230989084897213506369364244550445957937747398197978881 : Int) * 311040452086701190989033534832912871067306661226629429116026307350388362126008413415345293953704216933959758653046300091639451625140463361 = (9140315005044542404538190136010548955189310434961866797249290414317230989084897213506369364244550445957937747398197978881 : Int) * 311040452086701190989033534832912871067306661226629429116026307350388362126008413415345293953704216933959758653046300091639451625140463361 := rfl
  have hBridge19 : (q11EdgeS001G036082F03LogP5 * (q11EdgeS001G036082F03LogY ^ 2)) = q11EdgeS001G036082F03LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G036082F03LogY ^ 2) 5 q11EdgeS001G036082F03LogP5 q11EdgeS001G036082F03LogP6 q11EdgeS001G036082F03LogP5_exact hBridge19
def q11EdgeS001G036082F03LogPositive : QI := ⟨((3902837892195 : Rat) / 1099511627776), ((3902837892197 : Rat) / 1099511627776)⟩
theorem q11EdgeS001G036082F03LogPositive_exact : logPos q11EdgeS001G036082F03LogArgument q11EdgeS001G036082F03LogK = q11EdgeS001G036082F03LogPositive := by
  refine q11LogPos082_exact q11EdgeS001G036082F03LogArgument q11EdgeS001G036082F03LogK q11EdgeS001G036082F03LogDown q11EdgeS001G036082F03LogUp q11EdgeS001G036082F03LogY q11EdgeS001G036082F03LogH0 q11EdgeS001G036082F03LogP6 q11EdgeS001G036082F03LogPositive
    q11EdgeS001G036082F03LogDown_exact q11EdgeS001G036082F03LogUp_exact q11EdgeS001G036082F03LogY_exact q11EdgeS001G036082F03LogH0_exact q11EdgeS001G036082F03LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G036082F03LogDown = N3.frac (149463815359) (137438953472) := rfl
  have hBridge5 : q11EdgeS001G036082F03LogUp = N3.frac (1195710522873) (1099511627776) := rfl
  have hBridge6 : q11EdgeS001G036082F03LogY = N3.frac (12024861887) (286902768831) := rfl
  have hBridge7 : q11EdgeS001G036082F03LogH0 = N3.frac (69317569783535675621197137292020020633460672655949392688785293632939217430145432803724414640310096584839353426784732) (69276961337417539824163738391399728734731789639236474168703644742504384346449338174445058905212398219268895211194685) := rfl
  have hBridge8 : q11EdgeS001G036082F03LogP6 = N3.frac (9140315005044542404538190136010548955189310434961866797249290414317230989084897213506369364244550445957937747398197978881) (311040452086701190989033534832912871067306661226629429116026307350388362126008413415345293953704216933959758653046300091639451625140463361) := rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : 0 < (137438953472 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 137438953471 rfl
  have hInt11 : (0 : Int) * 137438953472 < (149463815359 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 149463815358 rfl
  have hBridge12 : (0 : Rat) < q11EdgeS001G036082F03LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt14 : 0 < (286902768831 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 286902768830 rfl
  have hInt15 : (0 : Int) * 286902768831 ≤ (12024861887 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 12024861887 rfl
  have hBridge16 : (0 : Rat) ≤ q11EdgeS001G036082F03LogY := by simpa only [hBridge1, hBridge6] using N3.le hInt13 hInt14 hInt15
  have hInt17 : (286902768831 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (69276961337417539824163738391399728734731789639236474168703644742504384346449338174445058905212398219268895211194685 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (19875752023903229018696785423600516171696862763652783035767084682505883902153329485915754286792330627258019892606151633890863235 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (12024861887 : Int) * (69317569783535675621197137292020020633460672655949392688785293632939217430145432803724414640310096584839353426784732 : Int) * (19875752023903229018696785423600516171696862763652783035767084682505883902153329485915754286792330627258019892606151633890863235 : Int) = (833534202989500985882128505536317935356254839533908915944170729732834563463361899788625265259649694284323603039466568780309284 : Int) * 286902768831 * 69276961337417539824163738391399728734731789639236474168703644742504384346449338174445058905212398219268895211194685 := rfl
  have hBridge21 : (q11EdgeS001G036082F03LogY * q11EdgeS001G036082F03LogH0) = N3.frac (833534202989500985882128505536317935356254839533908915944170729732834563463361899788625265259649694284323603039466568780309284) (19875752023903229018696785423600516171696862763652783035767084682505883902153329485915754286792330627258019892606151633890863235) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (19875752023903229018696785423600516171696862763652783035767084682505883902153329485915754286792330627258019892606151633890863235 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (19875752023903229018696785423600516171696862763652783035767084682505883902153329485915754286792330627258019892606151633890863235 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (2 : Int) * (833534202989500985882128505536317935356254839533908915944170729732834563463361899788625265259649694284323603039466568780309284 : Int) * (19875752023903229018696785423600516171696862763652783035767084682505883902153329485915754286792330627258019892606151633890863235 : Int) = (1667068405979001971764257011072635870712509679067817831888341459465669126926723799577250530519299388568647206078933137560618568 : Int) * 1 * 19875752023903229018696785423600516171696862763652783035767084682505883902153329485915754286792330627258019892606151633890863235 := rfl
  have hBridge26 : ((2 : Rat) * (q11EdgeS001G036082F03LogY * q11EdgeS001G036082F03LogH0)) = N3.frac (1667068405979001971764257011072635870712509679067817831888341459465669126926723799577250530519299388568647206078933137560618568) (19875752023903229018696785423600516171696862763652783035767084682505883902153329485915754286792330627258019892606151633890863235) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge21).trans (N3.mul hInt22 hInt23 hInt24 hInt25)
  have hInt27 : (286902768831 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (311040452086701190989033534832912871067306661226629429116026307350388362126008413415345293953704216933959758653046300091639451625140463361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (89238366922120563367699068500273987658187991267690094002976796335063028377110907526863890059243342967153732230291494569131487705407281627565208300991 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (12024861887 : Int) * (9140315005044542404538190136010548955189310434961866797249290414317230989084897213506369364244550445957937747398197978881 : Int) * (89238366922120563367699068500273987658187991267690094002976796335063028377110907526863890059243342967153732230291494569131487705407281627565208300991 : Int) = (109911025539334330697686618402472596361203609919184344348613748740917710048022293510005242599848715205048458823807224288726567808447 : Int) * 286902768831 * 311040452086701190989033534832912871067306661226629429116026307350388362126008413415345293953704216933959758653046300091639451625140463361 := rfl
  have hBridge31 : (q11EdgeS001G036082F03LogY * q11EdgeS001G036082F03LogP6) = N3.frac (109911025539334330697686618402472596361203609919184344348613748740917710048022293510005242599848715205048458823807224288726567808447) (89238366922120563367699068500273987658187991267690094002976796335063028377110907526863890059243342967153732230291494569131487705407281627565208300991) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge8).trans (N3.mul hInt27 hInt28 hInt29 hInt30)
  have hInt32 : (286902768831 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (286902768831 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (82313198762894225106561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (12024861887 : Int) * (12024861887 : Int) * (82313198762894225106561 : Int) = (144597303401425200769 : Int) * 286902768831 * 286902768831 := rfl
  have hBridge36 : (q11EdgeS001G036082F03LogY * q11EdgeS001G036082F03LogY) = N3.frac (144597303401425200769) (82313198762894225106561) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt32 hInt33 hInt34 hInt35)
  have hBridge37 : (q11EdgeS001G036082F03LogY ^ 2) = (q11EdgeS001G036082F03LogY * q11EdgeS001G036082F03LogY) := pow_two q11EdgeS001G036082F03LogY
  have hBridge38 : (q11EdgeS001G036082F03LogY ^ 2) = N3.frac (144597303401425200769) (82313198762894225106561) := hBridge37.trans hBridge36
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (82313198762894225106561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (82313198762894225106561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((1 : Int) * 82313198762894225106561 - (144597303401425200769 : Int) * 1) * (82313198762894225106561 : Int) = (82168601459492799905792 : Int) * 1 * 82313198762894225106561 := rfl
  have hBridge43 : ((1 : Rat) - (q11EdgeS001G036082F03LogY ^ 2)) = N3.frac (82168601459492799905792) (82313198762894225106561) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge38).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (89238366922120563367699068500273987658187991267690094002976796335063028377110907526863890059243342967153732230291494569131487705407281627565208300991 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (82313198762894225106561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (89081604368717009211568608307025982687393136656548597824846460065579317756902949177577735514040448489762014501819803068759243207676266044088230346752 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (82168601459492799905792 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt48 : (109911025539334330697686618402472596361203609919184344348613748740917710048022293510005242599848715205048458823807224288726567808447 : Int) * 82313198762894225106561 * (89081604368717009211568608307025982687393136656548597824846460065579317756902949177577735514040448489762014501819803068759243207676266044088230346752 : Int) = (109911025539334330697686618402472596361203609919184344348613748740917710048022293510005242599848715205048458823807224288726567808447 : Int) * 89238366922120563367699068500273987658187991267690094002976796335063028377110907526863890059243342967153732230291494569131487705407281627565208300991 * (82168601459492799905792 : Int) := rfl
  have hBridge49 : ((q11EdgeS001G036082F03LogY * q11EdgeS001G036082F03LogP6) / ((1 : Rat) - (q11EdgeS001G036082F03LogY ^ 2))) = N3.frac (109911025539334330697686618402472596361203609919184344348613748740917710048022293510005242599848715205048458823807224288726567808447) (89081604368717009211568608307025982687393136656548597824846460065579317756902949177577735514040448489762014501819803068759243207676266044088230346752) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge31 hBridge43).trans (N3.div hInt44 hInt47 hInt45 hInt46 hInt48)
  have hInt50 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (89081604368717009211568608307025982687393136656548597824846460065579317756902949177577735514040448489762014501819803068759243207676266044088230346752 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt52 : (44540802184358504605784304153512991343696568328274298912423230032789658878451474588788867757020224244881007250909901534379621603838133022044115173376 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt53 : (2 : Int) * (109911025539334330697686618402472596361203609919184344348613748740917710048022293510005242599848715205048458823807224288726567808447 : Int) * (44540802184358504605784304153512991343696568328274298912423230032789658878451474588788867757020224244881007250909901534379621603838133022044115173376 : Int) = (109911025539334330697686618402472596361203609919184344348613748740917710048022293510005242599848715205048458823807224288726567808447 : Int) * 1 * 89081604368717009211568608307025982687393136656548597824846460065579317756902949177577735514040448489762014501819803068759243207676266044088230346752 := rfl
  have hBridge54 : ((2 : Rat) * ((q11EdgeS001G036082F03LogY * q11EdgeS001G036082F03LogP6) / ((1 : Rat) - (q11EdgeS001G036082F03LogY ^ 2)))) = N3.frac (109911025539334330697686618402472596361203609919184344348613748740917710048022293510005242599848715205048458823807224288726567808447) (44540802184358504605784304153512991343696568328274298912423230032789658878451474588788867757020224244881007250909901534379621603838133022044115173376) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge49).trans (N3.mul hInt50 hInt51 hInt52 hInt53)
  have hInt55 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge56 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt55
  have hBridge57 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge56, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge58 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge56, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hBridge60 : (q11EdgeS001G036082F03LogK : Rat) = (5 : Rat) := by simp only [q11EdgeS001G036082F03LogK, Int.cast_ofNat]
  have hBridge61 : (q11EdgeS001G036082F03LogK : Rat) = N3.frac (5) (1) := hBridge60.trans hBridge59
  have hInt62 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt63 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt64 : (0 : Int) * 1 ≤ (5 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 5 rfl
  have hBridge65 : (0 : Rat) ≤ (q11EdgeS001G036082F03LogK : Rat) := by simpa only [hBridge1, hBridge61] using N3.le hInt62 hInt63 hInt64
  have hInt66 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt67 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt68 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : ((1195710522873 : Int) * 137438953472 - (149463815359 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 137438953472 := rfl
  have hBridge70 : (q11EdgeS001G036082F03LogUp - q11EdgeS001G036082F03LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt66 hInt67 hInt68 hInt69)
  have hInt71 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt72 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt73 : (1195710522872 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (149463815359 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (1 : Int) * 137438953472 * (1195710522872 : Int) = (1 : Int) * 1099511627776 * (149463815359 : Int) := rfl
  have hBridge76 : ((q11EdgeS001G036082F03LogUp - q11EdgeS001G036082F03LogDown) / q11EdgeS001G036082F03LogDown) = N3.frac (1) (1195710522872) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge70 hBridge4).trans (N3.div hInt71 hInt74 hInt72 hInt73 hInt75)
  have hInt77 : (19875752023903229018696785423600516171696862763652783035767084682505883902153329485915754286792330627258019892606151633890863235 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt78 : (44540802184358504605784304153512991343696568328274298912423230032789658878451474588788867757020224244881007250909901534379621603838133022044115173376 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt79 : (2449744120139717753318136728443214523903311258055086440183277651803431238314831102383387726636112333468455398800044584390879188211097316212426334535680 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt80 : ((1667068405979001971764257011072635870712509679067817831888341459465669126926723799577250530519299388568647206078933137560618568 : Int) * 44540802184358504605784304153512991343696568328274298912423230032789658878451474588788867757020224244881007250909901534379621603838133022044115173376 - (109911025539334330697686618402472596361203609919184344348613748740917710048022293510005242599848715205048458823807224288726567808447 : Int) * 19875752023903229018696785423600516171696862763652783035767084682505883902153329485915754286792330627258019892606151633890863235) * (2449744120139717753318136728443214523903311258055086440183277651803431238314831102383387726636112333468455398800044584390879188211097316212426334535680 : Int) = (205471019184900829295725111174546174217675680828446844218312103774772903748079213624187483215007108626810425256217921153845973931722209898538239454199 : Int) * 19875752023903229018696785423600516171696862763652783035767084682505883902153329485915754286792330627258019892606151633890863235 * 44540802184358504605784304153512991343696568328274298912423230032789658878451474588788867757020224244881007250909901534379621603838133022044115173376 := rfl
  have hBridge81 : (((2 : Rat) * (q11EdgeS001G036082F03LogY * q11EdgeS001G036082F03LogH0)) - ((2 : Rat) * ((q11EdgeS001G036082F03LogY * q11EdgeS001G036082F03LogP6) / ((1 : Rat) - (q11EdgeS001G036082F03LogY ^ 2))))) = N3.frac (205471019184900829295725111174546174217675680828446844218312103774772903748079213624187483215007108626810425256217921153845973931722209898538239454199) (2449744120139717753318136728443214523903311258055086440183277651803431238314831102383387726636112333468455398800044584390879188211097316212426334535680) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge26 hBridge54).trans (N3.sub hInt77 hInt78 hInt79 hInt80)
  have hInt82 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt83 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt84 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt85 : (5 : Int) * (693147180559945309417 : Int) * (200000000000000000000 : Int) = (693147180559945309417 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge86 : ((q11EdgeS001G036082F03LogK : Rat) * L2.lo) = N3.frac (693147180559945309417) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge61 hBridge57).trans (N3.mul hInt82 hInt83 hInt84 hInt85)
  have hInt87 : (2449744120139717753318136728443214523903311258055086440183277651803431238314831102383387726636112333468455398800044584390879188211097316212426334535680 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (46725160982889514032709822243561068037096238289930084994950821910923599973961469695728067906114813489312274909973994911019881977292963337181593600000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt90 : ((205471019184900829295725111174546174217675680828446844218312103774772903748079213624187483215007108626810425256217921153845973931722209898538239454199 : Int) * 200000000000000000000 + (693147180559945309417 : Int) * 2449744120139717753318136728443214523903311258055086440183277651803431238314831102383387726636112333468455398800044584390879188211097316212426334535680) * (46725160982889514032709822243561068037096238289930084994950821910923599973961469695728067906114813489312274909973994911019881977292963337181593600000000000000000000 : Int) = (165856116657746263686338216501476413828678683152196196031136981834281094058965918189874224232825738771837205583117867933820172990389042561859885031857333733968781531 : Int) * 2449744120139717753318136728443214523903311258055086440183277651803431238314831102383387726636112333468455398800044584390879188211097316212426334535680 * 200000000000000000000 := rfl
  have hBridge91 : ((((2 : Rat) * (q11EdgeS001G036082F03LogY * q11EdgeS001G036082F03LogH0)) - ((2 : Rat) * ((q11EdgeS001G036082F03LogY * q11EdgeS001G036082F03LogP6) / ((1 : Rat) - (q11EdgeS001G036082F03LogY ^ 2))))) + ((q11EdgeS001G036082F03LogK : Rat) * L2.lo)) = N3.frac (165856116657746263686338216501476413828678683152196196031136981834281094058965918189874224232825738771837205583117867933820172990389042561859885031857333733968781531) (46725160982889514032709822243561068037096238289930084994950821910923599973961469695728067906114813489312274909973994911019881977292963337181593600000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge81 hBridge86).trans (N3.add hInt87 hInt88 hInt89 hInt90)
  have hInt92 : (19875752023903229018696785423600516171696862763652783035767084682505883902153329485915754286792330627258019892606151633890863235 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (44540802184358504605784304153512991343696568328274298912423230032789658878451474588788867757020224244881007250909901534379621603838133022044115173376 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (2449744120139717753318136728443214523903311258055086440183277651803431238314831102383387726636112333468455398800044584390879188211097316212426334535680 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt95 : ((1667068405979001971764257011072635870712509679067817831888341459465669126926723799577250530519299388568647206078933137560618568 : Int) * 44540802184358504605784304153512991343696568328274298912423230032789658878451474588788867757020224244881007250909901534379621603838133022044115173376 + (109911025539334330697686618402472596361203609919184344348613748740917710048022293510005242599848715205048458823807224288726567808447 : Int) * 19875752023903229018696785423600516171696862763652783035767084682505883902153329485915754286792330627258019892606151633890863235) * (2449744120139717753318136728443214523903311258055086440183277651803431238314831102383387726636112333468455398800044584390879188211097316212426334535680 : Int) = (205471019184900841385937920501322550963203705100432443950709194885050782095591575125135588497459394727387111239576593709176444550516881658460698383369 : Int) * 19875752023903229018696785423600516171696862763652783035767084682505883902153329485915754286792330627258019892606151633890863235 * 44540802184358504605784304153512991343696568328274298912423230032789658878451474588788867757020224244881007250909901534379621603838133022044115173376 := rfl
  have hBridge96 : (((2 : Rat) * (q11EdgeS001G036082F03LogY * q11EdgeS001G036082F03LogH0)) + ((2 : Rat) * ((q11EdgeS001G036082F03LogY * q11EdgeS001G036082F03LogP6) / ((1 : Rat) - (q11EdgeS001G036082F03LogY ^ 2))))) = N3.frac (205471019184900841385937920501322550963203705100432443950709194885050782095591575125135588497459394727387111239576593709176444550516881658460698383369) (2449744120139717753318136728443214523903311258055086440183277651803431238314831102383387726636112333468455398800044584390879188211097316212426334535680) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge26 hBridge54).trans (N3.add hInt92 hInt93 hInt94 hInt95)
  have hInt97 : (2449744120139717753318136728443214523903311258055086440183277651803431238314831102383387726636112333468455398800044584390879188211097316212426334535680 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (1195710522872 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (2449744120139717753318136728443214523903311258055086440183277651803431238314831102383387726636112333468455398800044584390879188211097316212426334535680 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt100 : ((205471019184900841385937920501322550963203705100432443950709194885050782095591575125135588497459394727387111239576593709176444550516881658460698383369 : Int) * 1195710522872 + (1 : Int) * 2449744120139717753318136728443214523903311258055086440183277651803431238314831102383387726636112333468455398800044584390879188211097316212426334535680) * (2449744120139717753318136728443214523903311258055086440183277651803431238314831102383387726636112333468455398800044584390879188211097316212426334535680 : Int) = (205471019186949618304163604795020971745636354465060215464205728020362859543222582677631302436327890501937787994481210387395505033940359006321508684809 : Int) * 2449744120139717753318136728443214523903311258055086440183277651803431238314831102383387726636112333468455398800044584390879188211097316212426334535680 * 1195710522872 := rfl
  have hBridge101 : ((((2 : Rat) * (q11EdgeS001G036082F03LogY * q11EdgeS001G036082F03LogH0)) + ((2 : Rat) * ((q11EdgeS001G036082F03LogY * q11EdgeS001G036082F03LogP6) / ((1 : Rat) - (q11EdgeS001G036082F03LogY ^ 2))))) + ((q11EdgeS001G036082F03LogUp - q11EdgeS001G036082F03LogDown) / q11EdgeS001G036082F03LogDown)) = N3.frac (205471019186949618304163604795020971745636354465060215464205728020362859543222582677631302436327890501937787994481210387395505033940359006321508684809) (2449744120139717753318136728443214523903311258055086440183277651803431238314831102383387726636112333468455398800044584390879188211097316212426334535680) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge96 hBridge76).trans (N3.add hInt97 hInt98 hInt99 hInt100)
  have hInt102 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt105 : (5 : Int) * (693147180559945309418 : Int) * (100000000000000000000 : Int) = (346573590279972654709 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge106 : ((q11EdgeS001G036082F03LogK : Rat) * L2.hi) = N3.frac (346573590279972654709) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge61 hBridge58).trans (N3.mul hInt102 hInt103 hInt104 hInt105)
  have hInt107 : (2449744120139717753318136728443214523903311258055086440183277651803431238314831102383387726636112333468455398800044584390879188211097316212426334535680 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (46725160982889514032709822243561068037096238289930084994950821910923599973961469695728067906114813489312274909973994911019881977292963337181593600000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt110 : ((205471019186949618304163604795020971745636354465060215464205728020362859543222582677631302436327890501937787994481210387395505033940359006321508684809 : Int) * 100000000000000000000 + (346573590279972654709 : Int) * 2449744120139717753318136728443214523903311258055086440183277651803431238314831102383387726636112333468455398800044584390879188211097316212426334535680) * (46725160982889514032709822243561068037096238289930084994950821910923599973961469695728067906114813489312274909973994911019881977292963337181593600000000000000000000 : Int) = (165856116657785341235713506689715957482062917719434611632207580065327110523124162462343954141061192136916022976829794411269433856482074865283531294439454373408595749 : Int) * 2449744120139717753318136728443214523903311258055086440183277651803431238314831102383387726636112333468455398800044584390879188211097316212426334535680 * 100000000000000000000 := rfl
  have hBridge111 : (((((2 : Rat) * (q11EdgeS001G036082F03LogY * q11EdgeS001G036082F03LogH0)) + ((2 : Rat) * ((q11EdgeS001G036082F03LogY * q11EdgeS001G036082F03LogP6) / ((1 : Rat) - (q11EdgeS001G036082F03LogY ^ 2))))) + ((q11EdgeS001G036082F03LogUp - q11EdgeS001G036082F03LogDown) / q11EdgeS001G036082F03LogDown)) + ((q11EdgeS001G036082F03LogK : Rat) * L2.hi)) = N3.frac (165856116657785341235713506689715957482062917719434611632207580065327110523124162462343954141061192136916022976829794411269433856482074865283531294439454373408595749) (46725160982889514032709822243561068037096238289930084994950821910923599973961469695728067906114813489312274909973994911019881977292963337181593600000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge101 hBridge106).trans (N3.add hInt107 hInt108 hInt109 hInt110)
  have hInt112 : 0 < (46725160982889514032709822243561068037096238289930084994950821910923599973961469695728067906114813489312274909973994911019881977292963337181593600000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt113 : (3902837892195 : Int) * 46725160982889514032709822243561068037096238289930084994950821910923599973961469695728067906114813489312274909973994911019881977292963337181593600000000000000000000 ≤ (165856116657746263686338216501476413828678683152196196031136981834281094058965918189874224232825738771837205583117867933820172990389042561859885031857333733968781531 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 32177657358773789282030987377826588109202031899550672130263039458640364835355184338487018879408806989792556396719492732827907813483527638572678439291125917135405056 rfl
  have hInt114 : (165856116657746263686338216501476413828678683152196196031136981834281094058965918189874224232825738771837205583117867933820172990389042561859885031857333733968781531 : Int) * 1099511627776 < ((3902837892195 : Int)+1) * 46725160982889514032709822243561068037096238289930084994950821910923599973961469695728067906114813489312274909973994911019881977292963337181593600000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 14547503624115724750678834865734479927894206390379412864687782452283235138606285357241049026706006499519718513254502178191974163809435698608915160708874082864594943 rfl
  have hBridge115 : (rdn ((((2 : Rat) * (q11EdgeS001G036082F03LogY * q11EdgeS001G036082F03LogH0)) - ((2 : Rat) * ((q11EdgeS001G036082F03LogY * q11EdgeS001G036082F03LogP6) / ((1 : Rat) - (q11EdgeS001G036082F03LogY ^ 2))))) + ((q11EdgeS001G036082F03LogK : Rat) * L2.lo))) = N3.frac (3902837892195) 1099511627776 := root129_rdn_cert (3902837892195 : Int) hInt112 hBridge91 hInt113 hInt114
  have hInt116 : 0 < (46725160982889514032709822243561068037096238289930084994950821910923599973961469695728067906114813489312274909973994911019881977292963337181593600000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt117 : ((3902837892197 : Int)-1) * 46725160982889514032709822243561068037096238289930084994950821910923599973961469695728067906114813489312274909973994911019881977292963337181593600000000000000000000 < (165856116657785341235713506689715957482062917719434611632207580065327110523124162462343954141061192136916022976829794411269433856482074865283531294439454373408595749 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 28418716299006602032943259278175200272223052221947496446823919214843886534815309733793388284441300597742429531816069147813539225274604202277269983767241533343924223 rfl
  have hInt118 : (165856116657785341235713506689715957482062917719434611632207580065327110523124162462343954141061192136916022976829794411269433856482074865283531294439454373408595749 : Int) * 1099511627776 ≤ (3902837892197 : Int) * 46725160982889514032709822243561068037096238289930084994950821910923599973961469695728067906114813489312274909973994911019881977292963337181593600000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 18306444683882911999766562965385867764873186067982588548126902696079713439146159961934679621673512891569845378157925763206342752018359134904323616232758466656075776 rfl
  have hBridge119 : (rup (((((2 : Rat) * (q11EdgeS001G036082F03LogY * q11EdgeS001G036082F03LogH0)) + ((2 : Rat) * ((q11EdgeS001G036082F03LogY * q11EdgeS001G036082F03LogP6) / ((1 : Rat) - (q11EdgeS001G036082F03LogY ^ 2))))) + ((q11EdgeS001G036082F03LogUp - q11EdgeS001G036082F03LogDown) / q11EdgeS001G036082F03LogDown)) + ((q11EdgeS001G036082F03LogK : Rat) * L2.hi))) = N3.frac (3902837892197) 1099511627776 := root129_rup_cert (3902837892197 : Int) hInt116 hBridge111 hInt117 hInt118
  have hBridge120 : q11EdgeS001G036082F03LogPositive.lo = N3.frac (3902837892195) (1099511627776) := rfl
  have hBridge121 : q11EdgeS001G036082F03LogPositive.hi = N3.frac (3902837892197) (1099511627776) := rfl
  have hInt122 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt123 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt124 : (3902837892195 : Int) * 1099511627776 = (3902837892195 : Int) * 1099511627776 := rfl
  have hBridge125 : (rdn ((((2 : Rat) * (q11EdgeS001G036082F03LogY * q11EdgeS001G036082F03LogH0)) - ((2 : Rat) * ((q11EdgeS001G036082F03LogY * q11EdgeS001G036082F03LogP6) / ((1 : Rat) - (q11EdgeS001G036082F03LogY ^ 2))))) + ((q11EdgeS001G036082F03LogK : Rat) * L2.lo))) = q11EdgeS001G036082F03LogPositive.lo := by simpa only [hBridge115, hBridge120] using N3.eq hInt122 hInt123 hInt124
  have hInt126 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt127 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt128 : (3902837892197 : Int) * 1099511627776 = (3902837892197 : Int) * 1099511627776 := rfl
  have hBridge129 : (rup (((((2 : Rat) * (q11EdgeS001G036082F03LogY * q11EdgeS001G036082F03LogH0)) + ((2 : Rat) * ((q11EdgeS001G036082F03LogY * q11EdgeS001G036082F03LogP6) / ((1 : Rat) - (q11EdgeS001G036082F03LogY ^ 2))))) + ((q11EdgeS001G036082F03LogUp - q11EdgeS001G036082F03LogDown) / q11EdgeS001G036082F03LogDown)) + ((q11EdgeS001G036082F03LogK : Rat) * L2.hi))) = q11EdgeS001G036082F03LogPositive.hi := by simpa only [hBridge119, hBridge121] using N3.eq hInt126 hInt127 hInt128
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge65, abs_of_nonneg hBridge16]
  exact ⟨hBridge125, hBridge129⟩
def q11EdgeS001G036082F03LogValue : QI := ⟨((3902837892195 : Rat) / 1099511627776), ((3902837892197 : Rat) / 1099511627776)⟩
theorem q11EdgeS001G036082F03LogValue_exact : logI q11EdgeS001G036082F03LogArgument = q11EdgeS001G036082F03LogValue := by
  refine q11LogI082_exact q11EdgeS001G036082F03LogArgument q11EdgeS001G036082F03LogK q11EdgeS001G036082F03LogPositive q11EdgeS001G036082F03LogValue q11EdgeS001G036082F03LogK_exact q11EdgeS001G036082F03LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G036082F03LogArgument = N3.frac (13366826595622416542896667156754615174361) (384106902005645968101847480134025000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (384106902005645968101847480134025000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 384106902005645968101847480134024999999 rfl
  have hInt7 : (0 : Int) * 384106902005645968101847480134025000000 < (13366826595622416542896667156754615174361 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 13366826595622416542896667156754615174360 rfl
  have hBridge8 : (0 : Rat) < q11EdgeS001G036082F03LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS001G036082F03LogPositive.lo = N3.frac (3902837892195) (1099511627776) := rfl
  have hBridge10 : q11EdgeS001G036082F03LogPositive.hi = N3.frac (3902837892197) (1099511627776) := rfl
  have hBridge11 : q11EdgeS001G036082F03LogValue.lo = N3.frac (3902837892195) (1099511627776) := rfl
  have hBridge12 : q11EdgeS001G036082F03LogValue.hi = N3.frac (3902837892197) (1099511627776) := rfl
  have hInt13 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3902837892195 : Int) * 1099511627776 = (3902837892195 : Int) * 1099511627776 := rfl
  have hBridge16 : q11EdgeS001G036082F03LogPositive.lo = q11EdgeS001G036082F03LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (3902837892197 : Int) * 1099511627776 = (3902837892197 : Int) * 1099511627776 := rfl
  have hBridge20 : q11EdgeS001G036082F03LogPositive.hi = q11EdgeS001G036082F03LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS001G036082F03AtanMagnitude : Rat := ((115585136152855626981 : Rat) / 2627336321875000000)
def q11EdgeS001G036082F03AtanReduced : Rat := ((2627336321875000000 : Rat) / 115585136152855626981)
def q11EdgeS001G036082F03AtanRatio : Rat := ((2627336321875000000 : Rat) / 115585136152855626981)
def q11EdgeS001G036082F03AtanDown : Rat := ((24992719065 : Rat) / 1099511627776)
def q11EdgeS001G036082F03AtanUp : Rat := ((12496359533 : Rat) / 549755813888)
def q11EdgeS001G036082F03AtanIndex : Nat := 0
theorem q11EdgeS001G036082F03AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS001G036082F03AtanArgument = q11EdgeS001G036082F03AtanMagnitude := by
  have hBridge1 : q11EdgeS001G036082F03AtanArgument = N3.frac (115585136152855626981) (2627336321875000000) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (2627336321875000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2627336321874999999 rfl
  have hInt5 : (0 : Int) * 2627336321875000000 ≤ (115585136152855626981 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 115585136152855626981 rfl
  have hBridge6 : (0 : Rat) ≤ q11EdgeS001G036082F03AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS001G036082F03AtanMagnitude = N3.frac (115585136152855626981) (2627336321875000000) := rfl
  have hInt8 : (2627336321875000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (2627336321875000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (115585136152855626981 : Int) * 2627336321875000000 = (115585136152855626981 : Int) * 2627336321875000000 := rfl
  have hBridge11 : q11EdgeS001G036082F03AtanArgument = q11EdgeS001G036082F03AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS001G036082F03AtanReduced_exact : q11AtanPArg082 q11EdgeS001G036082F03AtanMagnitude = q11EdgeS001G036082F03AtanReduced := by
  have hBridge1 : q11EdgeS001G036082F03AtanMagnitude = N3.frac (115585136152855626981) (2627336321875000000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (2627336321875000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2627336321874999999 rfl
  have hInt5 : (1 : Int) * 2627336321875000000 < (115585136152855626981 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 112957799830980626980 rfl
  have hBridge6 : (1 : Rat) < q11EdgeS001G036082F03AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (2627336321875000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (115585136152855626981 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (115585136152855626981 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) * 2627336321875000000 * (115585136152855626981 : Int) = (2627336321875000000 : Int) * 1 * (115585136152855626981 : Int) := rfl
  have hBridge12 : ((1 : Rat) / q11EdgeS001G036082F03AtanMagnitude) = N3.frac (2627336321875000000) (115585136152855626981) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS001G036082F03AtanReduced = N3.frac (2627336321875000000) (115585136152855626981) := rfl
  have hInt14 : (115585136152855626981 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (115585136152855626981 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (2627336321875000000 : Int) * 115585136152855626981 = (2627336321875000000 : Int) * 115585136152855626981 := rfl
  have hBridge17 : ((1 : Rat) / q11EdgeS001G036082F03AtanMagnitude) = q11EdgeS001G036082F03AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS001G036082F03AtanIndex_exact : atIdx q11EdgeS001G036082F03AtanReduced = q11EdgeS001G036082F03AtanIndex := by
  have hBridge1 : q11EdgeS001G036082F03AtanReduced = N3.frac (2627336321875000000) (115585136152855626981) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (115585136152855626981 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 115585136152855626980 rfl
  have hInt11 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt12 : (2627336321875000000 : Int) * 8 < (1 : Int) * 115585136152855626981 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 94566445577855626980 rfl
  have hBridge13 : q11EdgeS001G036082F03AtanReduced < ((1 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge9] using N3.lt hInt10 hInt11 hInt12
  simp only [atIdx, if_pos hBridge13, q11EdgeS001G036082F03AtanIndex]
theorem q11EdgeS001G036082F03AtanRatio_exact : (q11EdgeS001G036082F03AtanReduced - (q11EdgeS001G036082F03AtanIndex : Rat) / 4) / (1 + q11EdgeS001G036082F03AtanReduced * ((q11EdgeS001G036082F03AtanIndex : Rat) / 4)) = q11EdgeS001G036082F03AtanRatio := by
  have hBridge1 : q11EdgeS001G036082F03AtanReduced = N3.frac (2627336321875000000) (115585136152855626981) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge3 : (q11EdgeS001G036082F03AtanIndex : Rat) = (0 : Rat) := by simp only [q11EdgeS001G036082F03AtanIndex, Nat.cast_zero]
  have hBridge4 : (q11EdgeS001G036082F03AtanIndex : Rat) = N3.frac (0) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (0 : Int) * 1 * (1 : Int) = (0 : Int) * 1 * (4 : Int) := rfl
  have hBridge11 : ((q11EdgeS001G036082F03AtanIndex : Rat) / (4 : Rat)) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (115585136152855626981 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (115585136152855626981 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : ((2627336321875000000 : Int) * 1 - (0 : Int) * 115585136152855626981) * (115585136152855626981 : Int) = (2627336321875000000 : Int) * 115585136152855626981 * 1 := rfl
  have hBridge16 : (q11EdgeS001G036082F03AtanReduced - ((q11EdgeS001G036082F03AtanIndex : Rat) / (4 : Rat))) = N3.frac (2627336321875000000) (115585136152855626981) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (115585136152855626981 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (2627336321875000000 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 115585136152855626981 * 1 := rfl
  have hBridge22 : (q11EdgeS001G036082F03AtanReduced * ((q11EdgeS001G036082F03AtanIndex : Rat) / (4 : Rat))) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : ((1 : Int) * 1 + (0 : Int) * 1) * (1 : Int) = (1 : Int) * 1 * 1 := rfl
  have hBridge27 : ((1 : Rat) + (q11EdgeS001G036082F03AtanReduced * ((q11EdgeS001G036082F03AtanIndex : Rat) / (4 : Rat)))) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (115585136152855626981 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (115585136152855626981 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (2627336321875000000 : Int) * 1 * (115585136152855626981 : Int) = (2627336321875000000 : Int) * 115585136152855626981 * (1 : Int) := rfl
  have hBridge33 : ((q11EdgeS001G036082F03AtanReduced - ((q11EdgeS001G036082F03AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS001G036082F03AtanReduced * ((q11EdgeS001G036082F03AtanIndex : Rat) / (4 : Rat))))) = N3.frac (2627336321875000000) (115585136152855626981) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS001G036082F03AtanRatio = N3.frac (2627336321875000000) (115585136152855626981) := rfl
  have hInt35 : (115585136152855626981 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (115585136152855626981 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (2627336321875000000 : Int) * 115585136152855626981 = (2627336321875000000 : Int) * 115585136152855626981 := rfl
  have hBridge38 : ((q11EdgeS001G036082F03AtanReduced - ((q11EdgeS001G036082F03AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS001G036082F03AtanReduced * ((q11EdgeS001G036082F03AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS001G036082F03AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS001G036082F03AtanDown_exact : rdn q11EdgeS001G036082F03AtanRatio = q11EdgeS001G036082F03AtanDown := by
  have hBridge1 : q11EdgeS001G036082F03AtanRatio = N3.frac (2627336321875000000) (115585136152855626981) := rfl
  have hInt2 : 0 < (115585136152855626981 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : (24992719065 : Int) * 115585136152855626981 ≤ (2627336321875000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 21694343759432907235 rfl
  have hInt4 : (2627336321875000000 : Int) * 1099511627776 < ((24992719065 : Int)+1) * 115585136152855626981 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 93890792393422719745 rfl
  have hBridge5 : (rdn q11EdgeS001G036082F03AtanRatio) = N3.frac (24992719065) 1099511627776 := root129_rdn_cert (24992719065 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS001G036082F03AtanDown = N3.frac (24992719065) (1099511627776) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (24992719065 : Int) * 1099511627776 = (24992719065 : Int) * 1099511627776 := rfl
  have hBridge10 : (rdn q11EdgeS001G036082F03AtanRatio) = q11EdgeS001G036082F03AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS001G036082F03AtanUp_exact : rup q11EdgeS001G036082F03AtanRatio = q11EdgeS001G036082F03AtanUp := by
  have hBridge1 : q11EdgeS001G036082F03AtanRatio = N3.frac (2627336321875000000) (115585136152855626981) := rfl
  have hInt2 : 0 < (115585136152855626981 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : ((24992719066 : Int)-1) * 115585136152855626981 < (2627336321875000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 21694343759432907234 rfl
  have hInt4 : (2627336321875000000 : Int) * 1099511627776 ≤ (24992719066 : Int) * 115585136152855626981 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 93890792393422719746 rfl
  have hBridge5 : (rup q11EdgeS001G036082F03AtanRatio) = N3.frac (24992719066) 1099511627776 := root129_rup_cert (24992719066 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS001G036082F03AtanUp = N3.frac (12496359533) (549755813888) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (24992719066 : Int) * 549755813888 = (12496359533 : Int) * 1099511627776 := rfl
  have hBridge10 : (rup q11EdgeS001G036082F03AtanRatio) = q11EdgeS001G036082F03AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS001G036082F03AtanH0 : Rat := ((198799006388525362068630489132295190345430194847057587074996207374539864116330759836855138043586244113325002668137734747177 : Rat) / (77 * 2 ^ 400))
def q11EdgeS001G036082F03AtanH1 : Rat := ((164420032579289987707723174474073038530189075096536432439392875481858755434034863420763116469459157 : Rat) / (231 * 2 ^ 320))
def q11EdgeS001G036082F03AtanH2 : Rat := ((135997034297093022606912258069847806504891941599936012302393427076767552877 : Rat) / (385 * 2 ^ 240))
def q11EdgeS001G036082F03AtanH3 : Rat := ((16070060111622137020098515467569479139064302966311 : Rat) / (77 * 2 ^ 160))
def q11EdgeS001G036082F03AtanH4 : Rat := ((13292562291704562791499911 : Rat) / (99 * 2 ^ 80))
def q11EdgeS001G036082F03AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS001G036082F03AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS001G036082F03AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS001G036082F03AtanP1 : Rat := ((624636006262014474225 : Rat) / (1 * 2 ^ 80))
def q11EdgeS001G036082F03AtanP2 : Rat := ((390170140318959385456839475403403189350625 : Rat) / (1 * 2 ^ 160))
def q11EdgeS001G036082F03AtanP3 : Rat := ((243714318211524580781941312478719913581683640037142128550140625 : Rat) / (1 * 2 ^ 240))
def q11EdgeS001G036082F03AtanP4 : Rat := ((152232738396516456257753133722349459176246253326484426366514365022006207409187890625 : Rat) / (1 * 2 ^ 320))
def q11EdgeS001G036082F03AtanP5 : Rat := ((95090049734330064460911852840247677528218020428096709781245599351045048000433418692569508346346181640625 : Rat) / (1 * 2 ^ 400))
def q11EdgeS001G036082F03AtanP6 : Rat := ((59396668901308261935756115648528242528010124723766131203136453714498451188628086377175809341698230236985171326154707275390625 : Rat) / (1 * 2 ^ 480))
theorem q11EdgeS001G036082F03AtanH6_exact : hsum (-q11EdgeS001G036082F03AtanDown ^ 2) 6 0 = q11EdgeS001G036082F03AtanH6 := by
  have hBridge1 : q11EdgeS001G036082F03AtanDown = N3.frac (24992719065) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (24992719065 : Int) * (24992719065 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (624636006262014474225 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS001G036082F03AtanDown * q11EdgeS001G036082F03AtanDown) = N3.frac (624636006262014474225) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G036082F03AtanDown ^ 2) = (q11EdgeS001G036082F03AtanDown * q11EdgeS001G036082F03AtanDown) := pow_two q11EdgeS001G036082F03AtanDown
  have hBridge8 : (q11EdgeS001G036082F03AtanDown ^ 2) = N3.frac (624636006262014474225) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G036082F03AtanDown ^ 2)) = N3.frac (-624636006262014474225) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (624636006262014474225) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G036082F03AtanH6 = N3.frac (0) (1) := rfl
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge15 : (0 : Rat) = q11EdgeS001G036082F03AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS001G036082F03AtanH5_exact : hsum (-q11EdgeS001G036082F03AtanDown ^ 2) 5 1 = q11EdgeS001G036082F03AtanH5 := by
  have hBridge1 : q11EdgeS001G036082F03AtanDown = N3.frac (24992719065) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (24992719065 : Int) * (24992719065 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (624636006262014474225 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS001G036082F03AtanDown * q11EdgeS001G036082F03AtanDown) = N3.frac (624636006262014474225) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G036082F03AtanDown ^ 2) = (q11EdgeS001G036082F03AtanDown * q11EdgeS001G036082F03AtanDown) := pow_two q11EdgeS001G036082F03AtanDown
  have hBridge8 : (q11EdgeS001G036082F03AtanDown ^ 2) = N3.frac (624636006262014474225) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G036082F03AtanDown ^ 2)) = N3.frac (-624636006262014474225) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (624636006262014474225) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G036082F03AtanH5 = N3.frac (1) (11) := rfl
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G036082F03AtanH6 = N3.frac (0) (1) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (-624636006262014474225 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS001G036082F03AtanDown ^ 2)) * q11EdgeS001G036082F03AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS001G036082F03AtanDown ^ 2)) * q11EdgeS001G036082F03AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS001G036082F03AtanDown ^ 2)) * q11EdgeS001G036082F03AtanH6)) = q11EdgeS001G036082F03AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G036082F03AtanDown ^ 2) 5 0 q11EdgeS001G036082F03AtanH6 q11EdgeS001G036082F03AtanH5 q11EdgeS001G036082F03AtanH6_exact hBridge33
private theorem root158SharedFracBridge_c6e458768b3db23d : q11EdgeS001G036082F03AtanH4 = N3.frac (13292562291704562791499911) (((99 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS001G036082F03AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G036082F03AtanH4_exact : hsum (-q11EdgeS001G036082F03AtanDown ^ 2) 4 2 = q11EdgeS001G036082F03AtanH4 := by
  have hBridge1 : q11EdgeS001G036082F03AtanDown = N3.frac (24992719065) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (24992719065 : Int) * (24992719065 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (624636006262014474225 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS001G036082F03AtanDown * q11EdgeS001G036082F03AtanDown) = N3.frac (624636006262014474225) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G036082F03AtanDown ^ 2) = (q11EdgeS001G036082F03AtanDown * q11EdgeS001G036082F03AtanDown) := pow_two q11EdgeS001G036082F03AtanDown
  have hBridge8 : (q11EdgeS001G036082F03AtanDown ^ 2) = N3.frac (624636006262014474225) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G036082F03AtanDown ^ 2)) = N3.frac (-624636006262014474225) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (624636006262014474225) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G036082F03AtanH4 = N3.frac (13292562291704562791499911) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_c6e458768b3db23d
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G036082F03AtanH5 = N3.frac (1) (11) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-624636006262014474225 : Int) * (1 : Int) * (((11 * 2 ^ 80 : Nat) : Int) : Int) = (-624636006262014474225 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS001G036082F03AtanDown ^ 2)) * q11EdgeS001G036082F03AtanH5) = N3.frac (-624636006262014474225) (((11 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 80 : Nat) : Int) + (-624636006262014474225 : Int) * 9) * (((99 * 2 ^ 80 : Nat) : Int) : Int) = (13292562291704562791499911 : Int) * 9 * ((11 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS001G036082F03AtanDown ^ 2)) * q11EdgeS001G036082F03AtanH5)) = N3.frac (13292562291704562791499911) (((99 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (13292562291704562791499911 : Int) * ((99 * 2 ^ 80 : Nat) : Int) = (13292562291704562791499911 : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS001G036082F03AtanDown ^ 2)) * q11EdgeS001G036082F03AtanH5)) = q11EdgeS001G036082F03AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G036082F03AtanDown ^ 2) 4 1 q11EdgeS001G036082F03AtanH5 q11EdgeS001G036082F03AtanH4 q11EdgeS001G036082F03AtanH5_exact hBridge33
private theorem root158SharedFracBridge_69d9335b62252a39 : q11EdgeS001G036082F03AtanH3 = N3.frac (16070060111622137020098515467569479139064302966311) (((77 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS001G036082F03AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G036082F03AtanH3_exact : hsum (-q11EdgeS001G036082F03AtanDown ^ 2) 3 3 = q11EdgeS001G036082F03AtanH3 := by
  have hBridge1 : q11EdgeS001G036082F03AtanDown = N3.frac (24992719065) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (24992719065 : Int) * (24992719065 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (624636006262014474225 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS001G036082F03AtanDown * q11EdgeS001G036082F03AtanDown) = N3.frac (624636006262014474225) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G036082F03AtanDown ^ 2) = (q11EdgeS001G036082F03AtanDown * q11EdgeS001G036082F03AtanDown) := pow_two q11EdgeS001G036082F03AtanDown
  have hBridge8 : (q11EdgeS001G036082F03AtanDown ^ 2) = N3.frac (624636006262014474225) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G036082F03AtanDown ^ 2)) = N3.frac (-624636006262014474225) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (624636006262014474225) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G036082F03AtanH3 = N3.frac (16070060111622137020098515467569479139064302966311) (((77 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_69d9335b62252a39
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G036082F03AtanH4 = N3.frac (13292562291704562791499911) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_c6e458768b3db23d
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((11 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-624636006262014474225 : Int) * (13292562291704562791499911 : Int) * (((11 * 2 ^ 160 : Nat) : Int) : Int) = (-922557002542154306002527472804868164422143775 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS001G036082F03AtanDown ^ 2)) * q11EdgeS001G036082F03AtanH4) = N3.frac (-922557002542154306002527472804868164422143775) (((11 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((77 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 160 : Nat) : Int) + (-922557002542154306002527472804868164422143775 : Int) * 7) * (((77 * 2 ^ 160 : Nat) : Int) : Int) = (16070060111622137020098515467569479139064302966311 : Int) * 7 * ((11 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS001G036082F03AtanDown ^ 2)) * q11EdgeS001G036082F03AtanH4)) = N3.frac (16070060111622137020098515467569479139064302966311) (((77 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((77 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt31 : (((77 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt32 : (16070060111622137020098515467569479139064302966311 : Int) * ((77 * 2 ^ 160 : Nat) : Int) = (16070060111622137020098515467569479139064302966311 : Int) * ((77 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS001G036082F03AtanDown ^ 2)) * q11EdgeS001G036082F03AtanH4)) = q11EdgeS001G036082F03AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G036082F03AtanDown ^ 2) 3 2 q11EdgeS001G036082F03AtanH4 q11EdgeS001G036082F03AtanH3 q11EdgeS001G036082F03AtanH4_exact hBridge33
private theorem root158SharedFracBridge_d0b49fe5bfc4b0d4 : q11EdgeS001G036082F03AtanH2 = N3.frac (135997034297093022606912258069847806504891941599936012302393427076767552877) (((385 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS001G036082F03AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G036082F03AtanH2_exact : hsum (-q11EdgeS001G036082F03AtanDown ^ 2) 2 4 = q11EdgeS001G036082F03AtanH2 := by
  have hBridge1 : q11EdgeS001G036082F03AtanDown = N3.frac (24992719065) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (24992719065 : Int) * (24992719065 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (624636006262014474225 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS001G036082F03AtanDown * q11EdgeS001G036082F03AtanDown) = N3.frac (624636006262014474225) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G036082F03AtanDown ^ 2) = (q11EdgeS001G036082F03AtanDown * q11EdgeS001G036082F03AtanDown) := pow_two q11EdgeS001G036082F03AtanDown
  have hBridge8 : (q11EdgeS001G036082F03AtanDown ^ 2) = N3.frac (624636006262014474225) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G036082F03AtanDown ^ 2)) = N3.frac (-624636006262014474225) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (624636006262014474225) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G036082F03AtanH2 = N3.frac (135997034297093022606912258069847806504891941599936012302393427076767552877) (((385 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_d0b49fe5bfc4b0d4
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G036082F03AtanH3 = N3.frac (16070060111622137020098515467569479139064302966311) (((77 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_69d9335b62252a39
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((77 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt22 : (((77 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt23 : (-624636006262014474225 : Int) * (16070060111622137020098515467569479139064302966311 : Int) * (((77 * 2 ^ 240 : Nat) : Int) : Int) = (-10037938168514154200329897471383842764863691897329494594050084552833975 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((77 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS001G036082F03AtanDown ^ 2)) * q11EdgeS001G036082F03AtanH3) = N3.frac (-10037938168514154200329897471383842764863691897329494594050084552833975) (((77 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((77 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt27 : (((385 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt28 : ((1 : Int) * ((77 * 2 ^ 240 : Nat) : Int) + (-10037938168514154200329897471383842764863691897329494594050084552833975 : Int) * 5) * (((385 * 2 ^ 240 : Nat) : Int) : Int) = (135997034297093022606912258069847806504891941599936012302393427076767552877 : Int) * 5 * ((77 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS001G036082F03AtanDown ^ 2)) * q11EdgeS001G036082F03AtanH3)) = N3.frac (135997034297093022606912258069847806504891941599936012302393427076767552877) (((385 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((385 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt31 : (((385 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt32 : (135997034297093022606912258069847806504891941599936012302393427076767552877 : Int) * ((385 * 2 ^ 240 : Nat) : Int) = (135997034297093022606912258069847806504891941599936012302393427076767552877 : Int) * ((385 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS001G036082F03AtanDown ^ 2)) * q11EdgeS001G036082F03AtanH3)) = q11EdgeS001G036082F03AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G036082F03AtanDown ^ 2) 2 3 q11EdgeS001G036082F03AtanH3 q11EdgeS001G036082F03AtanH2 q11EdgeS001G036082F03AtanH3_exact hBridge33
private theorem root158SharedFracBridge_c289a15ad5a063f9 : q11EdgeS001G036082F03AtanH1 = N3.frac (164420032579289987707723174474073038530189075096536432439392875481858755434034863420763116469459157) (((231 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS001G036082F03AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G036082F03AtanH1_exact : hsum (-q11EdgeS001G036082F03AtanDown ^ 2) 1 5 = q11EdgeS001G036082F03AtanH1 := by
  have hBridge1 : q11EdgeS001G036082F03AtanDown = N3.frac (24992719065) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (24992719065 : Int) * (24992719065 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (624636006262014474225 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS001G036082F03AtanDown * q11EdgeS001G036082F03AtanDown) = N3.frac (624636006262014474225) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G036082F03AtanDown ^ 2) = (q11EdgeS001G036082F03AtanDown * q11EdgeS001G036082F03AtanDown) := pow_two q11EdgeS001G036082F03AtanDown
  have hBridge8 : (q11EdgeS001G036082F03AtanDown ^ 2) = N3.frac (624636006262014474225) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G036082F03AtanDown ^ 2)) = N3.frac (-624636006262014474225) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (624636006262014474225) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G036082F03AtanH1 = N3.frac (164420032579289987707723174474073038530189075096536432439392875481858755434034863420763116469459157) (((231 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_c289a15ad5a063f9
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G036082F03AtanH2 = N3.frac (135997034297093022606912258069847806504891941599936012302393427076767552877) (((385 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_d0b49fe5bfc4b0d4
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((385 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt22 : (((77 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt23 : (-624636006262014474225 : Int) * (135997034297093022606912258069847806504891941599936012302393427076767552877 : Int) * (((77 * 2 ^ 320 : Nat) : Int) : Int) = (-16989728873362878897832300327491431406391041641943615509776106817387817024819643668321408219065 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((385 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS001G036082F03AtanDown ^ 2)) * q11EdgeS001G036082F03AtanH2) = N3.frac (-16989728873362878897832300327491431406391041641943615509776106817387817024819643668321408219065) (((77 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((77 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt27 : (((231 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 231 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 230)
  have hInt28 : ((1 : Int) * ((77 * 2 ^ 320 : Nat) : Int) + (-16989728873362878897832300327491431406391041641943615509776106817387817024819643668321408219065 : Int) * 3) * (((231 * 2 ^ 320 : Nat) : Int) : Int) = (164420032579289987707723174474073038530189075096536432439392875481858755434034863420763116469459157 : Int) * 3 * ((77 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS001G036082F03AtanDown ^ 2)) * q11EdgeS001G036082F03AtanH2)) = N3.frac (164420032579289987707723174474073038530189075096536432439392875481858755434034863420763116469459157) (((231 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((231 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 231 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 230)
  have hInt31 : (((231 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 231 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 230)
  have hInt32 : (164420032579289987707723174474073038530189075096536432439392875481858755434034863420763116469459157 : Int) * ((231 * 2 ^ 320 : Nat) : Int) = (164420032579289987707723174474073038530189075096536432439392875481858755434034863420763116469459157 : Int) * ((231 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS001G036082F03AtanDown ^ 2)) * q11EdgeS001G036082F03AtanH2)) = q11EdgeS001G036082F03AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G036082F03AtanDown ^ 2) 1 4 q11EdgeS001G036082F03AtanH2 q11EdgeS001G036082F03AtanH1 q11EdgeS001G036082F03AtanH2_exact hBridge33
private theorem root158SharedFracBridge_13d0816c2a544a0e : q11EdgeS001G036082F03AtanH0 = N3.frac (198799006388525362068630489132295190345430194847057587074996207374539864116330759836855138043586244113325002668137734747177) (((77 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS001G036082F03AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G036082F03AtanH0_exact : hsum (-q11EdgeS001G036082F03AtanDown ^ 2) 0 6 = q11EdgeS001G036082F03AtanH0 := by
  have hBridge1 : q11EdgeS001G036082F03AtanDown = N3.frac (24992719065) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (24992719065 : Int) * (24992719065 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (624636006262014474225 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS001G036082F03AtanDown * q11EdgeS001G036082F03AtanDown) = N3.frac (624636006262014474225) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G036082F03AtanDown ^ 2) = (q11EdgeS001G036082F03AtanDown * q11EdgeS001G036082F03AtanDown) := pow_two q11EdgeS001G036082F03AtanDown
  have hBridge8 : (q11EdgeS001G036082F03AtanDown ^ 2) = N3.frac (624636006262014474225) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G036082F03AtanDown ^ 2)) = N3.frac (-624636006262014474225) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (624636006262014474225) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G036082F03AtanH0 = N3.frac (198799006388525362068630489132295190345430194847057587074996207374539864116330759836855138043586244113325002668137734747177) (((77 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_13d0816c2a544a0e
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G036082F03AtanH1 = N3.frac (164420032579289987707723174474073038530189075096536432439392875481858755434034863420763116469459157) (((231 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_c289a15ad5a063f9
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((231 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 231 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 230)
  have hInt22 : (((77 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt23 : (-624636006262014474225 : Int) * (164420032579289987707723174474073038530189075096536432439392875481858755434034863420763116469459157 : Int) * (((77 * 2 ^ 400 : Nat) : Int) : Int) = (-34234224166599334875287111936723977957151200792623412964563079090002778966012149627554158984368907239541573763822242775 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((231 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS001G036082F03AtanDown ^ 2)) * q11EdgeS001G036082F03AtanH1) = N3.frac (-34234224166599334875287111936723977957151200792623412964563079090002778966012149627554158984368907239541573763822242775) (((77 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((77 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt27 : (((77 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt28 : ((1 : Int) * ((77 * 2 ^ 400 : Nat) : Int) + (-34234224166599334875287111936723977957151200792623412964563079090002778966012149627554158984368907239541573763822242775 : Int) * 1) * (((77 * 2 ^ 400 : Nat) : Int) : Int) = (198799006388525362068630489132295190345430194847057587074996207374539864116330759836855138043586244113325002668137734747177 : Int) * 1 * ((77 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS001G036082F03AtanDown ^ 2)) * q11EdgeS001G036082F03AtanH1)) = N3.frac (198799006388525362068630489132295190345430194847057587074996207374539864116330759836855138043586244113325002668137734747177) (((77 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((77 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt31 : (((77 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt32 : (198799006388525362068630489132295190345430194847057587074996207374539864116330759836855138043586244113325002668137734747177 : Int) * ((77 * 2 ^ 400 : Nat) : Int) = (198799006388525362068630489132295190345430194847057587074996207374539864116330759836855138043586244113325002668137734747177 : Int) * ((77 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS001G036082F03AtanDown ^ 2)) * q11EdgeS001G036082F03AtanH1)) = q11EdgeS001G036082F03AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G036082F03AtanDown ^ 2) 0 5 q11EdgeS001G036082F03AtanH1 q11EdgeS001G036082F03AtanH0 q11EdgeS001G036082F03AtanH1_exact hBridge33
theorem q11EdgeS001G036082F03AtanP0_exact : (q11EdgeS001G036082F03AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS001G036082F03AtanP0 := by
  have hBridge1 : q11EdgeS001G036082F03AtanP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS001G036082F03AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_562effb8b71f9789 : q11EdgeS001G036082F03AtanP1 = N3.frac (624636006262014474225) (((1 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS001G036082F03AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G036082F03AtanP1_exact : (q11EdgeS001G036082F03AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS001G036082F03AtanP1 := by
  have hBridge1 : q11EdgeS001G036082F03AtanP1 = N3.frac (624636006262014474225) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_562effb8b71f9789
  have hBridge2 : q11EdgeS001G036082F03AtanP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS001G036082F03AtanDown = N3.frac (24992719065) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (24992719065 : Int) * (24992719065 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (624636006262014474225 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS001G036082F03AtanDown * q11EdgeS001G036082F03AtanDown) = N3.frac (624636006262014474225) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G036082F03AtanDown ^ 2) = (q11EdgeS001G036082F03AtanDown * q11EdgeS001G036082F03AtanDown) := pow_two q11EdgeS001G036082F03AtanDown
  have hBridge10 : (q11EdgeS001G036082F03AtanDown ^ 2) = N3.frac (624636006262014474225) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (624636006262014474225 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (624636006262014474225 : Int) * 1 * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G036082F03AtanP0 * (q11EdgeS001G036082F03AtanDown ^ 2)) = N3.frac (624636006262014474225) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (624636006262014474225 : Int) * ((1 * 2 ^ 80 : Nat) : Int) = (624636006262014474225 : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G036082F03AtanP0 * (q11EdgeS001G036082F03AtanDown ^ 2)) = q11EdgeS001G036082F03AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G036082F03AtanDown ^ 2) 0 q11EdgeS001G036082F03AtanP0 q11EdgeS001G036082F03AtanP1 q11EdgeS001G036082F03AtanP0_exact hBridge19
private theorem root158SharedFracBridge_3f228fb1d8f188b4 : q11EdgeS001G036082F03AtanP2 = N3.frac (390170140318959385456839475403403189350625) (((1 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS001G036082F03AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G036082F03AtanP2_exact : (q11EdgeS001G036082F03AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS001G036082F03AtanP2 := by
  have hBridge1 : q11EdgeS001G036082F03AtanP2 = N3.frac (390170140318959385456839475403403189350625) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_3f228fb1d8f188b4
  have hBridge2 : q11EdgeS001G036082F03AtanP1 = N3.frac (624636006262014474225) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_562effb8b71f9789
  have hBridge3 : q11EdgeS001G036082F03AtanDown = N3.frac (24992719065) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (24992719065 : Int) * (24992719065 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (624636006262014474225 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS001G036082F03AtanDown * q11EdgeS001G036082F03AtanDown) = N3.frac (624636006262014474225) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G036082F03AtanDown ^ 2) = (q11EdgeS001G036082F03AtanDown * q11EdgeS001G036082F03AtanDown) := pow_two q11EdgeS001G036082F03AtanDown
  have hBridge10 : (q11EdgeS001G036082F03AtanDown ^ 2) = N3.frac (624636006262014474225) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (624636006262014474225 : Int) * (624636006262014474225 : Int) * (((1 * 2 ^ 160 : Nat) : Int) : Int) = (390170140318959385456839475403403189350625 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G036082F03AtanP1 * (q11EdgeS001G036082F03AtanDown ^ 2)) = N3.frac (390170140318959385456839475403403189350625) (((1 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (390170140318959385456839475403403189350625 : Int) * ((1 * 2 ^ 160 : Nat) : Int) = (390170140318959385456839475403403189350625 : Int) * ((1 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G036082F03AtanP1 * (q11EdgeS001G036082F03AtanDown ^ 2)) = q11EdgeS001G036082F03AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G036082F03AtanDown ^ 2) 1 q11EdgeS001G036082F03AtanP1 q11EdgeS001G036082F03AtanP2 q11EdgeS001G036082F03AtanP1_exact hBridge19
private theorem root158SharedFracBridge_8381c0326d807645 : q11EdgeS001G036082F03AtanP3 = N3.frac (243714318211524580781941312478719913581683640037142128550140625) (((1 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS001G036082F03AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G036082F03AtanP3_exact : (q11EdgeS001G036082F03AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS001G036082F03AtanP3 := by
  have hBridge1 : q11EdgeS001G036082F03AtanP3 = N3.frac (243714318211524580781941312478719913581683640037142128550140625) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_8381c0326d807645
  have hBridge2 : q11EdgeS001G036082F03AtanP2 = N3.frac (390170140318959385456839475403403189350625) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_3f228fb1d8f188b4
  have hBridge3 : q11EdgeS001G036082F03AtanDown = N3.frac (24992719065) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (24992719065 : Int) * (24992719065 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (624636006262014474225 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS001G036082F03AtanDown * q11EdgeS001G036082F03AtanDown) = N3.frac (624636006262014474225) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G036082F03AtanDown ^ 2) = (q11EdgeS001G036082F03AtanDown * q11EdgeS001G036082F03AtanDown) := pow_two q11EdgeS001G036082F03AtanDown
  have hBridge10 : (q11EdgeS001G036082F03AtanDown ^ 2) = N3.frac (624636006262014474225) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (390170140318959385456839475403403189350625 : Int) * (624636006262014474225 : Int) * (((1 * 2 ^ 240 : Nat) : Int) : Int) = (243714318211524580781941312478719913581683640037142128550140625 : Int) * ((1 * 2 ^ 160 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G036082F03AtanP2 * (q11EdgeS001G036082F03AtanDown ^ 2)) = N3.frac (243714318211524580781941312478719913581683640037142128550140625) (((1 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (243714318211524580781941312478719913581683640037142128550140625 : Int) * ((1 * 2 ^ 240 : Nat) : Int) = (243714318211524580781941312478719913581683640037142128550140625 : Int) * ((1 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G036082F03AtanP2 * (q11EdgeS001G036082F03AtanDown ^ 2)) = q11EdgeS001G036082F03AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G036082F03AtanDown ^ 2) 2 q11EdgeS001G036082F03AtanP2 q11EdgeS001G036082F03AtanP3 q11EdgeS001G036082F03AtanP2_exact hBridge19
private theorem root158SharedFracBridge_e89e8b25d443458b : q11EdgeS001G036082F03AtanP4 = N3.frac (152232738396516456257753133722349459176246253326484426366514365022006207409187890625) (((1 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS001G036082F03AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G036082F03AtanP4_exact : (q11EdgeS001G036082F03AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS001G036082F03AtanP4 := by
  have hBridge1 : q11EdgeS001G036082F03AtanP4 = N3.frac (152232738396516456257753133722349459176246253326484426366514365022006207409187890625) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_e89e8b25d443458b
  have hBridge2 : q11EdgeS001G036082F03AtanP3 = N3.frac (243714318211524580781941312478719913581683640037142128550140625) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_8381c0326d807645
  have hBridge3 : q11EdgeS001G036082F03AtanDown = N3.frac (24992719065) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (24992719065 : Int) * (24992719065 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (624636006262014474225 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS001G036082F03AtanDown * q11EdgeS001G036082F03AtanDown) = N3.frac (624636006262014474225) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G036082F03AtanDown ^ 2) = (q11EdgeS001G036082F03AtanDown * q11EdgeS001G036082F03AtanDown) := pow_two q11EdgeS001G036082F03AtanDown
  have hBridge10 : (q11EdgeS001G036082F03AtanDown ^ 2) = N3.frac (624636006262014474225) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (243714318211524580781941312478719913581683640037142128550140625 : Int) * (624636006262014474225 : Int) * (((1 * 2 ^ 320 : Nat) : Int) : Int) = (152232738396516456257753133722349459176246253326484426366514365022006207409187890625 : Int) * ((1 * 2 ^ 240 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G036082F03AtanP3 * (q11EdgeS001G036082F03AtanDown ^ 2)) = N3.frac (152232738396516456257753133722349459176246253326484426366514365022006207409187890625) (((1 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (152232738396516456257753133722349459176246253326484426366514365022006207409187890625 : Int) * ((1 * 2 ^ 320 : Nat) : Int) = (152232738396516456257753133722349459176246253326484426366514365022006207409187890625 : Int) * ((1 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G036082F03AtanP3 * (q11EdgeS001G036082F03AtanDown ^ 2)) = q11EdgeS001G036082F03AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G036082F03AtanDown ^ 2) 3 q11EdgeS001G036082F03AtanP3 q11EdgeS001G036082F03AtanP4 q11EdgeS001G036082F03AtanP3_exact hBridge19
private theorem root158SharedFracBridge_ca1a5745e57896e3 : q11EdgeS001G036082F03AtanP5 = N3.frac (95090049734330064460911852840247677528218020428096709781245599351045048000433418692569508346346181640625) (((1 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS001G036082F03AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G036082F03AtanP5_exact : (q11EdgeS001G036082F03AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS001G036082F03AtanP5 := by
  have hBridge1 : q11EdgeS001G036082F03AtanP5 = N3.frac (95090049734330064460911852840247677528218020428096709781245599351045048000433418692569508346346181640625) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_ca1a5745e57896e3
  have hBridge2 : q11EdgeS001G036082F03AtanP4 = N3.frac (152232738396516456257753133722349459176246253326484426366514365022006207409187890625) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_e89e8b25d443458b
  have hBridge3 : q11EdgeS001G036082F03AtanDown = N3.frac (24992719065) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (24992719065 : Int) * (24992719065 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (624636006262014474225 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS001G036082F03AtanDown * q11EdgeS001G036082F03AtanDown) = N3.frac (624636006262014474225) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G036082F03AtanDown ^ 2) = (q11EdgeS001G036082F03AtanDown * q11EdgeS001G036082F03AtanDown) := pow_two q11EdgeS001G036082F03AtanDown
  have hBridge10 : (q11EdgeS001G036082F03AtanDown ^ 2) = N3.frac (624636006262014474225) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (152232738396516456257753133722349459176246253326484426366514365022006207409187890625 : Int) * (624636006262014474225 : Int) * (((1 * 2 ^ 400 : Nat) : Int) : Int) = (95090049734330064460911852840247677528218020428096709781245599351045048000433418692569508346346181640625 : Int) * ((1 * 2 ^ 320 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G036082F03AtanP4 * (q11EdgeS001G036082F03AtanDown ^ 2)) = N3.frac (95090049734330064460911852840247677528218020428096709781245599351045048000433418692569508346346181640625) (((1 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (95090049734330064460911852840247677528218020428096709781245599351045048000433418692569508346346181640625 : Int) * ((1 * 2 ^ 400 : Nat) : Int) = (95090049734330064460911852840247677528218020428096709781245599351045048000433418692569508346346181640625 : Int) * ((1 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G036082F03AtanP4 * (q11EdgeS001G036082F03AtanDown ^ 2)) = q11EdgeS001G036082F03AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G036082F03AtanDown ^ 2) 4 q11EdgeS001G036082F03AtanP4 q11EdgeS001G036082F03AtanP5 q11EdgeS001G036082F03AtanP4_exact hBridge19
private theorem root158SharedFracBridge_fbbe183ee5d9d0df : q11EdgeS001G036082F03AtanP6 = N3.frac (59396668901308261935756115648528242528010124723766131203136453714498451188628086377175809341698230236985171326154707275390625) (((1 * 2 ^ 480 : Nat) : Int)) := by simp only [q11EdgeS001G036082F03AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G036082F03AtanP6_exact : (q11EdgeS001G036082F03AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS001G036082F03AtanP6 := by
  have hBridge1 : q11EdgeS001G036082F03AtanP6 = N3.frac (59396668901308261935756115648528242528010124723766131203136453714498451188628086377175809341698230236985171326154707275390625) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_fbbe183ee5d9d0df
  have hBridge2 : q11EdgeS001G036082F03AtanP5 = N3.frac (95090049734330064460911852840247677528218020428096709781245599351045048000433418692569508346346181640625) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_ca1a5745e57896e3
  have hBridge3 : q11EdgeS001G036082F03AtanDown = N3.frac (24992719065) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (24992719065 : Int) * (24992719065 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (624636006262014474225 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS001G036082F03AtanDown * q11EdgeS001G036082F03AtanDown) = N3.frac (624636006262014474225) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G036082F03AtanDown ^ 2) = (q11EdgeS001G036082F03AtanDown * q11EdgeS001G036082F03AtanDown) := pow_two q11EdgeS001G036082F03AtanDown
  have hBridge10 : (q11EdgeS001G036082F03AtanDown ^ 2) = N3.frac (624636006262014474225) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (95090049734330064460911852840247677528218020428096709781245599351045048000433418692569508346346181640625 : Int) * (624636006262014474225 : Int) * (((1 * 2 ^ 480 : Nat) : Int) : Int) = (59396668901308261935756115648528242528010124723766131203136453714498451188628086377175809341698230236985171326154707275390625 : Int) * ((1 * 2 ^ 400 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G036082F03AtanP5 * (q11EdgeS001G036082F03AtanDown ^ 2)) = N3.frac (59396668901308261935756115648528242528010124723766131203136453714498451188628086377175809341698230236985171326154707275390625) (((1 * 2 ^ 480 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (59396668901308261935756115648528242528010124723766131203136453714498451188628086377175809341698230236985171326154707275390625 : Int) * ((1 * 2 ^ 480 : Nat) : Int) = (59396668901308261935756115648528242528010124723766131203136453714498451188628086377175809341698230236985171326154707275390625 : Int) * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G036082F03AtanP5 * (q11EdgeS001G036082F03AtanDown ^ 2)) = q11EdgeS001G036082F03AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G036082F03AtanDown ^ 2) 5 q11EdgeS001G036082F03AtanP5 q11EdgeS001G036082F03AtanP6 q11EdgeS001G036082F03AtanP5_exact hBridge19
def q11EdgeS001G036082F03AtanSeries : QI := ⟨((78085558754272077862130244548494232401259993789867674551503691180160385296025125251164208075387999524782960965058163554718325661954253101525069854501758844315 : Rat) / (1001 * 2 ^ 520)), ((78085558757396948161225163348031283046917616256142956055829321638037692850082098016243006129350415485130885957361774547352235140439520150371854447822359216741 : Rat) / (1001 * 2 ^ 520))⟩
def q11EdgeS001G036082F03AtanShifted : QI := ⟨((78085558754272077862130244548494232401259993789867674551503691180160385296025125251164208075387999524782960965058163554718325661954253101525069854501758844315 : Rat) / (1001 * 2 ^ 520)), ((78085558757396948161225163348031283046917616256142956055829321638037692850082098016243006129350415485130885957361774547352235140439520150371854447822359216741 : Rat) / (1001 * 2 ^ 520))⟩
def q11EdgeS001G036082F03AtanPositive : QI := ⟨((507250358112206093727065665284611326401225358521119022795624357723700133159234964137874774140957306963378157142838304749832480784478213013477874327575843115803704647340874923 : Rat) / (95462799072265625 * 2 ^ 520)), ((507250358112504104583338751350286480272513641794432208299635740045676406633076308739667168766660646562108686021341999381071856232489844778470081126919895552018816046590763861 : Rat) / (95462799072265625 * 2 ^ 520))⟩
def q11EdgeS001G036082F03AtanValue : QI := ⟨((212765051281 : Rat) / 137438953472), ((851060205125 : Rat) / 549755813888)⟩
private theorem root158SharedFracBridge_9de4413afb218af0 : q11EdgeS001G036082F03AtanSeries.lo = N3.frac (78085558754272077862130244548494232401259993789867674551503691180160385296025125251164208075387999524782960965058163554718325661954253101525069854501758844315) (((1001 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS001G036082F03AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_9eca0279dc7dca63 : q11EdgeS001G036082F03AtanSeries.hi = N3.frac (78085558757396948161225163348031283046917616256142956055829321638037692850082098016243006129350415485130885957361774547352235140439520150371854447822359216741) (((1001 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS001G036082F03AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G036082F03AtanSeries_exact : atser q11EdgeS001G036082F03AtanRatio = q11EdgeS001G036082F03AtanSeries := by
  refine q11Atser082_exact q11EdgeS001G036082F03AtanRatio q11EdgeS001G036082F03AtanDown q11EdgeS001G036082F03AtanUp q11EdgeS001G036082F03AtanH0 q11EdgeS001G036082F03AtanP6 q11EdgeS001G036082F03AtanSeries
    q11EdgeS001G036082F03AtanDown_exact q11EdgeS001G036082F03AtanUp_exact q11EdgeS001G036082F03AtanH0_exact q11EdgeS001G036082F03AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G036082F03AtanDown = N3.frac (24992719065) (1099511627776) := rfl
  have hBridge5 : q11EdgeS001G036082F03AtanUp = N3.frac (12496359533) (549755813888) := rfl
  have hBridge6 : q11EdgeS001G036082F03AtanH0 = N3.frac (198799006388525362068630489132295190345430194847057587074996207374539864116330759836855138043586244113325002668137734747177) (((77 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_13d0816c2a544a0e
  have hBridge7 : q11EdgeS001G036082F03AtanP6 = N3.frac (59396668901308261935756115648528242528010124723766131203136453714498451188628086377175809341698230236985171326154707275390625) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_fbbe183ee5d9d0df
  have hInt8 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt9 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt10 : (0 : Int) * 1099511627776 ≤ (24992719065 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 24992719065 rfl
  have hBridge11 : (0 : Rat) ≤ q11EdgeS001G036082F03AtanDown := by simpa only [hBridge1, hBridge4] using N3.le hInt8 hInt9 hInt10
  have hInt12 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((77 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt14 : (((77 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt15 : (24992719065 : Int) * (198799006388525362068630489132295190345430194847057587074996207374539864116330759836855138043586244113325002668137734747177 : Int) * (((77 * 2 ^ 440 : Nat) : Int) : Int) = (4968527717069554613808689064176989310954037166380720915642155296852356057502729159220505698225144724222841814725141831261683562829505 : Int) * 1099511627776 * ((77 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS001G036082F03AtanDown * q11EdgeS001G036082F03AtanH0) = N3.frac (4968527717069554613808689064176989310954037166380720915642155296852356057502729159220505698225144724222841814725141831261683562829505) (((77 * 2 ^ 440 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hInt17 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt19 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (24992719065 : Int) * (59396668901308261935756115648528242528010124723766131203136453714498451188628086377175809341698230236985171326154707275390625 : Int) * (((1 * 2 ^ 520 : Nat) : Int) : Int) = (1484484259247219601523785676759316646220742440696697645921919834546835507934997085593308630991066458320658759525478085661149478759765625 : Int) * 1099511627776 * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge21 : (q11EdgeS001G036082F03AtanDown * q11EdgeS001G036082F03AtanP6) = N3.frac (1484484259247219601523785676759316646220742440696697645921919834546835507934997085593308630991066458320658759525478085661149478759765625) (((1 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt23 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt26 : (13 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1484484259247219601523785676759316646220742440696697645921919834546835507934997085593308630991066458320658759525478085661149478759765625 : Int) * 1 * (((13 * 2 ^ 520 : Nat) : Int) : Int) = (1484484259247219601523785676759316646220742440696697645921919834546835507934997085593308630991066458320658759525478085661149478759765625 : Int) * ((1 * 2 ^ 520 : Nat) : Int) * (13 : Int) := rfl
  have hBridge28 : ((q11EdgeS001G036082F03AtanDown * q11EdgeS001G036082F03AtanP6) / (13 : Rat)) = N3.frac (1484484259247219601523785676759316646220742440696697645921919834546835507934997085593308630991066458320658759525478085661149478759765625) (((13 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge21 hBridge22).trans (N3.div hInt23 hInt26 hInt24 hInt25 hInt27)
  have hInt29 : (((77 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt30 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt31 : (((1001 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1001 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1000)
  have hInt32 : ((4968527717069554613808689064176989310954037166380720915642155296852356057502729159220505698225144724222841814725141831261683562829505 : Int) * ((13 * 2 ^ 520 : Nat) : Int) - (1484484259247219601523785676759316646220742440696697645921919834546835507934997085593308630991066458320658759525478085661149478759765625 : Int) * ((77 * 2 ^ 440 : Nat) : Int)) * (((1001 * 2 ^ 520 : Nat) : Int) : Int) = (78085558754272077862130244548494232401259993789867674551503691180160385296025125251164208075387999524782960965058163554718325661954253101525069854501758844315 : Int) * ((77 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge33 : ((q11EdgeS001G036082F03AtanDown * q11EdgeS001G036082F03AtanH0) - ((q11EdgeS001G036082F03AtanDown * q11EdgeS001G036082F03AtanP6) / (13 : Rat))) = N3.frac (78085558754272077862130244548494232401259993789867674551503691180160385296025125251164208075387999524782960965058163554718325661954253101525069854501758844315) (((1001 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge28).trans (N3.sub hInt29 hInt30 hInt31 hInt32)
  have hInt34 : (((77 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt35 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt36 : (((1001 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1001 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1000)
  have hInt37 : ((4968527717069554613808689064176989310954037166380720915642155296852356057502729159220505698225144724222841814725141831261683562829505 : Int) * ((13 * 2 ^ 520 : Nat) : Int) + (1484484259247219601523785676759316646220742440696697645921919834546835507934997085593308630991066458320658759525478085661149478759765625 : Int) * ((77 * 2 ^ 440 : Nat) : Int)) * (((1001 * 2 ^ 520 : Nat) : Int) : Int) = (78085558754272077862358855124418304219894656784088609315021685516027676733497100905684420743609989075964330494230787789299707110921176726716886874230762750565 : Int) * ((77 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge38 : ((q11EdgeS001G036082F03AtanDown * q11EdgeS001G036082F03AtanH0) + ((q11EdgeS001G036082F03AtanDown * q11EdgeS001G036082F03AtanP6) / (13 : Rat))) = N3.frac (78085558754272077862358855124418304219894656784088609315021685516027676733497100905684420743609989075964330494230787789299707110921176726716886874230762750565) (((1001 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge28).trans (N3.add hInt34 hInt35 hInt36 hInt37)
  have hInt39 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((12496359533 : Int) * 1099511627776 - (24992719065 : Int) * 549755813888) * (1099511627776 : Int) = (1 : Int) * 549755813888 * 1099511627776 := rfl
  have hBridge43 : (q11EdgeS001G036082F03AtanUp - q11EdgeS001G036082F03AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (((1001 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1001 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1000)
  have hInt45 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (((1001 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1001 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1000)
  have hInt47 : ((78085558754272077862358855124418304219894656784088609315021685516027676733497100905684420743609989075964330494230787789299707110921176726716886874230762750565 : Int) * 1099511627776 + (1 : Int) * ((1001 * 2 ^ 520 : Nat) : Int)) * (((1001 * 2 ^ 520 : Nat) : Int) : Int) = (78085558757396948161225163348031283046917616256142956055829321638037692850082098016243006129350415485130885957361774547352235140439520150371854447822359216741 : Int) * ((1001 * 2 ^ 520 : Nat) : Int) * 1099511627776 := rfl
  have hBridge48 : (((q11EdgeS001G036082F03AtanDown * q11EdgeS001G036082F03AtanH0) + ((q11EdgeS001G036082F03AtanDown * q11EdgeS001G036082F03AtanP6) / (13 : Rat))) + (q11EdgeS001G036082F03AtanUp - q11EdgeS001G036082F03AtanDown)) = N3.frac (78085558757396948161225163348031283046917616256142956055829321638037692850082098016243006129350415485130885957361774547352235140439520150371854447822359216741) (((1001 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge38 hBridge43).trans (N3.add hInt44 hInt45 hInt46 hInt47)
  have hInt49 : (2 : Nat) * 6 + 1 = 13 := rfl
  have hBridge50 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt49
  have hBridge51 : q11EdgeS001G036082F03AtanSeries.lo = N3.frac (78085558754272077862130244548494232401259993789867674551503691180160385296025125251164208075387999524782960965058163554718325661954253101525069854501758844315) (((1001 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_9de4413afb218af0
  have hBridge52 : q11EdgeS001G036082F03AtanSeries.hi = N3.frac (78085558757396948161225163348031283046917616256142956055829321638037692850082098016243006129350415485130885957361774547352235140439520150371854447822359216741) (((1001 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_9eca0279dc7dca63
  have hInt53 : (((1001 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1001 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1000)
  have hInt54 : (((1001 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1001 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1000)
  have hInt55 : (78085558754272077862130244548494232401259993789867674551503691180160385296025125251164208075387999524782960965058163554718325661954253101525069854501758844315 : Int) * ((1001 * 2 ^ 520 : Nat) : Int) = (78085558754272077862130244548494232401259993789867674551503691180160385296025125251164208075387999524782960965058163554718325661954253101525069854501758844315 : Int) * ((1001 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge56 : ((q11EdgeS001G036082F03AtanDown * q11EdgeS001G036082F03AtanH0) - ((q11EdgeS001G036082F03AtanDown * q11EdgeS001G036082F03AtanP6) / (13 : Rat))) = q11EdgeS001G036082F03AtanSeries.lo := by simpa only [hBridge33, hBridge51] using N3.eq hInt53 hInt54 hInt55
  have hInt57 : (((1001 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1001 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1000)
  have hInt58 : (((1001 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1001 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1000)
  have hInt59 : (78085558757396948161225163348031283046917616256142956055829321638037692850082098016243006129350415485130885957361774547352235140439520150371854447822359216741 : Int) * ((1001 * 2 ^ 520 : Nat) : Int) = (78085558757396948161225163348031283046917616256142956055829321638037692850082098016243006129350415485130885957361774547352235140439520150371854447822359216741 : Int) * ((1001 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge60 : (((q11EdgeS001G036082F03AtanDown * q11EdgeS001G036082F03AtanH0) + ((q11EdgeS001G036082F03AtanDown * q11EdgeS001G036082F03AtanP6) / (13 : Rat))) + (q11EdgeS001G036082F03AtanUp - q11EdgeS001G036082F03AtanDown)) = q11EdgeS001G036082F03AtanSeries.hi := by simpa only [hBridge48, hBridge52] using N3.eq hInt57 hInt58 hInt59
  simp only [q11QIFields082, q11AtserFinish082, abs_of_nonneg hBridge11, nAtan, hBridge50]
  exact ⟨hBridge56, hBridge60⟩
private theorem root158SharedFracBridge_d57d44f500eacba5 : q11EdgeS001G036082F03AtanShifted.lo = N3.frac (78085558754272077862130244548494232401259993789867674551503691180160385296025125251164208075387999524782960965058163554718325661954253101525069854501758844315) (((1001 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS001G036082F03AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_8db9bc09d4ffc4c6 : q11EdgeS001G036082F03AtanShifted.hi = N3.frac (78085558757396948161225163348031283046917616256142956055829321638037692850082098016243006129350415485130885957361774547352235140439520150371854447822359216741) (((1001 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS001G036082F03AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G036082F03AtanShifted_exact : atanS q11EdgeS001G036082F03AtanReduced = q11EdgeS001G036082F03AtanShifted := by
  refine q11AtanS082_exact q11EdgeS001G036082F03AtanReduced q11EdgeS001G036082F03AtanRatio q11EdgeS001G036082F03AtanIndex q11EdgeS001G036082F03AtanSeries q11EdgeS001G036082F03AtanShifted
    q11EdgeS001G036082F03AtanIndex_exact q11EdgeS001G036082F03AtanRatio_exact q11EdgeS001G036082F03AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G036082F03AtanSeries.lo = N3.frac (78085558754272077862130244548494232401259993789867674551503691180160385296025125251164208075387999524782960965058163554718325661954253101525069854501758844315) (((1001 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_9de4413afb218af0
  have hBridge5 : q11EdgeS001G036082F03AtanSeries.hi = N3.frac (78085558757396948161225163348031283046917616256142956055829321638037692850082098016243006129350415485130885957361774547352235140439520150371854447822359216741) (((1001 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_9eca0279dc7dca63
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (((1001 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1001 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1000)
  have hInt8 : (((1001 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1001 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1000)
  have hInt9 : ((0 : Int) * ((1001 * 2 ^ 520 : Nat) : Int) + (78085558754272077862130244548494232401259993789867674551503691180160385296025125251164208075387999524782960965058163554718325661954253101525069854501758844315 : Int) * 1) * (((1001 * 2 ^ 520 : Nat) : Int) : Int) = (78085558754272077862130244548494232401259993789867674551503691180160385296025125251164208075387999524782960965058163554718325661954253101525069854501758844315 : Int) * 1 * ((1001 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge10 : ((0 : Rat) + q11EdgeS001G036082F03AtanSeries.lo) = N3.frac (78085558754272077862130244548494232401259993789867674551503691180160385296025125251164208075387999524782960965058163554718325661954253101525069854501758844315) (((1001 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge4).trans (N3.add hInt6 hInt7 hInt8 hInt9)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1001 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1001 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1000)
  have hInt13 : (((1001 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1001 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1000)
  have hInt14 : ((0 : Int) * ((1001 * 2 ^ 520 : Nat) : Int) + (78085558757396948161225163348031283046917616256142956055829321638037692850082098016243006129350415485130885957361774547352235140439520150371854447822359216741 : Int) * 1) * (((1001 * 2 ^ 520 : Nat) : Int) : Int) = (78085558757396948161225163348031283046917616256142956055829321638037692850082098016243006129350415485130885957361774547352235140439520150371854447822359216741 : Int) * 1 * ((1001 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge15 : ((0 : Rat) + q11EdgeS001G036082F03AtanSeries.hi) = N3.frac (78085558757396948161225163348031283046917616256142956055829321638037692850082098016243006129350415485130885957361774547352235140439520150371854447822359216741) (((1001 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge5).trans (N3.add hInt11 hInt12 hInt13 hInt14)
  have hBridge16 : q11EdgeS001G036082F03AtanShifted.lo = N3.frac (78085558754272077862130244548494232401259993789867674551503691180160385296025125251164208075387999524782960965058163554718325661954253101525069854501758844315) (((1001 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_d57d44f500eacba5
  have hBridge17 : q11EdgeS001G036082F03AtanShifted.hi = N3.frac (78085558757396948161225163348031283046917616256142956055829321638037692850082098016243006129350415485130885957361774547352235140439520150371854447822359216741) (((1001 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_8db9bc09d4ffc4c6
  have hInt18 : (((1001 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1001 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1000)
  have hInt19 : (((1001 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1001 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1000)
  have hInt20 : (78085558754272077862130244548494232401259993789867674551503691180160385296025125251164208075387999524782960965058163554718325661954253101525069854501758844315 : Int) * ((1001 * 2 ^ 520 : Nat) : Int) = (78085558754272077862130244548494232401259993789867674551503691180160385296025125251164208075387999524782960965058163554718325661954253101525069854501758844315 : Int) * ((1001 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge21 : ((0 : Rat) + q11EdgeS001G036082F03AtanSeries.lo) = q11EdgeS001G036082F03AtanShifted.lo := by simpa only [hBridge10, hBridge16] using N3.eq hInt18 hInt19 hInt20
  have hInt22 : (((1001 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1001 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1000)
  have hInt23 : (((1001 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1001 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1000)
  have hInt24 : (78085558757396948161225163348031283046917616256142956055829321638037692850082098016243006129350415485130885957361774547352235140439520150371854447822359216741 : Int) * ((1001 * 2 ^ 520 : Nat) : Int) = (78085558757396948161225163348031283046917616256142956055829321638037692850082098016243006129350415485130885957361774547352235140439520150371854447822359216741 : Int) * ((1001 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge25 : ((0 : Rat) + q11EdgeS001G036082F03AtanSeries.hi) = q11EdgeS001G036082F03AtanShifted.hi := by simpa only [hBridge15, hBridge17] using N3.eq hInt22 hInt23 hInt24
  simp only [q11QIFields082, q11EdgeS001G036082F03AtanIndex, atTab, add, pt]
  exact ⟨hBridge21, hBridge25⟩
private theorem root158SharedFracBridge_2262e2641d578790 : q11EdgeS001G036082F03AtanPositive.lo = N3.frac (507250358112206093727065665284611326401225358521119022795624357723700133159234964137874774140957306963378157142838304749832480784478213013477874327575843115803704647340874923) (((95462799072265625 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS001G036082F03AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_82d09344d5665e35 : q11EdgeS001G036082F03AtanPositive.hi = N3.frac (507250358112504104583338751350286480272513641794432208299635740045676406633076308739667168766660646562108686021341999381071856232489844778470081126919895552018816046590763861) (((95462799072265625 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS001G036082F03AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G036082F03AtanPositive_exact : atanP q11EdgeS001G036082F03AtanMagnitude = q11EdgeS001G036082F03AtanPositive := by
  refine q11AtanP082_exact q11EdgeS001G036082F03AtanMagnitude q11EdgeS001G036082F03AtanReduced q11EdgeS001G036082F03AtanShifted q11EdgeS001G036082F03AtanPositive
    q11EdgeS001G036082F03AtanReduced_exact q11EdgeS001G036082F03AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G036082F03AtanMagnitude = N3.frac (115585136152855626981) (2627336321875000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (2627336321875000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2627336321874999999 rfl
  have hInt7 : (1 : Int) * 2627336321875000000 < (115585136152855626981 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 112957799830980626980 rfl
  have hBridge8 : (1 : Rat) < q11EdgeS001G036082F03AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS001G036082F03AtanShifted.lo = N3.frac (78085558754272077862130244548494232401259993789867674551503691180160385296025125251164208075387999524782960965058163554718325661954253101525069854501758844315) (((1001 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_d57d44f500eacba5
  have hBridge24 : q11EdgeS001G036082F03AtanShifted.hi = N3.frac (78085558757396948161225163348031283046917616256142956055829321638037692850082098016243006129350415485130885957361774547352235140439520150371854447822359216741) (((1001 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_8db9bc09d4ffc4c6
  have hInt25 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (((1001 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1001 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1000)
  have hInt32 : (((95462799072265625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt33 : ((157079632679489661923 : Int) * ((1001 * 2 ^ 520 : Nat) : Int) - (78085558757396948161225163348031283046917616256142956055829321638037692850082098016243006129350415485130885957361774547352235140439520150371854447822359216741 : Int) * 100000000000000000000) * (((95462799072265625 * 2 ^ 520 : Nat) : Int) : Int) = (507250358112206093727065665284611326401225358521119022795624357723700133159234964137874774140957306963378157142838304749832480784478213013477874327575843115803704647340874923 : Int) * 100000000000000000000 * ((1001 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS001G036082F03AtanShifted.hi) = N3.frac (507250358112206093727065665284611326401225358521119022795624357723700133159234964137874774140957306963378157142838304749832480784478213013477874327575843115803704647340874923) (((95462799072265625 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (((1001 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1001 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1000)
  have hInt42 : (((95462799072265625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt43 : ((314159265358979323847 : Int) * ((1001 * 2 ^ 520 : Nat) : Int) - (78085558754272077862130244548494232401259993789867674551503691180160385296025125251164208075387999524782960965058163554718325661954253101525069854501758844315 : Int) * 200000000000000000000) * (((95462799072265625 * 2 ^ 520 : Nat) : Int) : Int) = (507250358112504104583338751350286480272513641794432208299635740045676406633076308739667168766660646562108686021341999381071856232489844778470081126919895552018816046590763861 : Int) * 200000000000000000000 * ((1001 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS001G036082F03AtanShifted.lo) = N3.frac (507250358112504104583338751350286480272513641794432208299635740045676406633076308739667168766660646562108686021341999381071856232489844778470081126919895552018816046590763861) (((95462799072265625 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS001G036082F03AtanPositive.lo = N3.frac (507250358112206093727065665284611326401225358521119022795624357723700133159234964137874774140957306963378157142838304749832480784478213013477874327575843115803704647340874923) (((95462799072265625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_2262e2641d578790
  have hBridge46 : q11EdgeS001G036082F03AtanPositive.hi = N3.frac (507250358112504104583338751350286480272513641794432208299635740045676406633076308739667168766660646562108686021341999381071856232489844778470081126919895552018816046590763861) (((95462799072265625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_82d09344d5665e35
  have hInt47 : (((95462799072265625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt48 : (((95462799072265625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt49 : (507250358112206093727065665284611326401225358521119022795624357723700133159234964137874774140957306963378157142838304749832480784478213013477874327575843115803704647340874923 : Int) * ((95462799072265625 * 2 ^ 520 : Nat) : Int) = (507250358112206093727065665284611326401225358521119022795624357723700133159234964137874774140957306963378157142838304749832480784478213013477874327575843115803704647340874923 : Int) * ((95462799072265625 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS001G036082F03AtanShifted.hi) = q11EdgeS001G036082F03AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((95462799072265625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt52 : (((95462799072265625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt53 : (507250358112504104583338751350286480272513641794432208299635740045676406633076308739667168766660646562108686021341999381071856232489844778470081126919895552018816046590763861 : Int) * ((95462799072265625 * 2 ^ 520 : Nat) : Int) = (507250358112504104583338751350286480272513641794432208299635740045676406633076308739667168766660646562108686021341999381071856232489844778470081126919895552018816046590763861 : Int) * ((95462799072265625 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS001G036082F03AtanShifted.lo) = q11EdgeS001G036082F03AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS001G036082F03AtanValue_exact : atanI q11EdgeS001G036082F03AtanArgument = q11EdgeS001G036082F03AtanValue := by
  refine q11AtanI082_exact q11EdgeS001G036082F03AtanArgument q11EdgeS001G036082F03AtanMagnitude q11EdgeS001G036082F03AtanPositive q11EdgeS001G036082F03AtanValue
    q11EdgeS001G036082F03AtanMagnitude_exact q11EdgeS001G036082F03AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G036082F03AtanArgument = N3.frac (115585136152855626981) (2627336321875000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (2627336321875000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2627336321874999999 rfl
  have hInt7 : (0 : Int) * 2627336321875000000 ≤ (115585136152855626981 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 115585136152855626981 rfl
  have hBridge8 : (0 : Rat) ≤ q11EdgeS001G036082F03AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS001G036082F03AtanPositive.lo = N3.frac (507250358112206093727065665284611326401225358521119022795624357723700133159234964137874774140957306963378157142838304749832480784478213013477874327575843115803704647340874923) (((95462799072265625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_2262e2641d578790
  have hBridge10 : q11EdgeS001G036082F03AtanPositive.hi = N3.frac (507250358112504104583338751350286480272513641794432208299635740045676406633076308739667168766660646562108686021341999381071856232489844778470081126919895552018816046590763861) (((95462799072265625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_82d09344d5665e35
  have hInt11 : 0 < ((95462799072265625 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 95462799072265625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt12 : (1702120410248 : Int) * ((95462799072265625 * 2 ^ 520 : Nat) : Int) ≤ (507250358112206093727065665284611326401225358521119022795624357723700133159234964137874774140957306963378157142838304749832480784478213013477874327575843115803704647340874923 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 56124661110032678005868523598973454387635617545967424568696996092250511725545430686482919456907026986555699502427311723406208358463328365995301359777642488901416527748661248 rfl
  have hInt13 : (507250358112206093727065665284611326401225358521119022795624357723700133159234964137874774140957306963378157142838304749832480784478213013477874327575843115803704647340874923 : Int) * 1099511627776 < ((1702120410248 : Int)+1) * ((95462799072265625 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 271541738740371123182451765053469220749250251262943360858580469854172481294562492257332416784915979144248057578741451384616439021779799478642884251918895111098583472251338751 rfl
  have hBridge14 : (rdn q11EdgeS001G036082F03AtanPositive.lo) = N3.frac (1702120410248) 1099511627776 := root129_rdn_cert (1702120410248 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((95462799072265625 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 95462799072265625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt16 : ((1702120410250 : Int)-1) * ((95462799072265625 * 2 ^ 520 : Nat) : Int) < (507250358112504104583338751350286480272513641794432208299635740045676406633076308739667168766660646562108686021341999381071856232489844778470081126919895552018816046590763861 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 56124662935369317666980308405979111247923842896458593609422514619654477390743849866700754294606491244724961645296307764262065486709390422551218955256651967319828135344603135 rfl
  have hInt17 : (507250358112504104583338751350286480272513641794432208299635740045676406633076308739667168766660646562108686021341999381071856232489844778470081126919895552018816046590763861 : Int) * 1099511627776 ≤ (1702120410250 : Int) * ((95462799072265625 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 271541736915034483521339980246463563888962025912452191817854951326768515629364073077114581947216514886078795435872455343760581893533737422086966656439885632680171864655396864 rfl
  have hBridge18 : (rup q11EdgeS001G036082F03AtanPositive.hi) = N3.frac (1702120410250) 1099511627776 := root129_rup_cert (1702120410250 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS001G036082F03AtanValue.lo = N3.frac (212765051281) (137438953472) := rfl
  have hBridge20 : q11EdgeS001G036082F03AtanValue.hi = N3.frac (851060205125) (549755813888) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1702120410248 : Int) * 137438953472 = (212765051281 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn q11EdgeS001G036082F03AtanPositive.lo) = q11EdgeS001G036082F03AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1702120410250 : Int) * 549755813888 = (851060205125 : Int) * 1099511627776 := rfl
  have hBridge28 : (rup q11EdgeS001G036082F03AtanPositive.hi) = q11EdgeS001G036082F03AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS001G036082F03 : EV := ⟨⟨((5252396989135 : Rat) / 1099511627776), ((2626198494571 : Rat) / 549755813888)⟩, ⟨((3902837892195 : Rat) / 2199023255552), ((3902837892197 : Rat) / 2199023255552)⟩, ⟨((212765051281 : Rat) / 137438953472), ((851060205125 : Rat) / 549755813888)⟩⟩
theorem q11EdgeS001G036082F03AtU_exact : edge q11EdgeS001G036082F03U q11EdgeS001G036082Y = q11EdgeS001G036082F03 := by
  refine q11Edge082_exact q11EdgeS001G036082F03U q11EdgeS001G036082Y q11EdgeS001G036082F03LogArgument q11EdgeS001G036082F03AtanArgument q11EdgeS001G036082F03LogValue q11EdgeS001G036082F03AtanValue q11EdgeS001G036082F03
    q11EdgeS001G036082F03LogArgument_exact q11EdgeS001G036082F03AtanArgument_exact q11EdgeS001G036082F03LogValue_exact q11EdgeS001G036082F03AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G036082F03U = N3.frac (115585136152855626981) (19598645412518845000) := rfl
  have hBridge5 : q11EdgeS001G036082Y = N3.frac (525467264375000) (3919729082503769) := rfl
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
  have hInt17 : 0 < (19598645412518845000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 19598645412518844999 rfl
  have hInt18 : (0 : Int) * 19598645412518845000 ≤ (115585136152855626981 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 115585136152855626981 rfl
  have hBridge19 : (0 : Rat) ≤ q11EdgeS001G036082F03U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt21 : 0 < (3919729082503769 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 3919729082503768 rfl
  have hInt22 : (0 : Int) * 3919729082503769 ≤ (525467264375000 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 525467264375000 rfl
  have hBridge23 : (0 : Rat) ≤ q11EdgeS001G036082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS001G036082F03LogValue.lo = N3.frac (3902837892195) (1099511627776) := rfl
  have hBridge25 : q11EdgeS001G036082F03LogValue.hi = N3.frac (3902837892197) (1099511627776) := rfl
  have hInt26 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) * (3902837892195 : Int) * (2199023255552 : Int) = (3902837892195 : Int) * 2 * 1099511627776 := rfl
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS001G036082F03LogValue.lo) = N3.frac (3902837892195) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1 : Int) * (3902837892197 : Int) * (2199023255552 : Int) = (3902837892197 : Int) * 2 * 1099511627776 := rfl
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS001G036082F03LogValue.hi) = N3.frac (3902837892197) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS001G036082F03AtanValue.lo = N3.frac (212765051281) (137438953472) := rfl
  have hBridge37 : q11EdgeS001G036082F03AtanValue.hi = N3.frac (851060205125) (549755813888) := rfl
  have hInt38 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : ((3902837892195 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (1703814636643 : Int) * 2199023255552 * 1 := rfl
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G036082F03LogValue.lo) - (1 : Rat)) = N3.frac (1703814636643) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (19598645412518845000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt44 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (43097877039446460548450877440000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (115585136152855626981 : Int) * (1703814636643 : Int) * (43097877039446460548450877440000 : Int) = (196935646755609392991470462064783 : Int) * 19598645412518845000 * 2199023255552 := rfl
  have hBridge47 : (q11EdgeS001G036082F03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G036082F03LogValue.lo) - (1 : Rat))) = N3.frac (196935646755609392991470462064783) (43097877039446460548450877440000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (3919729082503769 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt50 : (67340432874135094606954496 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (525467264375000 : Int) * (212765051281 : Int) * (67340432874135094606954496 : Int) = (13975133681404207426796875 : Int) * 3919729082503769 * 137438953472 := rfl
  have hBridge52 : (q11EdgeS001G036082Y * q11EdgeS001G036082F03AtanValue.lo) = N3.frac (13975133681404207426796875) (67340432874135094606954496) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (43097877039446460548450877440000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (67340432874135094606954496 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt55 : (43097877039446460548450877440000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt56 : ((196935646755609392991470462064783 : Int) * 67340432874135094606954496 + (13975133681404207426796875 : Int) * 43097877039446460548450877440000) * (43097877039446460548450877440000 : Int) = (205879732311708085744620462064783 : Int) * 43097877039446460548450877440000 * 67340432874135094606954496 := rfl
  have hBridge57 : ((q11EdgeS001G036082F03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G036082F03LogValue.lo) - (1 : Rat))) + (q11EdgeS001G036082Y * q11EdgeS001G036082F03AtanValue.lo)) = N3.frac (205879732311708085744620462064783) (43097877039446460548450877440000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt59 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt60 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt61 : ((3902837892197 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (1703814636645 : Int) * 2199023255552 * 1 := rfl
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G036082F03LogValue.hi) - (1 : Rat)) = N3.frac (1703814636645) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (19598645412518845000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt64 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt65 : (8619575407889292109690175488000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt66 : (115585136152855626981 : Int) * (1703814636645 : Int) * (8619575407889292109690175488000 : Int) = (39387129351168112652755234663749 : Int) * 19598645412518845000 * 2199023255552 := rfl
  have hBridge67 : (q11EdgeS001G036082F03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G036082F03LogValue.hi) - (1 : Rat))) = N3.frac (39387129351168112652755234663749) (8619575407889292109690175488000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (3919729082503769 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : (269361731496540378427817984 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt71 : (525467264375000 : Int) * (851060205125 : Int) * (269361731496540378427817984 : Int) = (55900534725682513115234375 : Int) * 3919729082503769 * 549755813888 := rfl
  have hBridge72 : (q11EdgeS001G036082Y * q11EdgeS001G036082F03AtanValue.hi) = N3.frac (55900534725682513115234375) (269361731496540378427817984) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (8619575407889292109690175488000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (269361731496540378427817984 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (8619575407889292109690175488000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : ((39387129351168112652755234663749 : Int) * 269361731496540378427817984 + (55900534725682513115234375 : Int) * 8619575407889292109690175488000) * (8619575407889292109690175488000 : Int) = (41175946462389953072442734663749 : Int) * 8619575407889292109690175488000 * 269361731496540378427817984 := rfl
  have hBridge77 : ((q11EdgeS001G036082F03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G036082F03LogValue.hi) - (1 : Rat))) + (q11EdgeS001G036082Y * q11EdgeS001G036082F03AtanValue.hi)) = N3.frac (41175946462389953072442734663749) (8619575407889292109690175488000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (43097877039446460548450877440000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt79 : (5252396989135 : Int) * 43097877039446460548450877440000 ≤ (205879732311708085744620462064783 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 34263768292675825861917679812608 rfl
  have hInt80 : (205879732311708085744620462064783 : Int) * 1099511627776 < ((5252396989135 : Int)+1) * 43097877039446460548450877440000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 8834108746770634686533197627391 rfl
  have hBridge81 : (rdn ((q11EdgeS001G036082F03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G036082F03LogValue.lo) - (1 : Rat))) + (q11EdgeS001G036082Y * q11EdgeS001G036082F03AtanValue.lo))) = N3.frac (5252396989135) 1099511627776 := root129_rdn_cert (5252396989135 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (8619575407889292109690175488000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt83 : ((5252396989142 : Int)-1) * 8619575407889292109690175488000 < (41175946462389953072442734663749 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 8281211159237995164402632884223 rfl
  have hInt84 : (41175946462389953072442734663749 : Int) * 1099511627776 ≤ (5252396989142 : Int) * 8619575407889292109690175488000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 338364248651296945287542603776 rfl
  have hBridge85 : (rup ((q11EdgeS001G036082F03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G036082F03LogValue.hi) - (1 : Rat))) + (q11EdgeS001G036082Y * q11EdgeS001G036082F03AtanValue.hi))) = N3.frac (5252396989142) 1099511627776 := root129_rup_cert (5252396989142 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS001G036082F03.g.lo = N3.frac (5252396989135) (1099511627776) := rfl
  have hInt87 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (5252396989135 : Int) * 1099511627776 = (5252396989135 : Int) * 1099511627776 := rfl
  have hBridge90 : (rdn ((q11EdgeS001G036082F03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G036082F03LogValue.lo) - (1 : Rat))) + (q11EdgeS001G036082Y * q11EdgeS001G036082F03AtanValue.lo))) = q11EdgeS001G036082F03.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS001G036082F03.g.hi = N3.frac (2626198494571) (549755813888) := rfl
  have hInt92 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (5252396989142 : Int) * 549755813888 = (2626198494571 : Int) * 1099511627776 := rfl
  have hBridge95 : (rup ((q11EdgeS001G036082F03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G036082F03LogValue.hi) - (1 : Rat))) + (q11EdgeS001G036082Y * q11EdgeS001G036082F03AtanValue.hi))) = q11EdgeS001G036082F03.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS001G036082F03.l.lo = N3.frac (3902837892195) (2199023255552) := rfl
  have hInt97 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (3902837892195 : Int) * 2199023255552 = (3902837892195 : Int) * 2199023255552 := rfl
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS001G036082F03LogValue.lo) = q11EdgeS001G036082F03.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS001G036082F03.l.hi = N3.frac (3902837892197) (2199023255552) := rfl
  have hInt102 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (3902837892197 : Int) * 2199023255552 = (3902837892197 : Int) * 2199023255552 := rfl
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS001G036082F03LogValue.hi) = q11EdgeS001G036082F03.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS001G036082F03.a.lo = N3.frac (212765051281) (137438953472) := rfl
  have hInt107 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (212765051281 : Int) * 137438953472 = (212765051281 : Int) * 137438953472 := rfl
  have hBridge110 : q11EdgeS001G036082F03AtanValue.lo = q11EdgeS001G036082F03.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS001G036082F03.a.hi = N3.frac (851060205125) (549755813888) := rfl
  have hInt112 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt113 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt114 : (851060205125 : Int) * 549755813888 = (851060205125 : Int) * 549755813888 := rfl
  have hBridge115 : q11EdgeS001G036082F03AtanValue.hi = q11EdgeS001G036082F03.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS001G036082F03_exact : edge (q11EdgeS001G036082X + frequencyEdge 3) q11EdgeS001G036082Y = q11EdgeS001G036082F03 := by
  rw [q11EdgeS001G036082F03U_exact]
  exact q11EdgeS001G036082F03AtU_exact

end Li2Lean.P0.Q11Data
end
