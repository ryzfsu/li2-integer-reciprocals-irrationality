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
def q11EdgeS001G036082F02U : Rat := ((95986490740336781981 : Rat) / 19598645412518845000)
def q11EdgeS001G036082F02LogArgument : Rat := ((9220309300793002442204939758982726284361 : Rat) / 384106902005645968101847480134025000000)
def q11EdgeS001G036082F02AtanArgument : Rat := ((95986490740336781981 : Rat) / 2627336321875000000)
theorem q11EdgeS001G036082F02U_exact : q11EdgeS001G036082X + frequencyEdge 2 = q11EdgeS001G036082F02U := by
  have hBridge1 : q11EdgeS001G036082X = N3.frac (46989877209039669481) (19598645412518845000) := rfl
  have hBridge2 : frequencyEdge 2 = N3.frac (5) (2) := by simp only [frequencyEdge, frequencyEdge2Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (19598645412518845000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (19598645412518845000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((46989877209039669481 : Int) * 2 + (5 : Int) * 19598645412518845000) * (19598645412518845000 : Int) = (95986490740336781981 : Int) * 19598645412518845000 * 2 := rfl
  have hBridge7 : (q11EdgeS001G036082X + frequencyEdge 2) = N3.frac (95986490740336781981) (19598645412518845000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge2).trans (N3.add hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS001G036082F02U = N3.frac (95986490740336781981) (19598645412518845000) := rfl
  have hInt9 : (19598645412518845000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (19598645412518845000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (95986490740336781981 : Int) * 19598645412518845000 = (95986490740336781981 : Int) * 19598645412518845000 := rfl
  have hBridge12 : (q11EdgeS001G036082X + frequencyEdge 2) = q11EdgeS001G036082F02U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS001G036082F02LogArgument_exact : q11EdgeS001G036082F02U ^ 2 + q11EdgeS001G036082Y ^ 2 = q11EdgeS001G036082F02LogArgument := by
  have hBridge1 : q11EdgeS001G036082F02U = N3.frac (95986490740336781981) (19598645412518845000) := rfl
  have hInt2 : (19598645412518845000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (19598645412518845000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (384106902005645968101847480134025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (95986490740336781981 : Int) * (95986490740336781981 : Int) * (384106902005645968101847480134025000000 : Int) = (9213406404644758788601424133982726284361 : Int) * 19598645412518845000 * 19598645412518845000 := rfl
  have hBridge6 : (q11EdgeS001G036082F02U * q11EdgeS001G036082F02U) = N3.frac (9213406404644758788601424133982726284361) (384106902005645968101847480134025000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G036082F02U ^ 2) = (q11EdgeS001G036082F02U * q11EdgeS001G036082F02U) := pow_two q11EdgeS001G036082F02U
  have hBridge8 : (q11EdgeS001G036082F02U ^ 2) = N3.frac (9213406404644758788601424133982726284361) (384106902005645968101847480134025000000) := hBridge7.trans hBridge6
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
  have hInt20 : ((9213406404644758788601424133982726284361 : Int) * 15364276080225838724073899205361 + (276115845929746144140625000000 : Int) * 384106902005645968101847480134025000000) * (384106902005645968101847480134025000000 : Int) = (9220309300793002442204939758982726284361 : Int) * 384106902005645968101847480134025000000 * 15364276080225838724073899205361 := rfl
  have hBridge21 : ((q11EdgeS001G036082F02U ^ 2) + (q11EdgeS001G036082Y ^ 2)) = N3.frac (9220309300793002442204939758982726284361) (384106902005645968101847480134025000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS001G036082F02LogArgument = N3.frac (9220309300793002442204939758982726284361) (384106902005645968101847480134025000000) := rfl
  have hInt23 : (384106902005645968101847480134025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (384106902005645968101847480134025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (9220309300793002442204939758982726284361 : Int) * 384106902005645968101847480134025000000 = (9220309300793002442204939758982726284361 : Int) * 384106902005645968101847480134025000000 := rfl
  have hBridge26 : ((q11EdgeS001G036082F02U ^ 2) + (q11EdgeS001G036082Y ^ 2)) = q11EdgeS001G036082F02LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS001G036082F02AtanArgument_exact : q11EdgeS001G036082F02U / q11EdgeS001G036082Y = q11EdgeS001G036082F02AtanArgument := by
  have hBridge1 : q11EdgeS001G036082F02U = N3.frac (95986490740336781981) (19598645412518845000) := rfl
  have hBridge2 : q11EdgeS001G036082Y = N3.frac (525467264375000) (3919729082503769) := rfl
  have hInt3 : (19598645412518845000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3919729082503769 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2627336321875000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (525467264375000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (95986490740336781981 : Int) * 3919729082503769 * (2627336321875000000 : Int) = (95986490740336781981 : Int) * 19598645412518845000 * (525467264375000 : Int) := rfl
  have hBridge8 : (q11EdgeS001G036082F02U / q11EdgeS001G036082Y) = N3.frac (95986490740336781981) (2627336321875000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS001G036082F02AtanArgument = N3.frac (95986490740336781981) (2627336321875000000) := rfl
  have hInt10 : (2627336321875000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (2627336321875000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (95986490740336781981 : Int) * 2627336321875000000 = (95986490740336781981 : Int) * 2627336321875000000 := rfl
  have hBridge13 : (q11EdgeS001G036082F02U / q11EdgeS001G036082Y) = q11EdgeS001G036082F02AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS001G036082F02LogK : Int := 5
def q11EdgeS001G036082F02LogDown : Rat := ((103098712101 : Rat) / 137438953472)
def q11EdgeS001G036082F02LogUp : Rat := ((824789696809 : Rat) / 1099511627776)
def q11EdgeS001G036082F02LogY : Rat := ((-34340241371 : Rat) / 240537665573)
theorem q11EdgeS001G036082F02LogK_exact : logRed q11EdgeS001G036082F02LogArgument = q11EdgeS001G036082F02LogK := by
  have hBridge1 : q11EdgeS001G036082F02LogArgument = N3.frac (9220309300793002442204939758982726284361) (384106902005645968101847480134025000000) := rfl
  have hInt2 : (384106902005645968101847480134025000000 : Nat) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.natNe0 _ rfl
  have hInt3 : (-102806760257169153627957006704270970759 : Int) * 9220309300793002442204939758982726284361 + (2467828937293191017346832488450119691142 : Int) * 384106902005645968101847480134025000000 = 1 := rfl
  have hBridge4 : q11EdgeS001G036082F02LogArgument.num = (9220309300793002442204939758982726284361 : Int) ∧ q11EdgeS001G036082F02LogArgument.den = (384106902005645968101847480134025000000 : Nat) := N3.canonical hInt2 (-102806760257169153627957006704270970759) (2467828937293191017346832488450119691142) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 132 ≤ 9220309300793002442204939758982726284361 := Nat.le_of_ble_eq_true rfl
  have hInt6 : (9220309300793002442204939758982726284361 : Nat) < 2 ^ (132 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge7 : Nat.log2 9220309300793002442204939758982726284361 = 132 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 128 ≤ 384106902005645968101847480134025000000 := Nat.le_of_ble_eq_true rfl
  have hInt9 : (384106902005645968101847480134025000000 : Nat) < 2 ^ (128 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge10 : Nat.log2 384106902005645968101847480134025000000 = 128 := N3.log2 hInt8 hInt9
  have hBridge11 : (16 : Rat) = N3.frac (16) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (16 : Int)
  have hInt12 : 0 ≤ (4 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 4 rfl
  have hInt13 : ((2 : Int) ^ 4) = 16 := rfl
  have hBridge14 : pow2z (4 : Int) = (16 : Rat) := by rw [root129_pow2z_nonneg _ hInt12]; exact_mod_cast hInt13
  have hBridge15 : pow2z (4 : Int) = (16 : Rat) := hBridge14
  have hBridge16 : pow2z (4 : Int) = N3.frac (16) (1) := hBridge15.trans hBridge11
  have hInt17 : (384106902005645968101847480134025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (6145710432090335489629559682144400000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (16 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (9220309300793002442204939758982726284361 : Int) * 1 * (6145710432090335489629559682144400000000 : Int) = (9220309300793002442204939758982726284361 : Int) * 384106902005645968101847480134025000000 * (16 : Int) := rfl
  have hBridge22 : (q11EdgeS001G036082F02LogArgument / pow2z (4 : Int)) = N3.frac (9220309300793002442204939758982726284361) (6145710432090335489629559682144400000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt40 : 0 < (6145710432090335489629559682144400000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 6145710432090335489629559682144399999999 rfl
  have hInt41 : (4 : Int) * 6145710432090335489629559682144400000000 < (9220309300793002442204939758982726284361 : Int) * 3 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 3078086174017665368096580548370578853082 rfl
  have hBridge42 : ((4 : Rat) / (3 : Rat)) < (q11EdgeS001G036082F02LogArgument / pow2z (4 : Int)) := by simpa only [hBridge30, hBridge22] using N3.lt hInt39 hInt40 hInt41
  have hInt43 : (132 : Int) - 128 = 4 := rfl
  have he : (Nat.log2 q11EdgeS001G036082F02LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS001G036082F02LogArgument.den : Int) = 4 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 9220309300793002442204939758982726284361 : Int) - (Nat.log2 384106902005645968101847480134025000000 : Int)) = 4
    rw [hBridge7, hBridge10]
    exact hInt43
  exact root129_logRed_upper q11EdgeS001G036082F02LogArgument (4) he hBridge42
theorem q11EdgeS001G036082F02LogDown_exact : rdn (q11EdgeS001G036082F02LogArgument / pow2z q11EdgeS001G036082F02LogK) = q11EdgeS001G036082F02LogDown := by
  have hBridge1 : (32 : Rat) = N3.frac (32) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (32 : Int)
  have hInt2 : 0 ≤ (5 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 5 rfl
  have hInt3 : ((2 : Int) ^ 5) = 32 := rfl
  have hBridge4 : pow2z (5 : Int) = (32 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (5 : Int) = (32 : Rat) := hBridge4
  have hBridge6 : pow2z (5 : Int) = N3.frac (32) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS001G036082F02LogK = pow2z (5 : Int) := by simp only [q11EdgeS001G036082F02LogK]
  have hBridge8 : pow2z q11EdgeS001G036082F02LogK = N3.frac (32) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G036082F02LogArgument = N3.frac (9220309300793002442204939758982726284361) (384106902005645968101847480134025000000) := rfl
  have hInt10 : (384106902005645968101847480134025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (12291420864180670979259119364288800000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (32 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9220309300793002442204939758982726284361 : Int) * 1 * (12291420864180670979259119364288800000000 : Int) = (9220309300793002442204939758982726284361 : Int) * 384106902005645968101847480134025000000 * (32 : Int) := rfl
  have hBridge15 : (q11EdgeS001G036082F02LogArgument / pow2z q11EdgeS001G036082F02LogK) = N3.frac (9220309300793002442204939758982726284361) (12291420864180670979259119364288800000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (12291420864180670979259119364288800000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : (824789696808 : Int) * 12291420864180670979259119364288800000000 ≤ (9220309300793002442204939758982726284361 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 6005558541963160046277440233872962011136 rfl
  have hInt18 : (9220309300793002442204939758982726284361 : Int) * 1099511627776 < ((824789696808 : Int)+1) * 12291420864180670979259119364288800000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 6285862322217510932981679130415837988863 rfl
  have hBridge19 : (rdn (q11EdgeS001G036082F02LogArgument / pow2z q11EdgeS001G036082F02LogK)) = N3.frac (824789696808) 1099511627776 := root129_rdn_cert (824789696808 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS001G036082F02LogDown = N3.frac (103098712101) (137438953472) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (824789696808 : Int) * 137438953472 = (103098712101 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn (q11EdgeS001G036082F02LogArgument / pow2z q11EdgeS001G036082F02LogK)) = q11EdgeS001G036082F02LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS001G036082F02LogUp_exact : rup (q11EdgeS001G036082F02LogArgument / pow2z q11EdgeS001G036082F02LogK) = q11EdgeS001G036082F02LogUp := by
  have hBridge1 : (32 : Rat) = N3.frac (32) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (32 : Int)
  have hInt2 : 0 ≤ (5 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 5 rfl
  have hInt3 : ((2 : Int) ^ 5) = 32 := rfl
  have hBridge4 : pow2z (5 : Int) = (32 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (5 : Int) = (32 : Rat) := hBridge4
  have hBridge6 : pow2z (5 : Int) = N3.frac (32) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS001G036082F02LogK = pow2z (5 : Int) := by simp only [q11EdgeS001G036082F02LogK]
  have hBridge8 : pow2z q11EdgeS001G036082F02LogK = N3.frac (32) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G036082F02LogArgument = N3.frac (9220309300793002442204939758982726284361) (384106902005645968101847480134025000000) := rfl
  have hInt10 : (384106902005645968101847480134025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (12291420864180670979259119364288800000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (32 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9220309300793002442204939758982726284361 : Int) * 1 * (12291420864180670979259119364288800000000 : Int) = (9220309300793002442204939758982726284361 : Int) * 384106902005645968101847480134025000000 * (32 : Int) := rfl
  have hBridge15 : (q11EdgeS001G036082F02LogArgument / pow2z q11EdgeS001G036082F02LogK) = N3.frac (9220309300793002442204939758982726284361) (12291420864180670979259119364288800000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (12291420864180670979259119364288800000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : ((824789696809 : Int)-1) * 12291420864180670979259119364288800000000 < (9220309300793002442204939758982726284361 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 6005558541963160046277440233872962011135 rfl
  have hInt18 : (9220309300793002442204939758982726284361 : Int) * 1099511627776 ≤ (824789696809 : Int) * 12291420864180670979259119364288800000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 6285862322217510932981679130415837988864 rfl
  have hBridge19 : (rup (q11EdgeS001G036082F02LogArgument / pow2z q11EdgeS001G036082F02LogK)) = N3.frac (824789696809) 1099511627776 := root129_rup_cert (824789696809 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS001G036082F02LogUp = N3.frac (824789696809) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (824789696809 : Int) * 1099511627776 = (824789696809 : Int) * 1099511627776 := rfl
  have hBridge24 : (rup (q11EdgeS001G036082F02LogArgument / pow2z q11EdgeS001G036082F02LogK)) = q11EdgeS001G036082F02LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS001G036082F02LogY_exact : logCoordinate q11EdgeS001G036082F02LogDown = q11EdgeS001G036082F02LogY := by
  have hBridge1 : q11EdgeS001G036082F02LogDown = N3.frac (103098712101) (137438953472) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((103098712101 : Int) * 1 - (1 : Int) * 137438953472) * (137438953472 : Int) = (-34340241371 : Int) * 137438953472 * 1 := rfl
  have hBridge7 : (q11EdgeS001G036082F02LogDown - (1 : Rat)) = N3.frac (-34340241371) (137438953472) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : ((103098712101 : Int) * 1 + (1 : Int) * 137438953472) * (137438953472 : Int) = (240537665573 : Int) * 137438953472 * 1 := rfl
  have hBridge13 : (q11EdgeS001G036082F02LogDown + (1 : Rat)) = N3.frac (240537665573) (137438953472) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (240537665573 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (240537665573 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (-34340241371 : Int) * 137438953472 * (240537665573 : Int) = (-34340241371 : Int) * 137438953472 * (240537665573 : Int) := rfl
  have hBridge19 : ((q11EdgeS001G036082F02LogDown - (1 : Rat)) / (q11EdgeS001G036082F02LogDown + (1 : Rat))) = N3.frac (-34340241371) (240537665573) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS001G036082F02LogDown = ((q11EdgeS001G036082F02LogDown - (1 : Rat)) / (q11EdgeS001G036082F02LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS001G036082F02LogDown = N3.frac (-34340241371) (240537665573) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS001G036082F02LogY = N3.frac (-34340241371) (240537665573) := rfl
  have hInt23 : (240537665573 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (240537665573 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (-34340241371 : Int) * 240537665573 = (-34340241371 : Int) * 240537665573 := rfl
  have hBridge26 : logCoordinate q11EdgeS001G036082F02LogDown = q11EdgeS001G036082F02LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS001G036082F02LogH0 : Rat := ((2262096359576178853423928550528304081548485370679584766741922229704653873352210168574463220147896626696238204125840652 : Rat) / 2246643466475258324317427311585520011014512914296809406892650718329708494810592588887127518437748452357245122625478785)
def q11EdgeS001G036082F02LogH1 : Rat := ((13103976737823729463011957937782923470822985815253759523142340895552032360331159487719285549187 : Rat) / 38830052115491477647141898888534839707472871115117447528147681159161455860487713878004351010665)
def q11EdgeS001G036082F02LogH2 : Rat := ((136210079350054250116051184176227575006591285809193235876936447264672352 : Rat) / 671122485517169118391106524068271985757094628741165908388453680719626385)
def q11EdgeS001G036082F02LogH3 : Rat := ((336752780218221969434148185808172269958087362815 : Rat) / 2319880432954922528736168535013327394180078503013)
def q11EdgeS001G036082F02LogH4 : Rat := ((647055323749159143238388 : Rat) / 5727978487371530552414571)
def q11EdgeS001G036082F02LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS001G036082F02LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS001G036082F02LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS001G036082F02LogP1 : Rat := ((1179252177418539959641 : Rat) / 57858368559308389418329)
def q11EdgeS001G036082F02LogP2 : Rat := ((1390635697946367646311458474730289908848881 : Rat) / 3347590812344765553731844927869159298961152241)
def q11EdgeS001G036082F02LogP3 : Rat := ((1639910174799205085048960007640539855380637440073777222508011721 : Rat) / 193686143006398013965687308533411828501326011180711661872569604825289)
def q11EdgeS001G036082F02LogP4 : Rat := ((1933867644402781072788780792171316952019776467561172801116918496701694919506494952161 : Rat) / 11206364246895087344052496071727226466803137406960302316925737708271704433041187266379322081)
def q11EdgeS001G036082F02LogP5 : Rat := ((2280517630501242330779940940096985068699304952281059282557208978645143040749687721201913245411835165734201 : Rat) / 648381952806712359110368632492213567392355819421878616707835705145659017261354282507107508928643131993432935822649)
def q11EdgeS001G036082F02LogP6 : Rat := ((2689305381409959376807378377265793486520705652643506981914112798121454102476209956433571568432243910503865151295714032673381841 : Rat) / 37514321992694862295789152850480177226414148471049273966115564759200164793695546241321835606382977587146899597918895255019008512213933521)
theorem q11EdgeS001G036082F02LogH6_exact : hsum (q11EdgeS001G036082F02LogY ^ 2) 6 0 = q11EdgeS001G036082F02LogH6 := by
  have hBridge1 : q11EdgeS001G036082F02LogY = N3.frac (-34340241371) (240537665573) := rfl
  have hInt2 : (240537665573 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (240537665573 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (57858368559308389418329 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-34340241371 : Int) * (-34340241371 : Int) * (57858368559308389418329 : Int) = (1179252177418539959641 : Int) * 240537665573 * 240537665573 := rfl
  have hBridge6 : (q11EdgeS001G036082F02LogY * q11EdgeS001G036082F02LogY) = N3.frac (1179252177418539959641) (57858368559308389418329) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G036082F02LogY ^ 2) = (q11EdgeS001G036082F02LogY * q11EdgeS001G036082F02LogY) := pow_two q11EdgeS001G036082F02LogY
  have hBridge8 : (q11EdgeS001G036082F02LogY ^ 2) = N3.frac (1179252177418539959641) (57858368559308389418329) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G036082F02LogH6 = N3.frac (0) (1) := rfl
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge14 : (0 : Rat) = q11EdgeS001G036082F02LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS001G036082F02LogH5_exact : hsum (q11EdgeS001G036082F02LogY ^ 2) 5 1 = q11EdgeS001G036082F02LogH5 := by
  have hBridge1 : q11EdgeS001G036082F02LogY = N3.frac (-34340241371) (240537665573) := rfl
  have hInt2 : (240537665573 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (240537665573 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (57858368559308389418329 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-34340241371 : Int) * (-34340241371 : Int) * (57858368559308389418329 : Int) = (1179252177418539959641 : Int) * 240537665573 * 240537665573 := rfl
  have hBridge6 : (q11EdgeS001G036082F02LogY * q11EdgeS001G036082F02LogY) = N3.frac (1179252177418539959641) (57858368559308389418329) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G036082F02LogY ^ 2) = (q11EdgeS001G036082F02LogY * q11EdgeS001G036082F02LogY) := pow_two q11EdgeS001G036082F02LogY
  have hBridge8 : (q11EdgeS001G036082F02LogY ^ 2) = N3.frac (1179252177418539959641) (57858368559308389418329) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G036082F02LogH5 = N3.frac (1) (11) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G036082F02LogH6 = N3.frac (0) (1) := rfl
  have hInt19 : (57858368559308389418329 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1179252177418539959641 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 57858368559308389418329 * 1 := rfl
  have hBridge23 : ((q11EdgeS001G036082F02LogY ^ 2) * q11EdgeS001G036082F02LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS001G036082F02LogY ^ 2) * q11EdgeS001G036082F02LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS001G036082F02LogY ^ 2) * q11EdgeS001G036082F02LogH6)) = q11EdgeS001G036082F02LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G036082F02LogY ^ 2) 5 0 q11EdgeS001G036082F02LogH6 q11EdgeS001G036082F02LogH5 q11EdgeS001G036082F02LogH6_exact hBridge32
theorem q11EdgeS001G036082F02LogH4_exact : hsum (q11EdgeS001G036082F02LogY ^ 2) 4 2 = q11EdgeS001G036082F02LogH4 := by
  have hBridge1 : q11EdgeS001G036082F02LogY = N3.frac (-34340241371) (240537665573) := rfl
  have hInt2 : (240537665573 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (240537665573 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (57858368559308389418329 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-34340241371 : Int) * (-34340241371 : Int) * (57858368559308389418329 : Int) = (1179252177418539959641 : Int) * 240537665573 * 240537665573 := rfl
  have hBridge6 : (q11EdgeS001G036082F02LogY * q11EdgeS001G036082F02LogY) = N3.frac (1179252177418539959641) (57858368559308389418329) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G036082F02LogY ^ 2) = (q11EdgeS001G036082F02LogY * q11EdgeS001G036082F02LogY) := pow_two q11EdgeS001G036082F02LogY
  have hBridge8 : (q11EdgeS001G036082F02LogY ^ 2) = N3.frac (1179252177418539959641) (57858368559308389418329) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G036082F02LogH4 = N3.frac (647055323749159143238388) (5727978487371530552414571) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G036082F02LogH5 = N3.frac (1) (11) := rfl
  have hInt19 : (57858368559308389418329 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (636442054152392283601619 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1179252177418539959641 : Int) * (1 : Int) * (636442054152392283601619 : Int) = (1179252177418539959641 : Int) * 57858368559308389418329 * 11 := rfl
  have hBridge23 : ((q11EdgeS001G036082F02LogY ^ 2) * q11EdgeS001G036082F02LogH5) = N3.frac (1179252177418539959641) (636442054152392283601619) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (636442054152392283601619 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (5727978487371530552414571 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 636442054152392283601619 + (1179252177418539959641 : Int) * 9) * (5727978487371530552414571 : Int) = (647055323749159143238388 : Int) * 9 * 636442054152392283601619 := rfl
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS001G036082F02LogY ^ 2) * q11EdgeS001G036082F02LogH5)) = N3.frac (647055323749159143238388) (5727978487371530552414571) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (5727978487371530552414571 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (5727978487371530552414571 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (647055323749159143238388 : Int) * 5727978487371530552414571 = (647055323749159143238388 : Int) * 5727978487371530552414571 := rfl
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS001G036082F02LogY ^ 2) * q11EdgeS001G036082F02LogH5)) = q11EdgeS001G036082F02LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G036082F02LogY ^ 2) 4 1 q11EdgeS001G036082F02LogH5 q11EdgeS001G036082F02LogH4 q11EdgeS001G036082F02LogH5_exact hBridge32
theorem q11EdgeS001G036082F02LogH3_exact : hsum (q11EdgeS001G036082F02LogY ^ 2) 3 3 = q11EdgeS001G036082F02LogH3 := by
  have hBridge1 : q11EdgeS001G036082F02LogY = N3.frac (-34340241371) (240537665573) := rfl
  have hInt2 : (240537665573 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (240537665573 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (57858368559308389418329 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-34340241371 : Int) * (-34340241371 : Int) * (57858368559308389418329 : Int) = (1179252177418539959641 : Int) * 240537665573 * 240537665573 := rfl
  have hBridge6 : (q11EdgeS001G036082F02LogY * q11EdgeS001G036082F02LogY) = N3.frac (1179252177418539959641) (57858368559308389418329) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G036082F02LogY ^ 2) = (q11EdgeS001G036082F02LogY * q11EdgeS001G036082F02LogY) := pow_two q11EdgeS001G036082F02LogY
  have hBridge8 : (q11EdgeS001G036082F02LogY ^ 2) = N3.frac (1179252177418539959641) (57858368559308389418329) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G036082F02LogH3 = N3.frac (336752780218221969434148185808172269958087362815) (2319880432954922528736168535013327394180078503013) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G036082F02LogH4 = N3.frac (647055323749159143238388) (5727978487371530552414571) := rfl
  have hInt19 : (57858368559308389418329 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (5727978487371530552414571 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (331411490422131789819452647859046770597154071859 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1179252177418539959641 : Int) * (647055323749159143238388 : Int) * (331411490422131789819452647859046770597154071859 : Int) = (763041399441454230670791135589357051561898708 : Int) * 57858368559308389418329 * 5727978487371530552414571 := rfl
  have hBridge23 : ((q11EdgeS001G036082F02LogY ^ 2) * q11EdgeS001G036082F02LogH4) = N3.frac (763041399441454230670791135589357051561898708) (331411490422131789819452647859046770597154071859) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (331411490422131789819452647859046770597154071859 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (2319880432954922528736168535013327394180078503013 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 331411490422131789819452647859046770597154071859 + (763041399441454230670791135589357051561898708 : Int) * 7) * (2319880432954922528736168535013327394180078503013 : Int) = (336752780218221969434148185808172269958087362815 : Int) * 7 * 331411490422131789819452647859046770597154071859 := rfl
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS001G036082F02LogY ^ 2) * q11EdgeS001G036082F02LogH4)) = N3.frac (336752780218221969434148185808172269958087362815) (2319880432954922528736168535013327394180078503013) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (2319880432954922528736168535013327394180078503013 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (2319880432954922528736168535013327394180078503013 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (336752780218221969434148185808172269958087362815 : Int) * 2319880432954922528736168535013327394180078503013 = (336752780218221969434148185808172269958087362815 : Int) * 2319880432954922528736168535013327394180078503013 := rfl
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS001G036082F02LogY ^ 2) * q11EdgeS001G036082F02LogH4)) = q11EdgeS001G036082F02LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G036082F02LogY ^ 2) 3 2 q11EdgeS001G036082F02LogH4 q11EdgeS001G036082F02LogH3 q11EdgeS001G036082F02LogH4_exact hBridge32
theorem q11EdgeS001G036082F02LogH2_exact : hsum (q11EdgeS001G036082F02LogY ^ 2) 2 4 = q11EdgeS001G036082F02LogH2 := by
  have hBridge1 : q11EdgeS001G036082F02LogY = N3.frac (-34340241371) (240537665573) := rfl
  have hInt2 : (240537665573 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (240537665573 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (57858368559308389418329 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-34340241371 : Int) * (-34340241371 : Int) * (57858368559308389418329 : Int) = (1179252177418539959641 : Int) * 240537665573 * 240537665573 := rfl
  have hBridge6 : (q11EdgeS001G036082F02LogY * q11EdgeS001G036082F02LogY) = N3.frac (1179252177418539959641) (57858368559308389418329) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G036082F02LogY ^ 2) = (q11EdgeS001G036082F02LogY * q11EdgeS001G036082F02LogY) := pow_two q11EdgeS001G036082F02LogY
  have hBridge8 : (q11EdgeS001G036082F02LogY ^ 2) = N3.frac (1179252177418539959641) (57858368559308389418329) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G036082F02LogH2 = N3.frac (136210079350054250116051184176227575006591285809193235876936447264672352) (671122485517169118391106524068271985757094628741165908388453680719626385) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G036082F02LogH3 = N3.frac (336752780218221969434148185808172269958087362815) (2319880432954922528736168535013327394180078503013) := rfl
  have hInt19 : (57858368559308389418329 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (2319880432954922528736168535013327394180078503013 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (134224497103433823678221304813654397151418925748233181677690736143925277 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1179252177418539959641 : Int) * (336752780218221969434148185808172269958087362815 : Int) * (134224497103433823678221304813654397151418925748233181677690736143925277 : Int) = (397116449324085287565975872514635571034472012192010839849142224149415 : Int) * 57858368559308389418329 * 2319880432954922528736168535013327394180078503013 := rfl
  have hBridge23 : ((q11EdgeS001G036082F02LogY ^ 2) * q11EdgeS001G036082F02LogH3) = N3.frac (397116449324085287565975872514635571034472012192010839849142224149415) (134224497103433823678221304813654397151418925748233181677690736143925277) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (134224497103433823678221304813654397151418925748233181677690736143925277 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (671122485517169118391106524068271985757094628741165908388453680719626385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 134224497103433823678221304813654397151418925748233181677690736143925277 + (397116449324085287565975872514635571034472012192010839849142224149415 : Int) * 5) * (671122485517169118391106524068271985757094628741165908388453680719626385 : Int) = (136210079350054250116051184176227575006591285809193235876936447264672352 : Int) * 5 * 134224497103433823678221304813654397151418925748233181677690736143925277 := rfl
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS001G036082F02LogY ^ 2) * q11EdgeS001G036082F02LogH3)) = N3.frac (136210079350054250116051184176227575006591285809193235876936447264672352) (671122485517169118391106524068271985757094628741165908388453680719626385) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (671122485517169118391106524068271985757094628741165908388453680719626385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (671122485517169118391106524068271985757094628741165908388453680719626385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (136210079350054250116051184176227575006591285809193235876936447264672352 : Int) * 671122485517169118391106524068271985757094628741165908388453680719626385 = (136210079350054250116051184176227575006591285809193235876936447264672352 : Int) * 671122485517169118391106524068271985757094628741165908388453680719626385 := rfl
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS001G036082F02LogY ^ 2) * q11EdgeS001G036082F02LogH3)) = q11EdgeS001G036082F02LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G036082F02LogY ^ 2) 2 3 q11EdgeS001G036082F02LogH3 q11EdgeS001G036082F02LogH2 q11EdgeS001G036082F02LogH3_exact hBridge32
theorem q11EdgeS001G036082F02LogH1_exact : hsum (q11EdgeS001G036082F02LogY ^ 2) 1 5 = q11EdgeS001G036082F02LogH1 := by
  have hBridge1 : q11EdgeS001G036082F02LogY = N3.frac (-34340241371) (240537665573) := rfl
  have hInt2 : (240537665573 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (240537665573 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (57858368559308389418329 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-34340241371 : Int) * (-34340241371 : Int) * (57858368559308389418329 : Int) = (1179252177418539959641 : Int) * 240537665573 * 240537665573 := rfl
  have hBridge6 : (q11EdgeS001G036082F02LogY * q11EdgeS001G036082F02LogY) = N3.frac (1179252177418539959641) (57858368559308389418329) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G036082F02LogY ^ 2) = (q11EdgeS001G036082F02LogY * q11EdgeS001G036082F02LogY) := pow_two q11EdgeS001G036082F02LogY
  have hBridge8 : (q11EdgeS001G036082F02LogY ^ 2) = N3.frac (1179252177418539959641) (57858368559308389418329) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G036082F02LogH1 = N3.frac (13103976737823729463011957937782923470822985815253759523142340895552032360331159487719285549187) (38830052115491477647141898888534839707472871115117447528147681159161455860487713878004351010665) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G036082F02LogH2 = N3.frac (136210079350054250116051184176227575006591285809193235876936447264672352) (671122485517169118391106524068271985757094628741165908388453680719626385) := rfl
  have hInt19 : (57858368559308389418329 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (671122485517169118391106524068271985757094628741165908388453680719626385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (38830052115491477647141898888534839707472871115117447528147681159161455860487713878004351010665 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1179252177418539959641 : Int) * (136210079350054250116051184176227575006591285809193235876936447264672352 : Int) * (38830052115491477647141898888534839707472871115117447528147681159161455860487713878004351010665 : Int) = (160626032659903580631324974937976901665362110214610347093113842498213740168588195051168545632 : Int) * 57858368559308389418329 * 671122485517169118391106524068271985757094628741165908388453680719626385 := rfl
  have hBridge23 : ((q11EdgeS001G036082F02LogY ^ 2) * q11EdgeS001G036082F02LogH2) = N3.frac (160626032659903580631324974937976901665362110214610347093113842498213740168588195051168545632) (38830052115491477647141898888534839707472871115117447528147681159161455860487713878004351010665) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (38830052115491477647141898888534839707472871115117447528147681159161455860487713878004351010665 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (38830052115491477647141898888534839707472871115117447528147681159161455860487713878004351010665 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 38830052115491477647141898888534839707472871115117447528147681159161455860487713878004351010665 + (160626032659903580631324974937976901665362110214610347093113842498213740168588195051168545632 : Int) * 3) * (38830052115491477647141898888534839707472871115117447528147681159161455860487713878004351010665 : Int) = (13103976737823729463011957937782923470822985815253759523142340895552032360331159487719285549187 : Int) * 3 * 38830052115491477647141898888534839707472871115117447528147681159161455860487713878004351010665 := rfl
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS001G036082F02LogY ^ 2) * q11EdgeS001G036082F02LogH2)) = N3.frac (13103976737823729463011957937782923470822985815253759523142340895552032360331159487719285549187) (38830052115491477647141898888534839707472871115117447528147681159161455860487713878004351010665) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (38830052115491477647141898888534839707472871115117447528147681159161455860487713878004351010665 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (38830052115491477647141898888534839707472871115117447528147681159161455860487713878004351010665 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (13103976737823729463011957937782923470822985815253759523142340895552032360331159487719285549187 : Int) * 38830052115491477647141898888534839707472871115117447528147681159161455860487713878004351010665 = (13103976737823729463011957937782923470822985815253759523142340895552032360331159487719285549187 : Int) * 38830052115491477647141898888534839707472871115117447528147681159161455860487713878004351010665 := rfl
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS001G036082F02LogY ^ 2) * q11EdgeS001G036082F02LogH2)) = q11EdgeS001G036082F02LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G036082F02LogY ^ 2) 1 4 q11EdgeS001G036082F02LogH2 q11EdgeS001G036082F02LogH1 q11EdgeS001G036082F02LogH2_exact hBridge32
theorem q11EdgeS001G036082F02LogH0_exact : hsum (q11EdgeS001G036082F02LogY ^ 2) 0 6 = q11EdgeS001G036082F02LogH0 := by
  have hBridge1 : q11EdgeS001G036082F02LogY = N3.frac (-34340241371) (240537665573) := rfl
  have hInt2 : (240537665573 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (240537665573 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (57858368559308389418329 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-34340241371 : Int) * (-34340241371 : Int) * (57858368559308389418329 : Int) = (1179252177418539959641 : Int) * 240537665573 * 240537665573 := rfl
  have hBridge6 : (q11EdgeS001G036082F02LogY * q11EdgeS001G036082F02LogY) = N3.frac (1179252177418539959641) (57858368559308389418329) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G036082F02LogY ^ 2) = (q11EdgeS001G036082F02LogY * q11EdgeS001G036082F02LogY) := pow_two q11EdgeS001G036082F02LogY
  have hBridge8 : (q11EdgeS001G036082F02LogY ^ 2) = N3.frac (1179252177418539959641) (57858368559308389418329) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G036082F02LogH0 = N3.frac (2262096359576178853423928550528304081548485370679584766741922229704653873352210168574463220147896626696238204125840652) (2246643466475258324317427311585520011014512914296809406892650718329708494810592588887127518437748452357245122625478785) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G036082F02LogH1 = N3.frac (13103976737823729463011957937782923470822985815253759523142340895552032360331159487719285549187) (38830052115491477647141898888534839707472871115117447528147681159161455860487713878004351010665) := rfl
  have hInt19 : (57858368559308389418329 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (38830052115491477647141898888534839707472871115117447528147681159161455860487713878004351010665 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (2246643466475258324317427311585520011014512914296809406892650718329708494810592588887127518437748452357245122625478785 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1179252177418539959641 : Int) * (13103976737823729463011957937782923470822985815253759523142340895552032360331159487719285549187 : Int) * (2246643466475258324317427311585520011014512914296809406892650718329708494810592588887127518437748452357245122625478785 : Int) = (15452893100920529106501238942784070533972456382775359849271511374945378541617579687335701710148174338993081500361867 : Int) * 57858368559308389418329 * 38830052115491477647141898888534839707472871115117447528147681159161455860487713878004351010665 := rfl
  have hBridge23 : ((q11EdgeS001G036082F02LogY ^ 2) * q11EdgeS001G036082F02LogH1) = N3.frac (15452893100920529106501238942784070533972456382775359849271511374945378541617579687335701710148174338993081500361867) (2246643466475258324317427311585520011014512914296809406892650718329708494810592588887127518437748452357245122625478785) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (2246643466475258324317427311585520011014512914296809406892650718329708494810592588887127518437748452357245122625478785 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (2246643466475258324317427311585520011014512914296809406892650718329708494810592588887127518437748452357245122625478785 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 2246643466475258324317427311585520011014512914296809406892650718329708494810592588887127518437748452357245122625478785 + (15452893100920529106501238942784070533972456382775359849271511374945378541617579687335701710148174338993081500361867 : Int) * 1) * (2246643466475258324317427311585520011014512914296809406892650718329708494810592588887127518437748452357245122625478785 : Int) = (2262096359576178853423928550528304081548485370679584766741922229704653873352210168574463220147896626696238204125840652 : Int) * 1 * 2246643466475258324317427311585520011014512914296809406892650718329708494810592588887127518437748452357245122625478785 := rfl
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS001G036082F02LogY ^ 2) * q11EdgeS001G036082F02LogH1)) = N3.frac (2262096359576178853423928550528304081548485370679584766741922229704653873352210168574463220147896626696238204125840652) (2246643466475258324317427311585520011014512914296809406892650718329708494810592588887127518437748452357245122625478785) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (2246643466475258324317427311585520011014512914296809406892650718329708494810592588887127518437748452357245122625478785 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (2246643466475258324317427311585520011014512914296809406892650718329708494810592588887127518437748452357245122625478785 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (2262096359576178853423928550528304081548485370679584766741922229704653873352210168574463220147896626696238204125840652 : Int) * 2246643466475258324317427311585520011014512914296809406892650718329708494810592588887127518437748452357245122625478785 = (2262096359576178853423928550528304081548485370679584766741922229704653873352210168574463220147896626696238204125840652 : Int) * 2246643466475258324317427311585520011014512914296809406892650718329708494810592588887127518437748452357245122625478785 := rfl
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS001G036082F02LogY ^ 2) * q11EdgeS001G036082F02LogH1)) = q11EdgeS001G036082F02LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G036082F02LogY ^ 2) 0 5 q11EdgeS001G036082F02LogH1 q11EdgeS001G036082F02LogH0 q11EdgeS001G036082F02LogH1_exact hBridge32
theorem q11EdgeS001G036082F02LogP0_exact : (q11EdgeS001G036082F02LogY ^ 2) ^ (0 : Nat) = q11EdgeS001G036082F02LogP0 := by
  have hBridge1 : q11EdgeS001G036082F02LogP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS001G036082F02LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS001G036082F02LogP1_exact : (q11EdgeS001G036082F02LogY ^ 2) ^ (1 : Nat) = q11EdgeS001G036082F02LogP1 := by
  have hBridge1 : q11EdgeS001G036082F02LogP1 = N3.frac (1179252177418539959641) (57858368559308389418329) := rfl
  have hBridge2 : q11EdgeS001G036082F02LogP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS001G036082F02LogY = N3.frac (-34340241371) (240537665573) := rfl
  have hInt4 : (240537665573 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (240537665573 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (57858368559308389418329 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-34340241371 : Int) * (-34340241371 : Int) * (57858368559308389418329 : Int) = (1179252177418539959641 : Int) * 240537665573 * 240537665573 := rfl
  have hBridge8 : (q11EdgeS001G036082F02LogY * q11EdgeS001G036082F02LogY) = N3.frac (1179252177418539959641) (57858368559308389418329) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G036082F02LogY ^ 2) = (q11EdgeS001G036082F02LogY * q11EdgeS001G036082F02LogY) := pow_two q11EdgeS001G036082F02LogY
  have hBridge10 : (q11EdgeS001G036082F02LogY ^ 2) = N3.frac (1179252177418539959641) (57858368559308389418329) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (57858368559308389418329 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (57858368559308389418329 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) * (1179252177418539959641 : Int) * (57858368559308389418329 : Int) = (1179252177418539959641 : Int) * 1 * 57858368559308389418329 := rfl
  have hBridge15 : (q11EdgeS001G036082F02LogP0 * (q11EdgeS001G036082F02LogY ^ 2)) = N3.frac (1179252177418539959641) (57858368559308389418329) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (57858368559308389418329 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (57858368559308389418329 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1179252177418539959641 : Int) * 57858368559308389418329 = (1179252177418539959641 : Int) * 57858368559308389418329 := rfl
  have hBridge19 : (q11EdgeS001G036082F02LogP0 * (q11EdgeS001G036082F02LogY ^ 2)) = q11EdgeS001G036082F02LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G036082F02LogY ^ 2) 0 q11EdgeS001G036082F02LogP0 q11EdgeS001G036082F02LogP1 q11EdgeS001G036082F02LogP0_exact hBridge19
theorem q11EdgeS001G036082F02LogP2_exact : (q11EdgeS001G036082F02LogY ^ 2) ^ (2 : Nat) = q11EdgeS001G036082F02LogP2 := by
  have hBridge1 : q11EdgeS001G036082F02LogP2 = N3.frac (1390635697946367646311458474730289908848881) (3347590812344765553731844927869159298961152241) := rfl
  have hBridge2 : q11EdgeS001G036082F02LogP1 = N3.frac (1179252177418539959641) (57858368559308389418329) := rfl
  have hBridge3 : q11EdgeS001G036082F02LogY = N3.frac (-34340241371) (240537665573) := rfl
  have hInt4 : (240537665573 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (240537665573 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (57858368559308389418329 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-34340241371 : Int) * (-34340241371 : Int) * (57858368559308389418329 : Int) = (1179252177418539959641 : Int) * 240537665573 * 240537665573 := rfl
  have hBridge8 : (q11EdgeS001G036082F02LogY * q11EdgeS001G036082F02LogY) = N3.frac (1179252177418539959641) (57858368559308389418329) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G036082F02LogY ^ 2) = (q11EdgeS001G036082F02LogY * q11EdgeS001G036082F02LogY) := pow_two q11EdgeS001G036082F02LogY
  have hBridge10 : (q11EdgeS001G036082F02LogY ^ 2) = N3.frac (1179252177418539959641) (57858368559308389418329) := hBridge9.trans hBridge8
  have hInt11 : (57858368559308389418329 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (57858368559308389418329 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (3347590812344765553731844927869159298961152241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1179252177418539959641 : Int) * (1179252177418539959641 : Int) * (3347590812344765553731844927869159298961152241 : Int) = (1390635697946367646311458474730289908848881 : Int) * 57858368559308389418329 * 57858368559308389418329 := rfl
  have hBridge15 : (q11EdgeS001G036082F02LogP1 * (q11EdgeS001G036082F02LogY ^ 2)) = N3.frac (1390635697946367646311458474730289908848881) (3347590812344765553731844927869159298961152241) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (3347590812344765553731844927869159298961152241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (3347590812344765553731844927869159298961152241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1390635697946367646311458474730289908848881 : Int) * 3347590812344765553731844927869159298961152241 = (1390635697946367646311458474730289908848881 : Int) * 3347590812344765553731844927869159298961152241 := rfl
  have hBridge19 : (q11EdgeS001G036082F02LogP1 * (q11EdgeS001G036082F02LogY ^ 2)) = q11EdgeS001G036082F02LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G036082F02LogY ^ 2) 1 q11EdgeS001G036082F02LogP1 q11EdgeS001G036082F02LogP2 q11EdgeS001G036082F02LogP1_exact hBridge19
theorem q11EdgeS001G036082F02LogP3_exact : (q11EdgeS001G036082F02LogY ^ 2) ^ (3 : Nat) = q11EdgeS001G036082F02LogP3 := by
  have hBridge1 : q11EdgeS001G036082F02LogP3 = N3.frac (1639910174799205085048960007640539855380637440073777222508011721) (193686143006398013965687308533411828501326011180711661872569604825289) := rfl
  have hBridge2 : q11EdgeS001G036082F02LogP2 = N3.frac (1390635697946367646311458474730289908848881) (3347590812344765553731844927869159298961152241) := rfl
  have hBridge3 : q11EdgeS001G036082F02LogY = N3.frac (-34340241371) (240537665573) := rfl
  have hInt4 : (240537665573 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (240537665573 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (57858368559308389418329 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-34340241371 : Int) * (-34340241371 : Int) * (57858368559308389418329 : Int) = (1179252177418539959641 : Int) * 240537665573 * 240537665573 := rfl
  have hBridge8 : (q11EdgeS001G036082F02LogY * q11EdgeS001G036082F02LogY) = N3.frac (1179252177418539959641) (57858368559308389418329) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G036082F02LogY ^ 2) = (q11EdgeS001G036082F02LogY * q11EdgeS001G036082F02LogY) := pow_two q11EdgeS001G036082F02LogY
  have hBridge10 : (q11EdgeS001G036082F02LogY ^ 2) = N3.frac (1179252177418539959641) (57858368559308389418329) := hBridge9.trans hBridge8
  have hInt11 : (3347590812344765553731844927869159298961152241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (57858368559308389418329 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (193686143006398013965687308533411828501326011180711661872569604825289 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1390635697946367646311458474730289908848881 : Int) * (1179252177418539959641 : Int) * (193686143006398013965687308533411828501326011180711661872569604825289 : Int) = (1639910174799205085048960007640539855380637440073777222508011721 : Int) * 3347590812344765553731844927869159298961152241 * 57858368559308389418329 := rfl
  have hBridge15 : (q11EdgeS001G036082F02LogP2 * (q11EdgeS001G036082F02LogY ^ 2)) = N3.frac (1639910174799205085048960007640539855380637440073777222508011721) (193686143006398013965687308533411828501326011180711661872569604825289) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (193686143006398013965687308533411828501326011180711661872569604825289 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (193686143006398013965687308533411828501326011180711661872569604825289 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1639910174799205085048960007640539855380637440073777222508011721 : Int) * 193686143006398013965687308533411828501326011180711661872569604825289 = (1639910174799205085048960007640539855380637440073777222508011721 : Int) * 193686143006398013965687308533411828501326011180711661872569604825289 := rfl
  have hBridge19 : (q11EdgeS001G036082F02LogP2 * (q11EdgeS001G036082F02LogY ^ 2)) = q11EdgeS001G036082F02LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G036082F02LogY ^ 2) 2 q11EdgeS001G036082F02LogP2 q11EdgeS001G036082F02LogP3 q11EdgeS001G036082F02LogP2_exact hBridge19
theorem q11EdgeS001G036082F02LogP4_exact : (q11EdgeS001G036082F02LogY ^ 2) ^ (4 : Nat) = q11EdgeS001G036082F02LogP4 := by
  have hBridge1 : q11EdgeS001G036082F02LogP4 = N3.frac (1933867644402781072788780792171316952019776467561172801116918496701694919506494952161) (11206364246895087344052496071727226466803137406960302316925737708271704433041187266379322081) := rfl
  have hBridge2 : q11EdgeS001G036082F02LogP3 = N3.frac (1639910174799205085048960007640539855380637440073777222508011721) (193686143006398013965687308533411828501326011180711661872569604825289) := rfl
  have hBridge3 : q11EdgeS001G036082F02LogY = N3.frac (-34340241371) (240537665573) := rfl
  have hInt4 : (240537665573 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (240537665573 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (57858368559308389418329 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-34340241371 : Int) * (-34340241371 : Int) * (57858368559308389418329 : Int) = (1179252177418539959641 : Int) * 240537665573 * 240537665573 := rfl
  have hBridge8 : (q11EdgeS001G036082F02LogY * q11EdgeS001G036082F02LogY) = N3.frac (1179252177418539959641) (57858368559308389418329) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G036082F02LogY ^ 2) = (q11EdgeS001G036082F02LogY * q11EdgeS001G036082F02LogY) := pow_two q11EdgeS001G036082F02LogY
  have hBridge10 : (q11EdgeS001G036082F02LogY ^ 2) = N3.frac (1179252177418539959641) (57858368559308389418329) := hBridge9.trans hBridge8
  have hInt11 : (193686143006398013965687308533411828501326011180711661872569604825289 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (57858368559308389418329 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (11206364246895087344052496071727226466803137406960302316925737708271704433041187266379322081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1639910174799205085048960007640539855380637440073777222508011721 : Int) * (1179252177418539959641 : Int) * (11206364246895087344052496071727226466803137406960302316925737708271704433041187266379322081 : Int) = (1933867644402781072788780792171316952019776467561172801116918496701694919506494952161 : Int) * 193686143006398013965687308533411828501326011180711661872569604825289 * 57858368559308389418329 := rfl
  have hBridge15 : (q11EdgeS001G036082F02LogP3 * (q11EdgeS001G036082F02LogY ^ 2)) = N3.frac (1933867644402781072788780792171316952019776467561172801116918496701694919506494952161) (11206364246895087344052496071727226466803137406960302316925737708271704433041187266379322081) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (11206364246895087344052496071727226466803137406960302316925737708271704433041187266379322081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (11206364246895087344052496071727226466803137406960302316925737708271704433041187266379322081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1933867644402781072788780792171316952019776467561172801116918496701694919506494952161 : Int) * 11206364246895087344052496071727226466803137406960302316925737708271704433041187266379322081 = (1933867644402781072788780792171316952019776467561172801116918496701694919506494952161 : Int) * 11206364246895087344052496071727226466803137406960302316925737708271704433041187266379322081 := rfl
  have hBridge19 : (q11EdgeS001G036082F02LogP3 * (q11EdgeS001G036082F02LogY ^ 2)) = q11EdgeS001G036082F02LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G036082F02LogY ^ 2) 3 q11EdgeS001G036082F02LogP3 q11EdgeS001G036082F02LogP4 q11EdgeS001G036082F02LogP3_exact hBridge19
theorem q11EdgeS001G036082F02LogP5_exact : (q11EdgeS001G036082F02LogY ^ 2) ^ (5 : Nat) = q11EdgeS001G036082F02LogP5 := by
  have hBridge1 : q11EdgeS001G036082F02LogP5 = N3.frac (2280517630501242330779940940096985068699304952281059282557208978645143040749687721201913245411835165734201) (648381952806712359110368632492213567392355819421878616707835705145659017261354282507107508928643131993432935822649) := rfl
  have hBridge2 : q11EdgeS001G036082F02LogP4 = N3.frac (1933867644402781072788780792171316952019776467561172801116918496701694919506494952161) (11206364246895087344052496071727226466803137406960302316925737708271704433041187266379322081) := rfl
  have hBridge3 : q11EdgeS001G036082F02LogY = N3.frac (-34340241371) (240537665573) := rfl
  have hInt4 : (240537665573 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (240537665573 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (57858368559308389418329 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-34340241371 : Int) * (-34340241371 : Int) * (57858368559308389418329 : Int) = (1179252177418539959641 : Int) * 240537665573 * 240537665573 := rfl
  have hBridge8 : (q11EdgeS001G036082F02LogY * q11EdgeS001G036082F02LogY) = N3.frac (1179252177418539959641) (57858368559308389418329) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G036082F02LogY ^ 2) = (q11EdgeS001G036082F02LogY * q11EdgeS001G036082F02LogY) := pow_two q11EdgeS001G036082F02LogY
  have hBridge10 : (q11EdgeS001G036082F02LogY ^ 2) = N3.frac (1179252177418539959641) (57858368559308389418329) := hBridge9.trans hBridge8
  have hInt11 : (11206364246895087344052496071727226466803137406960302316925737708271704433041187266379322081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (57858368559308389418329 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (648381952806712359110368632492213567392355819421878616707835705145659017261354282507107508928643131993432935822649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1933867644402781072788780792171316952019776467561172801116918496701694919506494952161 : Int) * (1179252177418539959641 : Int) * (648381952806712359110368632492213567392355819421878616707835705145659017261354282507107508928643131993432935822649 : Int) = (2280517630501242330779940940096985068699304952281059282557208978645143040749687721201913245411835165734201 : Int) * 11206364246895087344052496071727226466803137406960302316925737708271704433041187266379322081 * 57858368559308389418329 := rfl
  have hBridge15 : (q11EdgeS001G036082F02LogP4 * (q11EdgeS001G036082F02LogY ^ 2)) = N3.frac (2280517630501242330779940940096985068699304952281059282557208978645143040749687721201913245411835165734201) (648381952806712359110368632492213567392355819421878616707835705145659017261354282507107508928643131993432935822649) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (648381952806712359110368632492213567392355819421878616707835705145659017261354282507107508928643131993432935822649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (648381952806712359110368632492213567392355819421878616707835705145659017261354282507107508928643131993432935822649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (2280517630501242330779940940096985068699304952281059282557208978645143040749687721201913245411835165734201 : Int) * 648381952806712359110368632492213567392355819421878616707835705145659017261354282507107508928643131993432935822649 = (2280517630501242330779940940096985068699304952281059282557208978645143040749687721201913245411835165734201 : Int) * 648381952806712359110368632492213567392355819421878616707835705145659017261354282507107508928643131993432935822649 := rfl
  have hBridge19 : (q11EdgeS001G036082F02LogP4 * (q11EdgeS001G036082F02LogY ^ 2)) = q11EdgeS001G036082F02LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G036082F02LogY ^ 2) 4 q11EdgeS001G036082F02LogP4 q11EdgeS001G036082F02LogP5 q11EdgeS001G036082F02LogP4_exact hBridge19
theorem q11EdgeS001G036082F02LogP6_exact : (q11EdgeS001G036082F02LogY ^ 2) ^ (6 : Nat) = q11EdgeS001G036082F02LogP6 := by
  have hBridge1 : q11EdgeS001G036082F02LogP6 = N3.frac (2689305381409959376807378377265793486520705652643506981914112798121454102476209956433571568432243910503865151295714032673381841) (37514321992694862295789152850480177226414148471049273966115564759200164793695546241321835606382977587146899597918895255019008512213933521) := rfl
  have hBridge2 : q11EdgeS001G036082F02LogP5 = N3.frac (2280517630501242330779940940096985068699304952281059282557208978645143040749687721201913245411835165734201) (648381952806712359110368632492213567392355819421878616707835705145659017261354282507107508928643131993432935822649) := rfl
  have hBridge3 : q11EdgeS001G036082F02LogY = N3.frac (-34340241371) (240537665573) := rfl
  have hInt4 : (240537665573 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (240537665573 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (57858368559308389418329 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-34340241371 : Int) * (-34340241371 : Int) * (57858368559308389418329 : Int) = (1179252177418539959641 : Int) * 240537665573 * 240537665573 := rfl
  have hBridge8 : (q11EdgeS001G036082F02LogY * q11EdgeS001G036082F02LogY) = N3.frac (1179252177418539959641) (57858368559308389418329) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G036082F02LogY ^ 2) = (q11EdgeS001G036082F02LogY * q11EdgeS001G036082F02LogY) := pow_two q11EdgeS001G036082F02LogY
  have hBridge10 : (q11EdgeS001G036082F02LogY ^ 2) = N3.frac (1179252177418539959641) (57858368559308389418329) := hBridge9.trans hBridge8
  have hInt11 : (648381952806712359110368632492213567392355819421878616707835705145659017261354282507107508928643131993432935822649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (57858368559308389418329 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (37514321992694862295789152850480177226414148471049273966115564759200164793695546241321835606382977587146899597918895255019008512213933521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (2280517630501242330779940940096985068699304952281059282557208978645143040749687721201913245411835165734201 : Int) * (1179252177418539959641 : Int) * (37514321992694862295789152850480177226414148471049273966115564759200164793695546241321835606382977587146899597918895255019008512213933521 : Int) = (2689305381409959376807378377265793486520705652643506981914112798121454102476209956433571568432243910503865151295714032673381841 : Int) * 648381952806712359110368632492213567392355819421878616707835705145659017261354282507107508928643131993432935822649 * 57858368559308389418329 := rfl
  have hBridge15 : (q11EdgeS001G036082F02LogP5 * (q11EdgeS001G036082F02LogY ^ 2)) = N3.frac (2689305381409959376807378377265793486520705652643506981914112798121454102476209956433571568432243910503865151295714032673381841) (37514321992694862295789152850480177226414148471049273966115564759200164793695546241321835606382977587146899597918895255019008512213933521) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (37514321992694862295789152850480177226414148471049273966115564759200164793695546241321835606382977587146899597918895255019008512213933521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (37514321992694862295789152850480177226414148471049273966115564759200164793695546241321835606382977587146899597918895255019008512213933521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (2689305381409959376807378377265793486520705652643506981914112798121454102476209956433571568432243910503865151295714032673381841 : Int) * 37514321992694862295789152850480177226414148471049273966115564759200164793695546241321835606382977587146899597918895255019008512213933521 = (2689305381409959376807378377265793486520705652643506981914112798121454102476209956433571568432243910503865151295714032673381841 : Int) * 37514321992694862295789152850480177226414148471049273966115564759200164793695546241321835606382977587146899597918895255019008512213933521 := rfl
  have hBridge19 : (q11EdgeS001G036082F02LogP5 * (q11EdgeS001G036082F02LogY ^ 2)) = q11EdgeS001G036082F02LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G036082F02LogY ^ 2) 5 q11EdgeS001G036082F02LogP5 q11EdgeS001G036082F02LogP6 q11EdgeS001G036082F02LogP5_exact hBridge19
def q11EdgeS001G036082F02LogPositive : QI := ⟨((1747257544223 : Rat) / 549755813888), ((3494515088495 : Rat) / 1099511627776)⟩
theorem q11EdgeS001G036082F02LogPositive_exact : logPos q11EdgeS001G036082F02LogArgument q11EdgeS001G036082F02LogK = q11EdgeS001G036082F02LogPositive := by
  refine q11LogPos082_exact q11EdgeS001G036082F02LogArgument q11EdgeS001G036082F02LogK q11EdgeS001G036082F02LogDown q11EdgeS001G036082F02LogUp q11EdgeS001G036082F02LogY q11EdgeS001G036082F02LogH0 q11EdgeS001G036082F02LogP6 q11EdgeS001G036082F02LogPositive
    q11EdgeS001G036082F02LogDown_exact q11EdgeS001G036082F02LogUp_exact q11EdgeS001G036082F02LogY_exact q11EdgeS001G036082F02LogH0_exact q11EdgeS001G036082F02LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G036082F02LogDown = N3.frac (103098712101) (137438953472) := rfl
  have hBridge5 : q11EdgeS001G036082F02LogUp = N3.frac (824789696809) (1099511627776) := rfl
  have hBridge6 : q11EdgeS001G036082F02LogY = N3.frac (-34340241371) (240537665573) := rfl
  have hBridge7 : q11EdgeS001G036082F02LogH0 = N3.frac (2262096359576178853423928550528304081548485370679584766741922229704653873352210168574463220147896626696238204125840652) (2246643466475258324317427311585520011014512914296809406892650718329708494810592588887127518437748452357245122625478785) := rfl
  have hBridge8 : q11EdgeS001G036082F02LogP6 = N3.frac (2689305381409959376807378377265793486520705652643506981914112798121454102476209956433571568432243910503865151295714032673381841) (37514321992694862295789152850480177226414148471049273966115564759200164793695546241321835606382977587146899597918895255019008512213933521) := rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : 0 < (137438953472 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 137438953471 rfl
  have hInt11 : (0 : Int) * 137438953472 < (103098712101 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 103098712100 rfl
  have hBridge12 : (0 : Rat) < q11EdgeS001G036082F02LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (240537665573 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 240537665572 rfl
  have hInt14 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt15 : (-34340241371 : Int) * 1 < (0 : Int) * 240537665573 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 34340241370 rfl
  have hBridge16 : q11EdgeS001G036082F02LogY < (0 : Rat) := by simpa only [hBridge6, hBridge1] using N3.lt hInt13 hInt14 hInt15
  have hBridge17 : (-q11EdgeS001G036082F02LogY) = N3.frac (34340241371) (240537665573) := (congrArg (fun a : Rat => -a) hBridge6).trans (N3.neg (-34340241371) (240537665573))
  have hInt18 : (240537665573 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (2246643466475258324317427311585520011014512914296809406892650718329708494810592588887127518437748452357245122625478785 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (540402374800791123893449704169894280798708183828615551576064899597089643075327526123684155274584528652205350829672791715336368805 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (-34340241371 : Int) * (2262096359576178853423928550528304081548485370679584766741922229704653873352210168574463220147896626696238204125840652 : Int) * (540402374800791123893449704169894280798708183828615551576064899597089643075327526123684155274584528652205350829672791715336368805 : Int) = (-77680934992306389088443736212200131727659455068599347191972342632568320052924962085167665966640680478705502227392936047964013892 : Int) * 240537665573 * 2246643466475258324317427311585520011014512914296809406892650718329708494810592588887127518437748452357245122625478785 := rfl
  have hBridge22 : (q11EdgeS001G036082F02LogY * q11EdgeS001G036082F02LogH0) = N3.frac (-77680934992306389088443736212200131727659455068599347191972342632568320052924962085167665966640680478705502227392936047964013892) (540402374800791123893449704169894280798708183828615551576064899597089643075327526123684155274584528652205350829672791715336368805) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (540402374800791123893449704169894280798708183828615551576064899597089643075327526123684155274584528652205350829672791715336368805 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (540402374800791123893449704169894280798708183828615551576064899597089643075327526123684155274584528652205350829672791715336368805 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (2 : Int) * (-77680934992306389088443736212200131727659455068599347191972342632568320052924962085167665966640680478705502227392936047964013892 : Int) * (540402374800791123893449704169894280798708183828615551576064899597089643075327526123684155274584528652205350829672791715336368805 : Int) = (-155361869984612778176887472424400263455318910137198694383944685265136640105849924170335331933281360957411004454785872095928027784 : Int) * 1 * 540402374800791123893449704169894280798708183828615551576064899597089643075327526123684155274584528652205350829672791715336368805 := rfl
  have hBridge27 : ((2 : Rat) * (q11EdgeS001G036082F02LogY * q11EdgeS001G036082F02LogH0)) = N3.frac (-155361869984612778176887472424400263455318910137198694383944685265136640105849924170335331933281360957411004454785872095928027784) (540402374800791123893449704169894280798708183828615551576064899597089643075327526123684155274584528652205350829672791715336368805) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge22).trans (N3.mul hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (240537665573 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (37514321992694862295789152850480177226414148471049273966115564759200164793695546241321835606382977587146899597918895255019008512213933521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (9023607437676675735939818254469780542152977146924819533665961049918513514112427840574628846550632327017095398708023393629378819268955427105152372533 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (34340241371 : Int) * (2689305381409959376807378377265793486520705652643506981914112798121454102476209956433571568432243910503865151295714032673381841 : Int) * (9023607437676675735939818254469780542152977146924819533665961049918513514112427840574628846550632327017095398708023393629378819268955427105152372533 : Int) = (92351395917947221302870112849033647348960667101022113974854365078810929252531218689202241987566299945847651523930253279795712826788344011 : Int) * 240537665573 * 37514321992694862295789152850480177226414148471049273966115564759200164793695546241321835606382977587146899597918895255019008512213933521 := rfl
  have hBridge32 : ((-q11EdgeS001G036082F02LogY) * q11EdgeS001G036082F02LogP6) = N3.frac (92351395917947221302870112849033647348960667101022113974854365078810929252531218689202241987566299945847651523930253279795712826788344011) (9023607437676675735939818254469780542152977146924819533665961049918513514112427840574628846550632327017095398708023393629378819268955427105152372533) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge8).trans (N3.mul hInt28 hInt29 hInt30 hInt31)
  have hInt33 : (240537665573 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (240537665573 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (57858368559308389418329 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (-34340241371 : Int) * (-34340241371 : Int) * (57858368559308389418329 : Int) = (1179252177418539959641 : Int) * 240537665573 * 240537665573 := rfl
  have hBridge37 : (q11EdgeS001G036082F02LogY * q11EdgeS001G036082F02LogY) = N3.frac (1179252177418539959641) (57858368559308389418329) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt33 hInt34 hInt35 hInt36)
  have hBridge38 : (q11EdgeS001G036082F02LogY ^ 2) = (q11EdgeS001G036082F02LogY * q11EdgeS001G036082F02LogY) := pow_two q11EdgeS001G036082F02LogY
  have hBridge39 : (q11EdgeS001G036082F02LogY ^ 2) = N3.frac (1179252177418539959641) (57858368559308389418329) := hBridge38.trans hBridge37
  have hInt40 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (57858368559308389418329 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : (57858368559308389418329 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt43 : ((1 : Int) * 57858368559308389418329 - (1179252177418539959641 : Int) * 1) * (57858368559308389418329 : Int) = (56679116381889849458688 : Int) * 1 * 57858368559308389418329 := rfl
  have hBridge44 : ((1 : Rat) - (q11EdgeS001G036082F02LogY ^ 2)) = N3.frac (56679116381889849458688) (57858368559308389418329) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge39).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (9023607437676675735939818254469780542152977146924819533665961049918513514112427840574628846550632327017095398708023393629378819268955427105152372533 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (57858368559308389418329 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (8839690936330071735272386522264415671024764487109425845759266828919752896080769665526090436947566532585208581475100613978621684114455045735633125376 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt48 : (56679116381889849458688 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (92351395917947221302870112849033647348960667101022113974854365078810929252531218689202241987566299945847651523930253279795712826788344011 : Int) * 57858368559308389418329 * (8839690936330071735272386522264415671024764487109425845759266828919752896080769665526090436947566532585208581475100613978621684114455045735633125376 : Int) = (92351395917947221302870112849033647348960667101022113974854365078810929252531218689202241987566299945847651523930253279795712826788344011 : Int) * 9023607437676675735939818254469780542152977146924819533665961049918513514112427840574628846550632327017095398708023393629378819268955427105152372533 * (56679116381889849458688 : Int) := rfl
  have hBridge50 : (((-q11EdgeS001G036082F02LogY) * q11EdgeS001G036082F02LogP6) / ((1 : Rat) - (q11EdgeS001G036082F02LogY ^ 2))) = N3.frac (92351395917947221302870112849033647348960667101022113974854365078810929252531218689202241987566299945847651523930253279795712826788344011) (8839690936330071735272386522264415671024764487109425845759266828919752896080769665526090436947566532585208581475100613978621684114455045735633125376) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge32 hBridge44).trans (N3.div hInt45 hInt48 hInt46 hInt47 hInt49)
  have hInt51 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt52 : (8839690936330071735272386522264415671024764487109425845759266828919752896080769665526090436947566532585208581475100613978621684114455045735633125376 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt53 : (4419845468165035867636193261132207835512382243554712922879633414459876448040384832763045218473783266292604290737550306989310842057227522867816562688 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (2 : Int) * (92351395917947221302870112849033647348960667101022113974854365078810929252531218689202241987566299945847651523930253279795712826788344011 : Int) * (4419845468165035867636193261132207835512382243554712922879633414459876448040384832763045218473783266292604290737550306989310842057227522867816562688 : Int) = (92351395917947221302870112849033647348960667101022113974854365078810929252531218689202241987566299945847651523930253279795712826788344011 : Int) * 1 * 8839690936330071735272386522264415671024764487109425845759266828919752896080769665526090436947566532585208581475100613978621684114455045735633125376 := rfl
  have hBridge55 : ((2 : Rat) * (((-q11EdgeS001G036082F02LogY) * q11EdgeS001G036082F02LogP6) / ((1 : Rat) - (q11EdgeS001G036082F02LogY ^ 2)))) = N3.frac (92351395917947221302870112849033647348960667101022113974854365078810929252531218689202241987566299945847651523930253279795712826788344011) (4419845468165035867636193261132207835512382243554712922879633414459876448040384832763045218473783266292604290737550306989310842057227522867816562688) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge50).trans (N3.mul hInt51 hInt52 hInt53 hInt54)
  have hInt56 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge57 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt56
  have hBridge58 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge60 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hBridge61 : (q11EdgeS001G036082F02LogK : Rat) = (5 : Rat) := by simp only [q11EdgeS001G036082F02LogK, Int.cast_ofNat]
  have hBridge62 : (q11EdgeS001G036082F02LogK : Rat) = N3.frac (5) (1) := hBridge61.trans hBridge60
  have hInt63 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt64 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt65 : (0 : Int) * 1 ≤ (5 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 5 rfl
  have hBridge66 : (0 : Rat) ≤ (q11EdgeS001G036082F02LogK : Rat) := by simpa only [hBridge1, hBridge62] using N3.le hInt63 hInt64 hInt65
  have hInt67 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt68 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : ((824789696809 : Int) * 137438953472 - (103098712101 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 137438953472 := rfl
  have hBridge71 : (q11EdgeS001G036082F02LogUp - q11EdgeS001G036082F02LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt67 hInt68 hInt69 hInt70)
  have hInt72 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt73 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (824789696808 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (103098712101 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : (1 : Int) * 137438953472 * (824789696808 : Int) = (1 : Int) * 1099511627776 * (103098712101 : Int) := rfl
  have hBridge77 : ((q11EdgeS001G036082F02LogUp - q11EdgeS001G036082F02LogDown) / q11EdgeS001G036082F02LogDown) = N3.frac (1) (824789696808) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge71 hBridge4).trans (N3.div hInt72 hInt75 hInt73 hInt74 hInt76)
  have hInt78 : (540402374800791123893449704169894280798708183828615551576064899597089643075327526123684155274584528652205350829672791715336368805 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt79 : (4419845468165035867636193261132207835512382243554712922879633414459876448040384832763045218473783266292604290737550306989310842057227522867816562688 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt80 : (66297682022475538014542898916983117532685733653320693843194501216898146720605772491445678277106748994389064361063254604839662630858412843017248440320 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt81 : ((-155361869984612778176887472424400263455318910137198694383944685265136640105849924170335331933281360957411004454785872095928027784 : Int) * 4419845468165035867636193261132207835512382243554712922879633414459876448040384832763045218473783266292604290737550306989310842057227522867816562688 - (92351395917947221302870112849033647348960667101022113974854365078810929252531218689202241987566299945847651523930253279795712826788344011 : Int) * 540402374800791123893449704169894280798708183828615551576064899597089643075327526123684155274584528652205350829672791715336368805) * (66297682022475538014542898916983117532685733653320693843194501216898146720605772491445678277106748994389064361063254604839662630858412843017248440320 : Int) = (-19060115824255199530574630764204311202174082204985764112508509822218808961567653938629974281394004901569856242742844679126725764185353634472387550181 : Int) * 540402374800791123893449704169894280798708183828615551576064899597089643075327526123684155274584528652205350829672791715336368805 * 4419845468165035867636193261132207835512382243554712922879633414459876448040384832763045218473783266292604290737550306989310842057227522867816562688 := rfl
  have hBridge82 : (((2 : Rat) * (q11EdgeS001G036082F02LogY * q11EdgeS001G036082F02LogH0)) - ((2 : Rat) * (((-q11EdgeS001G036082F02LogY) * q11EdgeS001G036082F02LogP6) / ((1 : Rat) - (q11EdgeS001G036082F02LogY ^ 2))))) = N3.frac (-19060115824255199530574630764204311202174082204985764112508509822218808961567653938629974281394004901569856242742844679126725764185353634472387550181) (66297682022475538014542898916983117532685733653320693843194501216898146720605772491445678277106748994389064361063254604839662630858412843017248440320) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge27 hBridge55).trans (N3.sub hInt78 hInt79 hInt80 hInt81)
  have hInt83 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt84 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt85 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt86 : (5 : Int) * (693147180559945309417 : Int) * (200000000000000000000 : Int) = (693147180559945309417 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge87 : ((q11EdgeS001G036082F02LogK : Rat) * L2.lo) = N3.frac (693147180559945309417) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge58).trans (N3.mul hInt83 hInt84 hInt85 hInt86)
  have hInt88 : (66297682022475538014542898916983117532685733653320693843194501216898146720605772491445678277106748994389064361063254604839662630858412843017248440320 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt90 : (1264527931642065773287637689914381361631121323648847462524309181535685476696124505833543363134512882125645911427750675293725254647415406093926400000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt91 : ((-19060115824255199530574630764204311202174082204985764112508509822218808961567653938629974281394004901569856242742844679126725764185353634472387550181 : Int) * 200000000000000000000 + (693147180559945309417 : Int) * 66297682022475538014542898916983117532685733653320693843194501216898146720605772491445678277106748994389064361063254604839662630858412843017248440320) * (1264527931642065773287637689914381361631121323648847462524309181535685476696124505833543363134512882125645911427750675293725254647415406093926400000000000000000000 : Int) = (4018976994198575206885645551906376759037506447795693825920318076049082643309557352150403432091127200378095490394884685104176793929082305147992817824537861192983919 : Int) * 66297682022475538014542898916983117532685733653320693843194501216898146720605772491445678277106748994389064361063254604839662630858412843017248440320 * 200000000000000000000 := rfl
  have hBridge92 : ((((2 : Rat) * (q11EdgeS001G036082F02LogY * q11EdgeS001G036082F02LogH0)) - ((2 : Rat) * (((-q11EdgeS001G036082F02LogY) * q11EdgeS001G036082F02LogP6) / ((1 : Rat) - (q11EdgeS001G036082F02LogY ^ 2))))) + ((q11EdgeS001G036082F02LogK : Rat) * L2.lo)) = N3.frac (4018976994198575206885645551906376759037506447795693825920318076049082643309557352150403432091127200378095490394884685104176793929082305147992817824537861192983919) (1264527931642065773287637689914381361631121323648847462524309181535685476696124505833543363134512882125645911427750675293725254647415406093926400000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge82 hBridge87).trans (N3.add hInt88 hInt89 hInt90 hInt91)
  have hInt93 : (540402374800791123893449704169894280798708183828615551576064899597089643075327526123684155274584528652205350829672791715336368805 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (4419845468165035867636193261132207835512382243554712922879633414459876448040384832763045218473783266292604290737550306989310842057227522867816562688 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt95 : (6027062002043230728594808992453010684789612150301881258472227383354376974600524771949607116100613544944460396460295873167242057350764803910658949120 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt96 : ((-155361869984612778176887472424400263455318910137198694383944685265136640105849924170335331933281360957411004454785872095928027784 : Int) * 4419845468165035867636193261132207835512382243554712922879633414459876448040384832763045218473783266292604290737550306989310842057227522867816562688 + (92351395917947221302870112849033647348960667101022113974854365078810929252531218689202241987566299945847651523930253279795712826788344011 : Int) * 540402374800791123893449704169894280798708183828615551576064899597089643075327526123684155274584528652205350829672791715336368805) * (6027062002043230728594808992453010684789612150301881258472227383354376974600524771949607116100613544944460396460295873167242057350764803910658949120 : Int) = (-1732737801953150695730564920465291619700279344046994918134349672997561637200302369186730701883448876540260658578855921218983469617407477242612475441 : Int) * 540402374800791123893449704169894280798708183828615551576064899597089643075327526123684155274584528652205350829672791715336368805 * 4419845468165035867636193261132207835512382243554712922879633414459876448040384832763045218473783266292604290737550306989310842057227522867816562688 := rfl
  have hBridge97 : (((2 : Rat) * (q11EdgeS001G036082F02LogY * q11EdgeS001G036082F02LogH0)) + ((2 : Rat) * (((-q11EdgeS001G036082F02LogY) * q11EdgeS001G036082F02LogP6) / ((1 : Rat) - (q11EdgeS001G036082F02LogY ^ 2))))) = N3.frac (-1732737801953150695730564920465291619700279344046994918134349672997561637200302369186730701883448876540260658578855921218983469617407477242612475441) (6027062002043230728594808992453010684789612150301881258472227383354376974600524771949607116100613544944460396460295873167242057350764803910658949120) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge27 hBridge55).trans (N3.add hInt93 hInt94 hInt95 hInt96)
  have hInt98 : (6027062002043230728594808992453010684789612150301881258472227383354376974600524771949607116100613544944460396460295873167242057350764803910658949120 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (824789696808 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt100 : (66297682022475538014542898916983117532685733653320693843194501216898146720605772491445678277106748994389064361063254604839662630858412843017248440320 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt101 : ((-1732737801953150695730564920465291619700279344046994918134349672997561637200302369186730701883448876540260658578855921218983469617407477242612475441 : Int) * 824789696808 + (1 : Int) * 6027062002043230728594808992453010684789612150301881258472227383354376974600524771949607116100613544944460396460295873167242057350764803910658949120) * (66297682022475538014542898916983117532685733653320693843194501216898146720605772491445678277106748994389064361063254604839662630858412843017248440320 : Int) = (-19060115821404276336102876206778832901792923147675112327751735238887422165042528707156588557455952911278357237422002252366752326595001229905728758811 : Int) * 6027062002043230728594808992453010684789612150301881258472227383354376974600524771949607116100613544944460396460295873167242057350764803910658949120 * 824789696808 := rfl
  have hBridge102 : ((((2 : Rat) * (q11EdgeS001G036082F02LogY * q11EdgeS001G036082F02LogH0)) + ((2 : Rat) * (((-q11EdgeS001G036082F02LogY) * q11EdgeS001G036082F02LogP6) / ((1 : Rat) - (q11EdgeS001G036082F02LogY ^ 2))))) + ((q11EdgeS001G036082F02LogUp - q11EdgeS001G036082F02LogDown) / q11EdgeS001G036082F02LogDown)) = N3.frac (-19060115821404276336102876206778832901792923147675112327751735238887422165042528707156588557455952911278357237422002252366752326595001229905728758811) (66297682022475538014542898916983117532685733653320693843194501216898146720605772491445678277106748994389064361063254604839662630858412843017248440320) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge97 hBridge77).trans (N3.add hInt98 hInt99 hInt100 hInt101)
  have hInt103 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt105 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt106 : (5 : Int) * (693147180559945309418 : Int) * (100000000000000000000 : Int) = (346573590279972654709 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge107 : ((q11EdgeS001G036082F02LogK : Rat) * L2.hi) = N3.frac (346573590279972654709) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge59).trans (N3.mul hInt103 hInt104 hInt105 hInt106)
  have hInt108 : (66297682022475538014542898916983117532685733653320693843194501216898146720605772491445678277106748994389064361063254604839662630858412843017248440320 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt110 : (1264527931642065773287637689914381361631121323648847462524309181535685476696124505833543363134512882125645911427750675293725254647415406093926400000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt111 : ((-19060115821404276336102876206778832901792923147675112327751735238887422165042528707156588557455952911278357237422002252366752326595001229905728758811 : Int) * 100000000000000000000 + (346573590279972654709 : Int) * 66297682022475538014542898916983117532685733653320693843194501216898146720605772491445678277106748994389064361063254604839662630858412843017248440320) * (1264527931642065773287637689914381361631121323648847462524309181535685476696124505833543363134512882125645911427750675293725254647415406093926400000000000000000000 : Int) = (4018976994252952251464259652697122608464803535501221462875964652960970580201897015418642958029944813078533558721956374170718823489088803057364329370182469961734801 : Int) * 66297682022475538014542898916983117532685733653320693843194501216898146720605772491445678277106748994389064361063254604839662630858412843017248440320 * 100000000000000000000 := rfl
  have hBridge112 : (((((2 : Rat) * (q11EdgeS001G036082F02LogY * q11EdgeS001G036082F02LogH0)) + ((2 : Rat) * (((-q11EdgeS001G036082F02LogY) * q11EdgeS001G036082F02LogP6) / ((1 : Rat) - (q11EdgeS001G036082F02LogY ^ 2))))) + ((q11EdgeS001G036082F02LogUp - q11EdgeS001G036082F02LogDown) / q11EdgeS001G036082F02LogDown)) + ((q11EdgeS001G036082F02LogK : Rat) * L2.hi)) = N3.frac (4018976994252952251464259652697122608464803535501221462875964652960970580201897015418642958029944813078533558721956374170718823489088803057364329370182469961734801) (1264527931642065773287637689914381361631121323648847462524309181535685476696124505833543363134512882125645911427750675293725254647415406093926400000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge102 hBridge107).trans (N3.add hInt108 hInt109 hInt110 hInt111)
  have hInt113 : 0 < (1264527931642065773287637689914381361631121323648847462524309181535685476696124505833543363134512882125645911427750675293725254647415406093926400000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt114 : (3494515088446 : Int) * 1264527931642065773287637689914381361631121323648847462524309181535685476696124505833543363134512882125645911427750675293725254647415406093926400000000000000000000 ≤ (4018976994198575206885645551906376759037506447795693825920318076049082643309557352150403432091127200378095490394884685104176793929082305147992817824537861192983919 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 960216548393498095596704175912190315030103671863139129177612314845000752585703016033763577961600641020199929818071556413479667527706626000276515239290050281734144 rfl
  have hInt115 : (4018976994198575206885645551906376759037506447795693825920318076049082643309557352150403432091127200378095490394884685104176793929082305147992817824537861192983919 : Int) * 1099511627776 < ((3494515088446 : Int)+1) * 1264527931642065773287637689914381361631121323648847462524309181535685476696124505833543363134512882125645911427750675293725254647415406093926400000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 304311383248567677690933514002191046601017651785708333346696866690684724110421489799779785172912241105445981609679118880245587119708780093649884760709949718265855 rfl
  have hBridge116 : (rdn ((((2 : Rat) * (q11EdgeS001G036082F02LogY * q11EdgeS001G036082F02LogH0)) - ((2 : Rat) * (((-q11EdgeS001G036082F02LogY) * q11EdgeS001G036082F02LogP6) / ((1 : Rat) - (q11EdgeS001G036082F02LogY ^ 2))))) + ((q11EdgeS001G036082F02LogK : Rat) * L2.lo))) = N3.frac (3494515088446) 1099511627776 := root129_rdn_cert (3494515088446 : Int) hInt113 hBridge92 hInt114 hInt115
  have hInt117 : 0 < (1264527931642065773287637689914381361631121323648847462524309181535685476696124505833543363134512882125645911427750675293725254647415406093926400000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt118 : ((3494515088495 : Int)-1) * 1264527931642065773287637689914381361631121323648847462524309181535685476696124505833543363134512882125645911427750675293725254647415406093926400000000000000000000 < (4018976994252952251464259652697122608464803535501221462875964652960970580201897015418642958029944813078533558721956374170718823489088803057364329370182469961734801 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 51068627854446936369592720945103227785209198776201822963056418926843896321484022875610072541973873564898194285408043356121029921978718165090825767255480337432575 rfl
  have hInt119 : (4018976994252952251464259652697122608464803535501221462875964652960970580201897015418642958029944813078533558721956374170718823489088803057364329370182469961734801 : Int) * 1099511627776 ≤ (3494515088495 : Int) * 1264527931642065773287637689914381361631121323648847462524309181535685476696124505833543363134512882125645911427750675293725254647415406093926400000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1213459303787618836918044968969278133845912124872645639561252762608841580374640482957933290592539008560747717142342631937604224725436687928835574232744519662567424 rfl
  have hBridge120 : (rup (((((2 : Rat) * (q11EdgeS001G036082F02LogY * q11EdgeS001G036082F02LogH0)) + ((2 : Rat) * (((-q11EdgeS001G036082F02LogY) * q11EdgeS001G036082F02LogP6) / ((1 : Rat) - (q11EdgeS001G036082F02LogY ^ 2))))) + ((q11EdgeS001G036082F02LogUp - q11EdgeS001G036082F02LogDown) / q11EdgeS001G036082F02LogDown)) + ((q11EdgeS001G036082F02LogK : Rat) * L2.hi))) = N3.frac (3494515088495) 1099511627776 := root129_rup_cert (3494515088495 : Int) hInt117 hBridge112 hInt118 hInt119
  have hBridge121 : q11EdgeS001G036082F02LogPositive.lo = N3.frac (1747257544223) (549755813888) := rfl
  have hBridge122 : q11EdgeS001G036082F02LogPositive.hi = N3.frac (3494515088495) (1099511627776) := rfl
  have hInt123 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt124 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt125 : (3494515088446 : Int) * 549755813888 = (1747257544223 : Int) * 1099511627776 := rfl
  have hBridge126 : (rdn ((((2 : Rat) * (q11EdgeS001G036082F02LogY * q11EdgeS001G036082F02LogH0)) - ((2 : Rat) * (((-q11EdgeS001G036082F02LogY) * q11EdgeS001G036082F02LogP6) / ((1 : Rat) - (q11EdgeS001G036082F02LogY ^ 2))))) + ((q11EdgeS001G036082F02LogK : Rat) * L2.lo))) = q11EdgeS001G036082F02LogPositive.lo := by simpa only [hBridge116, hBridge121] using N3.eq hInt123 hInt124 hInt125
  have hInt127 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt128 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt129 : (3494515088495 : Int) * 1099511627776 = (3494515088495 : Int) * 1099511627776 := rfl
  have hBridge130 : (rup (((((2 : Rat) * (q11EdgeS001G036082F02LogY * q11EdgeS001G036082F02LogH0)) + ((2 : Rat) * (((-q11EdgeS001G036082F02LogY) * q11EdgeS001G036082F02LogP6) / ((1 : Rat) - (q11EdgeS001G036082F02LogY ^ 2))))) + ((q11EdgeS001G036082F02LogUp - q11EdgeS001G036082F02LogDown) / q11EdgeS001G036082F02LogDown)) + ((q11EdgeS001G036082F02LogK : Rat) * L2.hi))) = q11EdgeS001G036082F02LogPositive.hi := by simpa only [hBridge120, hBridge122] using N3.eq hInt127 hInt128 hInt129
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge66, abs_of_neg hBridge16]
  exact ⟨hBridge126, hBridge130⟩
def q11EdgeS001G036082F02LogValue : QI := ⟨((1747257544223 : Rat) / 549755813888), ((3494515088495 : Rat) / 1099511627776)⟩
theorem q11EdgeS001G036082F02LogValue_exact : logI q11EdgeS001G036082F02LogArgument = q11EdgeS001G036082F02LogValue := by
  refine q11LogI082_exact q11EdgeS001G036082F02LogArgument q11EdgeS001G036082F02LogK q11EdgeS001G036082F02LogPositive q11EdgeS001G036082F02LogValue q11EdgeS001G036082F02LogK_exact q11EdgeS001G036082F02LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G036082F02LogArgument = N3.frac (9220309300793002442204939758982726284361) (384106902005645968101847480134025000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (384106902005645968101847480134025000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 384106902005645968101847480134024999999 rfl
  have hInt7 : (0 : Int) * 384106902005645968101847480134025000000 < (9220309300793002442204939758982726284361 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 9220309300793002442204939758982726284360 rfl
  have hBridge8 : (0 : Rat) < q11EdgeS001G036082F02LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS001G036082F02LogPositive.lo = N3.frac (1747257544223) (549755813888) := rfl
  have hBridge10 : q11EdgeS001G036082F02LogPositive.hi = N3.frac (3494515088495) (1099511627776) := rfl
  have hBridge11 : q11EdgeS001G036082F02LogValue.lo = N3.frac (1747257544223) (549755813888) := rfl
  have hBridge12 : q11EdgeS001G036082F02LogValue.hi = N3.frac (3494515088495) (1099511627776) := rfl
  have hInt13 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1747257544223 : Int) * 549755813888 = (1747257544223 : Int) * 549755813888 := rfl
  have hBridge16 : q11EdgeS001G036082F02LogPositive.lo = q11EdgeS001G036082F02LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (3494515088495 : Int) * 1099511627776 = (3494515088495 : Int) * 1099511627776 := rfl
  have hBridge20 : q11EdgeS001G036082F02LogPositive.hi = q11EdgeS001G036082F02LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS001G036082F02AtanMagnitude : Rat := ((95986490740336781981 : Rat) / 2627336321875000000)
def q11EdgeS001G036082F02AtanReduced : Rat := ((2627336321875000000 : Rat) / 95986490740336781981)
def q11EdgeS001G036082F02AtanRatio : Rat := ((2627336321875000000 : Rat) / 95986490740336781981)
def q11EdgeS001G036082F02AtanDown : Rat := ((30095764661 : Rat) / 1099511627776)
def q11EdgeS001G036082F02AtanUp : Rat := ((15047882331 : Rat) / 549755813888)
def q11EdgeS001G036082F02AtanIndex : Nat := 0
theorem q11EdgeS001G036082F02AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS001G036082F02AtanArgument = q11EdgeS001G036082F02AtanMagnitude := by
  have hBridge1 : q11EdgeS001G036082F02AtanArgument = N3.frac (95986490740336781981) (2627336321875000000) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (2627336321875000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2627336321874999999 rfl
  have hInt5 : (0 : Int) * 2627336321875000000 ≤ (95986490740336781981 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 95986490740336781981 rfl
  have hBridge6 : (0 : Rat) ≤ q11EdgeS001G036082F02AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS001G036082F02AtanMagnitude = N3.frac (95986490740336781981) (2627336321875000000) := rfl
  have hInt8 : (2627336321875000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (2627336321875000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (95986490740336781981 : Int) * 2627336321875000000 = (95986490740336781981 : Int) * 2627336321875000000 := rfl
  have hBridge11 : q11EdgeS001G036082F02AtanArgument = q11EdgeS001G036082F02AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS001G036082F02AtanReduced_exact : q11AtanPArg082 q11EdgeS001G036082F02AtanMagnitude = q11EdgeS001G036082F02AtanReduced := by
  have hBridge1 : q11EdgeS001G036082F02AtanMagnitude = N3.frac (95986490740336781981) (2627336321875000000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (2627336321875000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2627336321874999999 rfl
  have hInt5 : (1 : Int) * 2627336321875000000 < (95986490740336781981 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 93359154418461781980 rfl
  have hBridge6 : (1 : Rat) < q11EdgeS001G036082F02AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (2627336321875000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (95986490740336781981 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (95986490740336781981 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) * 2627336321875000000 * (95986490740336781981 : Int) = (2627336321875000000 : Int) * 1 * (95986490740336781981 : Int) := rfl
  have hBridge12 : ((1 : Rat) / q11EdgeS001G036082F02AtanMagnitude) = N3.frac (2627336321875000000) (95986490740336781981) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS001G036082F02AtanReduced = N3.frac (2627336321875000000) (95986490740336781981) := rfl
  have hInt14 : (95986490740336781981 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (95986490740336781981 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (2627336321875000000 : Int) * 95986490740336781981 = (2627336321875000000 : Int) * 95986490740336781981 := rfl
  have hBridge17 : ((1 : Rat) / q11EdgeS001G036082F02AtanMagnitude) = q11EdgeS001G036082F02AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS001G036082F02AtanIndex_exact : atIdx q11EdgeS001G036082F02AtanReduced = q11EdgeS001G036082F02AtanIndex := by
  have hBridge1 : q11EdgeS001G036082F02AtanReduced = N3.frac (2627336321875000000) (95986490740336781981) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (95986490740336781981 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 95986490740336781980 rfl
  have hInt11 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt12 : (2627336321875000000 : Int) * 8 < (1 : Int) * 95986490740336781981 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 74967800165336781980 rfl
  have hBridge13 : q11EdgeS001G036082F02AtanReduced < ((1 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge9] using N3.lt hInt10 hInt11 hInt12
  simp only [atIdx, if_pos hBridge13, q11EdgeS001G036082F02AtanIndex]
theorem q11EdgeS001G036082F02AtanRatio_exact : (q11EdgeS001G036082F02AtanReduced - (q11EdgeS001G036082F02AtanIndex : Rat) / 4) / (1 + q11EdgeS001G036082F02AtanReduced * ((q11EdgeS001G036082F02AtanIndex : Rat) / 4)) = q11EdgeS001G036082F02AtanRatio := by
  have hBridge1 : q11EdgeS001G036082F02AtanReduced = N3.frac (2627336321875000000) (95986490740336781981) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge3 : (q11EdgeS001G036082F02AtanIndex : Rat) = (0 : Rat) := by simp only [q11EdgeS001G036082F02AtanIndex, Nat.cast_zero]
  have hBridge4 : (q11EdgeS001G036082F02AtanIndex : Rat) = N3.frac (0) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (0 : Int) * 1 * (1 : Int) = (0 : Int) * 1 * (4 : Int) := rfl
  have hBridge11 : ((q11EdgeS001G036082F02AtanIndex : Rat) / (4 : Rat)) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (95986490740336781981 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (95986490740336781981 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : ((2627336321875000000 : Int) * 1 - (0 : Int) * 95986490740336781981) * (95986490740336781981 : Int) = (2627336321875000000 : Int) * 95986490740336781981 * 1 := rfl
  have hBridge16 : (q11EdgeS001G036082F02AtanReduced - ((q11EdgeS001G036082F02AtanIndex : Rat) / (4 : Rat))) = N3.frac (2627336321875000000) (95986490740336781981) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (95986490740336781981 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (2627336321875000000 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 95986490740336781981 * 1 := rfl
  have hBridge22 : (q11EdgeS001G036082F02AtanReduced * ((q11EdgeS001G036082F02AtanIndex : Rat) / (4 : Rat))) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : ((1 : Int) * 1 + (0 : Int) * 1) * (1 : Int) = (1 : Int) * 1 * 1 := rfl
  have hBridge27 : ((1 : Rat) + (q11EdgeS001G036082F02AtanReduced * ((q11EdgeS001G036082F02AtanIndex : Rat) / (4 : Rat)))) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (95986490740336781981 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (95986490740336781981 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (2627336321875000000 : Int) * 1 * (95986490740336781981 : Int) = (2627336321875000000 : Int) * 95986490740336781981 * (1 : Int) := rfl
  have hBridge33 : ((q11EdgeS001G036082F02AtanReduced - ((q11EdgeS001G036082F02AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS001G036082F02AtanReduced * ((q11EdgeS001G036082F02AtanIndex : Rat) / (4 : Rat))))) = N3.frac (2627336321875000000) (95986490740336781981) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS001G036082F02AtanRatio = N3.frac (2627336321875000000) (95986490740336781981) := rfl
  have hInt35 : (95986490740336781981 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (95986490740336781981 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (2627336321875000000 : Int) * 95986490740336781981 = (2627336321875000000 : Int) * 95986490740336781981 := rfl
  have hBridge38 : ((q11EdgeS001G036082F02AtanReduced - ((q11EdgeS001G036082F02AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS001G036082F02AtanReduced * ((q11EdgeS001G036082F02AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS001G036082F02AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS001G036082F02AtanDown_exact : rdn q11EdgeS001G036082F02AtanRatio = q11EdgeS001G036082F02AtanDown := by
  have hBridge1 : q11EdgeS001G036082F02AtanRatio = N3.frac (2627336321875000000) (95986490740336781981) := rfl
  have hInt2 : 0 < (95986490740336781981 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : (30095764661 : Int) * 95986490740336781981 ≤ (2627336321875000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 23358476017758626559 rfl
  have hInt4 : (2627336321875000000 : Int) * 1099511627776 < ((30095764661 : Int)+1) * 95986490740336781981 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 72628014722578155421 rfl
  have hBridge5 : (rdn q11EdgeS001G036082F02AtanRatio) = N3.frac (30095764661) 1099511627776 := root129_rdn_cert (30095764661 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS001G036082F02AtanDown = N3.frac (30095764661) (1099511627776) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (30095764661 : Int) * 1099511627776 = (30095764661 : Int) * 1099511627776 := rfl
  have hBridge10 : (rdn q11EdgeS001G036082F02AtanRatio) = q11EdgeS001G036082F02AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS001G036082F02AtanUp_exact : rup q11EdgeS001G036082F02AtanRatio = q11EdgeS001G036082F02AtanUp := by
  have hBridge1 : q11EdgeS001G036082F02AtanRatio = N3.frac (2627336321875000000) (95986490740336781981) := rfl
  have hInt2 : 0 < (95986490740336781981 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : ((30095764662 : Int)-1) * 95986490740336781981 < (2627336321875000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 23358476017758626558 rfl
  have hInt4 : (2627336321875000000 : Int) * 1099511627776 ≤ (30095764662 : Int) * 95986490740336781981 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 72628014722578155422 rfl
  have hBridge5 : (rup q11EdgeS001G036082F02AtanRatio) = N3.frac (30095764662) 1099511627776 := root129_rup_cert (30095764662 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS001G036082F02AtanUp = N3.frac (15047882331) (549755813888) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (30095764662 : Int) * 549755813888 = (15047882331 : Int) * 1099511627776 := rfl
  have hBridge10 : (rup q11EdgeS001G036082F02AtanRatio) = q11EdgeS001G036082F02AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS001G036082F02AtanH0 : Rat := ((8945262274934897056699035613435631839136044930873826229390452717174487118564625151243303308294058946310552560912352509902973 : Rat) / (3465 * 2 ^ 400))
def q11EdgeS001G036082F02AtanH1 : Rat := ((2465956590508127385487221329125826476016370018048283668980543693651795856582124151121324033909992027 : Rat) / (3465 * 2 ^ 320))
def q11EdgeS001G036082F02AtanH2 : Rat := ((1223770135065544185487004921609010114578347555144684785222434075830227463693 : Rat) / (3465 * 2 ^ 240))
def q11EdgeS001G036082F02AtanH3 : Rat := ((144604399499122620260001335442678880056801308646415 : Rat) / (693 * 2 ^ 160))
def q11EdgeS001G036082F02AtanH4 : Rat := ((13290032220306148253763647 : Rat) / (99 * 2 ^ 80))
def q11EdgeS001G036082F02AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS001G036082F02AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS001G036082F02AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS001G036082F02AtanP1 : Rat := ((905755050530296444921 : Rat) / (1 * 2 ^ 80))
def q11EdgeS001G036082F02AtanP2 : Rat := ((820392211561139866249699521595851186696241 : Rat) / (1 * 2 ^ 160))
def q11EdgeS001G036082F02AtanP3 : Rat := ((743074389037221890843739289174687360585367450615025653414241961 : Rat) / (1 * 2 ^ 240))
def q11EdgeS001G036082F02AtanP4 : Rat := ((673043380790178072420548486710055875200875811960238268053116537088440647668403530081 : Rat) / (1 * 2 ^ 320))
def q11EdgeS001G036082F02AtanP5 : Rat := ((609612441376689291604819811246636334476612077026129900320497617463033360863441742430757778711600983168601 : Rat) / (1 * 2 ^ 400))
def q11EdgeS001G036082F02AtanP6 : Rat := ((552159547643040588593658002715533492198561996949700188838657839693210639966831916990163784362239695144754174299647468253125521 : Rat) / (1 * 2 ^ 480))
theorem q11EdgeS001G036082F02AtanH6_exact : hsum (-q11EdgeS001G036082F02AtanDown ^ 2) 6 0 = q11EdgeS001G036082F02AtanH6 := by
  have hBridge1 : q11EdgeS001G036082F02AtanDown = N3.frac (30095764661) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (30095764661 : Int) * (30095764661 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (905755050530296444921 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS001G036082F02AtanDown * q11EdgeS001G036082F02AtanDown) = N3.frac (905755050530296444921) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G036082F02AtanDown ^ 2) = (q11EdgeS001G036082F02AtanDown * q11EdgeS001G036082F02AtanDown) := pow_two q11EdgeS001G036082F02AtanDown
  have hBridge8 : (q11EdgeS001G036082F02AtanDown ^ 2) = N3.frac (905755050530296444921) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G036082F02AtanDown ^ 2)) = N3.frac (-905755050530296444921) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (905755050530296444921) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G036082F02AtanH6 = N3.frac (0) (1) := rfl
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge15 : (0 : Rat) = q11EdgeS001G036082F02AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS001G036082F02AtanH5_exact : hsum (-q11EdgeS001G036082F02AtanDown ^ 2) 5 1 = q11EdgeS001G036082F02AtanH5 := by
  have hBridge1 : q11EdgeS001G036082F02AtanDown = N3.frac (30095764661) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (30095764661 : Int) * (30095764661 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (905755050530296444921 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS001G036082F02AtanDown * q11EdgeS001G036082F02AtanDown) = N3.frac (905755050530296444921) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G036082F02AtanDown ^ 2) = (q11EdgeS001G036082F02AtanDown * q11EdgeS001G036082F02AtanDown) := pow_two q11EdgeS001G036082F02AtanDown
  have hBridge8 : (q11EdgeS001G036082F02AtanDown ^ 2) = N3.frac (905755050530296444921) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G036082F02AtanDown ^ 2)) = N3.frac (-905755050530296444921) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (905755050530296444921) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G036082F02AtanH5 = N3.frac (1) (11) := rfl
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G036082F02AtanH6 = N3.frac (0) (1) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (-905755050530296444921 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS001G036082F02AtanDown ^ 2)) * q11EdgeS001G036082F02AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS001G036082F02AtanDown ^ 2)) * q11EdgeS001G036082F02AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS001G036082F02AtanDown ^ 2)) * q11EdgeS001G036082F02AtanH6)) = q11EdgeS001G036082F02AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G036082F02AtanDown ^ 2) 5 0 q11EdgeS001G036082F02AtanH6 q11EdgeS001G036082F02AtanH5 q11EdgeS001G036082F02AtanH6_exact hBridge33
private theorem root158SharedFracBridge_6fea4b77b990e075 : q11EdgeS001G036082F02AtanH4 = N3.frac (13290032220306148253763647) (((99 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS001G036082F02AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G036082F02AtanH4_exact : hsum (-q11EdgeS001G036082F02AtanDown ^ 2) 4 2 = q11EdgeS001G036082F02AtanH4 := by
  have hBridge1 : q11EdgeS001G036082F02AtanDown = N3.frac (30095764661) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (30095764661 : Int) * (30095764661 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (905755050530296444921 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS001G036082F02AtanDown * q11EdgeS001G036082F02AtanDown) = N3.frac (905755050530296444921) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G036082F02AtanDown ^ 2) = (q11EdgeS001G036082F02AtanDown * q11EdgeS001G036082F02AtanDown) := pow_two q11EdgeS001G036082F02AtanDown
  have hBridge8 : (q11EdgeS001G036082F02AtanDown ^ 2) = N3.frac (905755050530296444921) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G036082F02AtanDown ^ 2)) = N3.frac (-905755050530296444921) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (905755050530296444921) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G036082F02AtanH4 = N3.frac (13290032220306148253763647) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_6fea4b77b990e075
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G036082F02AtanH5 = N3.frac (1) (11) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-905755050530296444921 : Int) * (1 : Int) * (((11 * 2 ^ 80 : Nat) : Int) : Int) = (-905755050530296444921 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS001G036082F02AtanDown ^ 2)) * q11EdgeS001G036082F02AtanH5) = N3.frac (-905755050530296444921) (((11 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 80 : Nat) : Int) + (-905755050530296444921 : Int) * 9) * (((99 * 2 ^ 80 : Nat) : Int) : Int) = (13290032220306148253763647 : Int) * 9 * ((11 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS001G036082F02AtanDown ^ 2)) * q11EdgeS001G036082F02AtanH5)) = N3.frac (13290032220306148253763647) (((99 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (13290032220306148253763647 : Int) * ((99 * 2 ^ 80 : Nat) : Int) = (13290032220306148253763647 : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS001G036082F02AtanDown ^ 2)) * q11EdgeS001G036082F02AtanH5)) = q11EdgeS001G036082F02AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G036082F02AtanDown ^ 2) 4 1 q11EdgeS001G036082F02AtanH5 q11EdgeS001G036082F02AtanH4 q11EdgeS001G036082F02AtanH5_exact hBridge33
private theorem root158SharedFracBridge_20c006421724f2e4 : q11EdgeS001G036082F02AtanH3 = N3.frac (144604399499122620260001335442678880056801308646415) (((693 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS001G036082F02AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G036082F02AtanH3_exact : hsum (-q11EdgeS001G036082F02AtanDown ^ 2) 3 3 = q11EdgeS001G036082F02AtanH3 := by
  have hBridge1 : q11EdgeS001G036082F02AtanDown = N3.frac (30095764661) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (30095764661 : Int) * (30095764661 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (905755050530296444921 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS001G036082F02AtanDown * q11EdgeS001G036082F02AtanDown) = N3.frac (905755050530296444921) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G036082F02AtanDown ^ 2) = (q11EdgeS001G036082F02AtanDown * q11EdgeS001G036082F02AtanDown) := pow_two q11EdgeS001G036082F02AtanDown
  have hBridge8 : (q11EdgeS001G036082F02AtanDown ^ 2) = N3.frac (905755050530296444921) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G036082F02AtanDown ^ 2)) = N3.frac (-905755050530296444921) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (905755050530296444921) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G036082F02AtanH3 = N3.frac (144604399499122620260001335442678880056801308646415) (((693 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_20c006421724f2e4
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G036082F02AtanH4 = N3.frac (13290032220306148253763647) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_6fea4b77b990e075
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((99 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt23 : (-905755050530296444921 : Int) * (13290032220306148253763647 : Int) * (((99 * 2 ^ 160 : Nat) : Int) : Int) = (-12037513805252663166208999461876984162287586887 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS001G036082F02AtanDown ^ 2)) * q11EdgeS001G036082F02AtanH4) = N3.frac (-12037513805252663166208999461876984162287586887) (((99 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((99 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt27 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt28 : ((1 : Int) * ((99 * 2 ^ 160 : Nat) : Int) + (-12037513805252663166208999461876984162287586887 : Int) * 7) * (((693 * 2 ^ 160 : Nat) : Int) : Int) = (144604399499122620260001335442678880056801308646415 : Int) * 7 * ((99 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS001G036082F02AtanDown ^ 2)) * q11EdgeS001G036082F02AtanH4)) = N3.frac (144604399499122620260001335442678880056801308646415) (((693 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt31 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt32 : (144604399499122620260001335442678880056801308646415 : Int) * ((693 * 2 ^ 160 : Nat) : Int) = (144604399499122620260001335442678880056801308646415 : Int) * ((693 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS001G036082F02AtanDown ^ 2)) * q11EdgeS001G036082F02AtanH4)) = q11EdgeS001G036082F02AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G036082F02AtanDown ^ 2) 3 2 q11EdgeS001G036082F02AtanH4 q11EdgeS001G036082F02AtanH3 q11EdgeS001G036082F02AtanH4_exact hBridge33
private theorem root158SharedFracBridge_02d0470530afbbb6 : q11EdgeS001G036082F02AtanH2 = N3.frac (1223770135065544185487004921609010114578347555144684785222434075830227463693) (((3465 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS001G036082F02AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G036082F02AtanH2_exact : hsum (-q11EdgeS001G036082F02AtanDown ^ 2) 2 4 = q11EdgeS001G036082F02AtanH2 := by
  have hBridge1 : q11EdgeS001G036082F02AtanDown = N3.frac (30095764661) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (30095764661 : Int) * (30095764661 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (905755050530296444921 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS001G036082F02AtanDown * q11EdgeS001G036082F02AtanDown) = N3.frac (905755050530296444921) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G036082F02AtanDown ^ 2) = (q11EdgeS001G036082F02AtanDown * q11EdgeS001G036082F02AtanDown) := pow_two q11EdgeS001G036082F02AtanDown
  have hBridge8 : (q11EdgeS001G036082F02AtanDown ^ 2) = N3.frac (905755050530296444921) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G036082F02AtanDown ^ 2)) = N3.frac (-905755050530296444921) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (905755050530296444921) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G036082F02AtanH2 = N3.frac (1223770135065544185487004921609010114578347555144684785222434075830227463693) (((3465 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_02d0470530afbbb6
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G036082F02AtanH3 = N3.frac (144604399499122620260001335442678880056801308646415) (((693 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_20c006421724f2e4
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt22 : (((693 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt23 : (-905755050530296444921 : Int) * (144604399499122620260001335442678880056801308646415 : Int) * (((693 * 2 ^ 240 : Nat) : Int) : Int) = (-130976165175230982844049281166483378019757078023830551167804333111608215 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((693 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS001G036082F02AtanDown ^ 2)) * q11EdgeS001G036082F02AtanH3) = N3.frac (-130976165175230982844049281166483378019757078023830551167804333111608215) (((693 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((693 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt27 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((693 * 2 ^ 240 : Nat) : Int) + (-130976165175230982844049281166483378019757078023830551167804333111608215 : Int) * 5) * (((3465 * 2 ^ 240 : Nat) : Int) : Int) = (1223770135065544185487004921609010114578347555144684785222434075830227463693 : Int) * 5 * ((693 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS001G036082F02AtanDown ^ 2)) * q11EdgeS001G036082F02AtanH3)) = N3.frac (1223770135065544185487004921609010114578347555144684785222434075830227463693) (((3465 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (1223770135065544185487004921609010114578347555144684785222434075830227463693 : Int) * ((3465 * 2 ^ 240 : Nat) : Int) = (1223770135065544185487004921609010114578347555144684785222434075830227463693 : Int) * ((3465 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS001G036082F02AtanDown ^ 2)) * q11EdgeS001G036082F02AtanH3)) = q11EdgeS001G036082F02AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G036082F02AtanDown ^ 2) 2 3 q11EdgeS001G036082F02AtanH3 q11EdgeS001G036082F02AtanH2 q11EdgeS001G036082F02AtanH3_exact hBridge33
private theorem root158SharedFracBridge_f6836d81142ec630 : q11EdgeS001G036082F02AtanH1 = N3.frac (2465956590508127385487221329125826476016370018048283668980543693651795856582124151121324033909992027) (((3465 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS001G036082F02AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G036082F02AtanH1_exact : hsum (-q11EdgeS001G036082F02AtanDown ^ 2) 1 5 = q11EdgeS001G036082F02AtanH1 := by
  have hBridge1 : q11EdgeS001G036082F02AtanDown = N3.frac (30095764661) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (30095764661 : Int) * (30095764661 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (905755050530296444921 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS001G036082F02AtanDown * q11EdgeS001G036082F02AtanDown) = N3.frac (905755050530296444921) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G036082F02AtanDown ^ 2) = (q11EdgeS001G036082F02AtanDown * q11EdgeS001G036082F02AtanDown) := pow_two q11EdgeS001G036082F02AtanDown
  have hBridge8 : (q11EdgeS001G036082F02AtanDown ^ 2) = N3.frac (905755050530296444921) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G036082F02AtanDown ^ 2)) = N3.frac (-905755050530296444921) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (905755050530296444921) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G036082F02AtanH1 = N3.frac (2465956590508127385487221329125826476016370018048283668980543693651795856582124151121324033909992027) (((3465 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_f6836d81142ec630
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G036082F02AtanH2 = N3.frac (1223770135065544185487004921609010114578347555144684785222434075830227463693) (((3465 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_02d0470530afbbb6
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-905755050530296444921 : Int) * (1223770135065544185487004921609010114578347555144684785222434075830227463693 : Int) * (((3465 * 2 ^ 320 : Nat) : Int) : Int) = (-1108435980523759679028741500006216349753705273650280308289363382867926694515684155197176501753253 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((3465 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS001G036082F02AtanDown ^ 2)) * q11EdgeS001G036082F02AtanH2) = N3.frac (-1108435980523759679028741500006216349753705273650280308289363382867926694515684155197176501753253) (((3465 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 320 : Nat) : Int) + (-1108435980523759679028741500006216349753705273650280308289363382867926694515684155197176501753253 : Int) * 3) * (((3465 * 2 ^ 320 : Nat) : Int) : Int) = (2465956590508127385487221329125826476016370018048283668980543693651795856582124151121324033909992027 : Int) * 3 * ((3465 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS001G036082F02AtanDown ^ 2)) * q11EdgeS001G036082F02AtanH2)) = N3.frac (2465956590508127385487221329125826476016370018048283668980543693651795856582124151121324033909992027) (((3465 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (2465956590508127385487221329125826476016370018048283668980543693651795856582124151121324033909992027 : Int) * ((3465 * 2 ^ 320 : Nat) : Int) = (2465956590508127385487221329125826476016370018048283668980543693651795856582124151121324033909992027 : Int) * ((3465 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS001G036082F02AtanDown ^ 2)) * q11EdgeS001G036082F02AtanH2)) = q11EdgeS001G036082F02AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G036082F02AtanDown ^ 2) 1 4 q11EdgeS001G036082F02AtanH2 q11EdgeS001G036082F02AtanH1 q11EdgeS001G036082F02AtanH2_exact hBridge33
private theorem root158SharedFracBridge_38b3c8a21ea3c33a : q11EdgeS001G036082F02AtanH0 = N3.frac (8945262274934897056699035613435631839136044930873826229390452717174487118564625151243303308294058946310552560912352509902973) (((3465 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS001G036082F02AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G036082F02AtanH0_exact : hsum (-q11EdgeS001G036082F02AtanDown ^ 2) 0 6 = q11EdgeS001G036082F02AtanH0 := by
  have hBridge1 : q11EdgeS001G036082F02AtanDown = N3.frac (30095764661) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (30095764661 : Int) * (30095764661 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (905755050530296444921 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS001G036082F02AtanDown * q11EdgeS001G036082F02AtanDown) = N3.frac (905755050530296444921) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G036082F02AtanDown ^ 2) = (q11EdgeS001G036082F02AtanDown * q11EdgeS001G036082F02AtanDown) := pow_two q11EdgeS001G036082F02AtanDown
  have hBridge8 : (q11EdgeS001G036082F02AtanDown ^ 2) = N3.frac (905755050530296444921) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G036082F02AtanDown ^ 2)) = N3.frac (-905755050530296444921) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (905755050530296444921) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G036082F02AtanH0 = N3.frac (8945262274934897056699035613435631839136044930873826229390452717174487118564625151243303308294058946310552560912352509902973) (((3465 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_38b3c8a21ea3c33a
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G036082F02AtanH1 = N3.frac (2465956590508127385487221329125826476016370018048283668980543693651795856582124151121324033909992027) (((3465 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_f6836d81142ec630
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-905755050530296444921 : Int) * (2465956590508127385487221329125826476016370018048283668980543693651795856582124151121324033909992027 : Int) * (((3465 * 2 ^ 400 : Nat) : Int) : Int) = (-2233552636241206458724317554804305416385641279433242567781953238856891723729588148417840821618639614851929973217554644867 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((3465 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS001G036082F02AtanDown ^ 2)) * q11EdgeS001G036082F02AtanH1) = N3.frac (-2233552636241206458724317554804305416385641279433242567781953238856891723729588148417840821618639614851929973217554644867) (((3465 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 400 : Nat) : Int) + (-2233552636241206458724317554804305416385641279433242567781953238856891723729588148417840821618639614851929973217554644867 : Int) * 1) * (((3465 * 2 ^ 400 : Nat) : Int) : Int) = (8945262274934897056699035613435631839136044930873826229390452717174487118564625151243303308294058946310552560912352509902973 : Int) * 1 * ((3465 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS001G036082F02AtanDown ^ 2)) * q11EdgeS001G036082F02AtanH1)) = N3.frac (8945262274934897056699035613435631839136044930873826229390452717174487118564625151243303308294058946310552560912352509902973) (((3465 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (8945262274934897056699035613435631839136044930873826229390452717174487118564625151243303308294058946310552560912352509902973 : Int) * ((3465 * 2 ^ 400 : Nat) : Int) = (8945262274934897056699035613435631839136044930873826229390452717174487118564625151243303308294058946310552560912352509902973 : Int) * ((3465 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS001G036082F02AtanDown ^ 2)) * q11EdgeS001G036082F02AtanH1)) = q11EdgeS001G036082F02AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G036082F02AtanDown ^ 2) 0 5 q11EdgeS001G036082F02AtanH1 q11EdgeS001G036082F02AtanH0 q11EdgeS001G036082F02AtanH1_exact hBridge33
theorem q11EdgeS001G036082F02AtanP0_exact : (q11EdgeS001G036082F02AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS001G036082F02AtanP0 := by
  have hBridge1 : q11EdgeS001G036082F02AtanP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS001G036082F02AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_0e51ac76ff08cfe2 : q11EdgeS001G036082F02AtanP1 = N3.frac (905755050530296444921) (((1 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS001G036082F02AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G036082F02AtanP1_exact : (q11EdgeS001G036082F02AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS001G036082F02AtanP1 := by
  have hBridge1 : q11EdgeS001G036082F02AtanP1 = N3.frac (905755050530296444921) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_0e51ac76ff08cfe2
  have hBridge2 : q11EdgeS001G036082F02AtanP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS001G036082F02AtanDown = N3.frac (30095764661) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (30095764661 : Int) * (30095764661 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (905755050530296444921 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS001G036082F02AtanDown * q11EdgeS001G036082F02AtanDown) = N3.frac (905755050530296444921) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G036082F02AtanDown ^ 2) = (q11EdgeS001G036082F02AtanDown * q11EdgeS001G036082F02AtanDown) := pow_two q11EdgeS001G036082F02AtanDown
  have hBridge10 : (q11EdgeS001G036082F02AtanDown ^ 2) = N3.frac (905755050530296444921) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (905755050530296444921 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (905755050530296444921 : Int) * 1 * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G036082F02AtanP0 * (q11EdgeS001G036082F02AtanDown ^ 2)) = N3.frac (905755050530296444921) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (905755050530296444921 : Int) * ((1 * 2 ^ 80 : Nat) : Int) = (905755050530296444921 : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G036082F02AtanP0 * (q11EdgeS001G036082F02AtanDown ^ 2)) = q11EdgeS001G036082F02AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G036082F02AtanDown ^ 2) 0 q11EdgeS001G036082F02AtanP0 q11EdgeS001G036082F02AtanP1 q11EdgeS001G036082F02AtanP0_exact hBridge19
private theorem root158SharedFracBridge_a11f31ec7b6bd3cc : q11EdgeS001G036082F02AtanP2 = N3.frac (820392211561139866249699521595851186696241) (((1 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS001G036082F02AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G036082F02AtanP2_exact : (q11EdgeS001G036082F02AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS001G036082F02AtanP2 := by
  have hBridge1 : q11EdgeS001G036082F02AtanP2 = N3.frac (820392211561139866249699521595851186696241) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_a11f31ec7b6bd3cc
  have hBridge2 : q11EdgeS001G036082F02AtanP1 = N3.frac (905755050530296444921) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_0e51ac76ff08cfe2
  have hBridge3 : q11EdgeS001G036082F02AtanDown = N3.frac (30095764661) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (30095764661 : Int) * (30095764661 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (905755050530296444921 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS001G036082F02AtanDown * q11EdgeS001G036082F02AtanDown) = N3.frac (905755050530296444921) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G036082F02AtanDown ^ 2) = (q11EdgeS001G036082F02AtanDown * q11EdgeS001G036082F02AtanDown) := pow_two q11EdgeS001G036082F02AtanDown
  have hBridge10 : (q11EdgeS001G036082F02AtanDown ^ 2) = N3.frac (905755050530296444921) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (905755050530296444921 : Int) * (905755050530296444921 : Int) * (((1 * 2 ^ 160 : Nat) : Int) : Int) = (820392211561139866249699521595851186696241 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G036082F02AtanP1 * (q11EdgeS001G036082F02AtanDown ^ 2)) = N3.frac (820392211561139866249699521595851186696241) (((1 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (820392211561139866249699521595851186696241 : Int) * ((1 * 2 ^ 160 : Nat) : Int) = (820392211561139866249699521595851186696241 : Int) * ((1 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G036082F02AtanP1 * (q11EdgeS001G036082F02AtanDown ^ 2)) = q11EdgeS001G036082F02AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G036082F02AtanDown ^ 2) 1 q11EdgeS001G036082F02AtanP1 q11EdgeS001G036082F02AtanP2 q11EdgeS001G036082F02AtanP1_exact hBridge19
private theorem root158SharedFracBridge_b43478b64c0a21a7 : q11EdgeS001G036082F02AtanP3 = N3.frac (743074389037221890843739289174687360585367450615025653414241961) (((1 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS001G036082F02AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G036082F02AtanP3_exact : (q11EdgeS001G036082F02AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS001G036082F02AtanP3 := by
  have hBridge1 : q11EdgeS001G036082F02AtanP3 = N3.frac (743074389037221890843739289174687360585367450615025653414241961) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_b43478b64c0a21a7
  have hBridge2 : q11EdgeS001G036082F02AtanP2 = N3.frac (820392211561139866249699521595851186696241) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_a11f31ec7b6bd3cc
  have hBridge3 : q11EdgeS001G036082F02AtanDown = N3.frac (30095764661) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (30095764661 : Int) * (30095764661 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (905755050530296444921 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS001G036082F02AtanDown * q11EdgeS001G036082F02AtanDown) = N3.frac (905755050530296444921) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G036082F02AtanDown ^ 2) = (q11EdgeS001G036082F02AtanDown * q11EdgeS001G036082F02AtanDown) := pow_two q11EdgeS001G036082F02AtanDown
  have hBridge10 : (q11EdgeS001G036082F02AtanDown ^ 2) = N3.frac (905755050530296444921) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (820392211561139866249699521595851186696241 : Int) * (905755050530296444921 : Int) * (((1 * 2 ^ 240 : Nat) : Int) : Int) = (743074389037221890843739289174687360585367450615025653414241961 : Int) * ((1 * 2 ^ 160 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G036082F02AtanP2 * (q11EdgeS001G036082F02AtanDown ^ 2)) = N3.frac (743074389037221890843739289174687360585367450615025653414241961) (((1 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (743074389037221890843739289174687360585367450615025653414241961 : Int) * ((1 * 2 ^ 240 : Nat) : Int) = (743074389037221890843739289174687360585367450615025653414241961 : Int) * ((1 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G036082F02AtanP2 * (q11EdgeS001G036082F02AtanDown ^ 2)) = q11EdgeS001G036082F02AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G036082F02AtanDown ^ 2) 2 q11EdgeS001G036082F02AtanP2 q11EdgeS001G036082F02AtanP3 q11EdgeS001G036082F02AtanP2_exact hBridge19
private theorem root158SharedFracBridge_d2bedee8da74bf78 : q11EdgeS001G036082F02AtanP4 = N3.frac (673043380790178072420548486710055875200875811960238268053116537088440647668403530081) (((1 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS001G036082F02AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G036082F02AtanP4_exact : (q11EdgeS001G036082F02AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS001G036082F02AtanP4 := by
  have hBridge1 : q11EdgeS001G036082F02AtanP4 = N3.frac (673043380790178072420548486710055875200875811960238268053116537088440647668403530081) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_d2bedee8da74bf78
  have hBridge2 : q11EdgeS001G036082F02AtanP3 = N3.frac (743074389037221890843739289174687360585367450615025653414241961) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_b43478b64c0a21a7
  have hBridge3 : q11EdgeS001G036082F02AtanDown = N3.frac (30095764661) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (30095764661 : Int) * (30095764661 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (905755050530296444921 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS001G036082F02AtanDown * q11EdgeS001G036082F02AtanDown) = N3.frac (905755050530296444921) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G036082F02AtanDown ^ 2) = (q11EdgeS001G036082F02AtanDown * q11EdgeS001G036082F02AtanDown) := pow_two q11EdgeS001G036082F02AtanDown
  have hBridge10 : (q11EdgeS001G036082F02AtanDown ^ 2) = N3.frac (905755050530296444921) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (743074389037221890843739289174687360585367450615025653414241961 : Int) * (905755050530296444921 : Int) * (((1 * 2 ^ 320 : Nat) : Int) : Int) = (673043380790178072420548486710055875200875811960238268053116537088440647668403530081 : Int) * ((1 * 2 ^ 240 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G036082F02AtanP3 * (q11EdgeS001G036082F02AtanDown ^ 2)) = N3.frac (673043380790178072420548486710055875200875811960238268053116537088440647668403530081) (((1 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (673043380790178072420548486710055875200875811960238268053116537088440647668403530081 : Int) * ((1 * 2 ^ 320 : Nat) : Int) = (673043380790178072420548486710055875200875811960238268053116537088440647668403530081 : Int) * ((1 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G036082F02AtanP3 * (q11EdgeS001G036082F02AtanDown ^ 2)) = q11EdgeS001G036082F02AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G036082F02AtanDown ^ 2) 3 q11EdgeS001G036082F02AtanP3 q11EdgeS001G036082F02AtanP4 q11EdgeS001G036082F02AtanP3_exact hBridge19
private theorem root158SharedFracBridge_ceb5589c944fe472 : q11EdgeS001G036082F02AtanP5 = N3.frac (609612441376689291604819811246636334476612077026129900320497617463033360863441742430757778711600983168601) (((1 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS001G036082F02AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G036082F02AtanP5_exact : (q11EdgeS001G036082F02AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS001G036082F02AtanP5 := by
  have hBridge1 : q11EdgeS001G036082F02AtanP5 = N3.frac (609612441376689291604819811246636334476612077026129900320497617463033360863441742430757778711600983168601) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_ceb5589c944fe472
  have hBridge2 : q11EdgeS001G036082F02AtanP4 = N3.frac (673043380790178072420548486710055875200875811960238268053116537088440647668403530081) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_d2bedee8da74bf78
  have hBridge3 : q11EdgeS001G036082F02AtanDown = N3.frac (30095764661) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (30095764661 : Int) * (30095764661 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (905755050530296444921 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS001G036082F02AtanDown * q11EdgeS001G036082F02AtanDown) = N3.frac (905755050530296444921) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G036082F02AtanDown ^ 2) = (q11EdgeS001G036082F02AtanDown * q11EdgeS001G036082F02AtanDown) := pow_two q11EdgeS001G036082F02AtanDown
  have hBridge10 : (q11EdgeS001G036082F02AtanDown ^ 2) = N3.frac (905755050530296444921) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (673043380790178072420548486710055875200875811960238268053116537088440647668403530081 : Int) * (905755050530296444921 : Int) * (((1 * 2 ^ 400 : Nat) : Int) : Int) = (609612441376689291604819811246636334476612077026129900320497617463033360863441742430757778711600983168601 : Int) * ((1 * 2 ^ 320 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G036082F02AtanP4 * (q11EdgeS001G036082F02AtanDown ^ 2)) = N3.frac (609612441376689291604819811246636334476612077026129900320497617463033360863441742430757778711600983168601) (((1 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (609612441376689291604819811246636334476612077026129900320497617463033360863441742430757778711600983168601 : Int) * ((1 * 2 ^ 400 : Nat) : Int) = (609612441376689291604819811246636334476612077026129900320497617463033360863441742430757778711600983168601 : Int) * ((1 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G036082F02AtanP4 * (q11EdgeS001G036082F02AtanDown ^ 2)) = q11EdgeS001G036082F02AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G036082F02AtanDown ^ 2) 4 q11EdgeS001G036082F02AtanP4 q11EdgeS001G036082F02AtanP5 q11EdgeS001G036082F02AtanP4_exact hBridge19
private theorem root158SharedFracBridge_dc7d5ed96dadefb1 : q11EdgeS001G036082F02AtanP6 = N3.frac (552159547643040588593658002715533492198561996949700188838657839693210639966831916990163784362239695144754174299647468253125521) (((1 * 2 ^ 480 : Nat) : Int)) := by simp only [q11EdgeS001G036082F02AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G036082F02AtanP6_exact : (q11EdgeS001G036082F02AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS001G036082F02AtanP6 := by
  have hBridge1 : q11EdgeS001G036082F02AtanP6 = N3.frac (552159547643040588593658002715533492198561996949700188838657839693210639966831916990163784362239695144754174299647468253125521) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_dc7d5ed96dadefb1
  have hBridge2 : q11EdgeS001G036082F02AtanP5 = N3.frac (609612441376689291604819811246636334476612077026129900320497617463033360863441742430757778711600983168601) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_ceb5589c944fe472
  have hBridge3 : q11EdgeS001G036082F02AtanDown = N3.frac (30095764661) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (30095764661 : Int) * (30095764661 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (905755050530296444921 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS001G036082F02AtanDown * q11EdgeS001G036082F02AtanDown) = N3.frac (905755050530296444921) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G036082F02AtanDown ^ 2) = (q11EdgeS001G036082F02AtanDown * q11EdgeS001G036082F02AtanDown) := pow_two q11EdgeS001G036082F02AtanDown
  have hBridge10 : (q11EdgeS001G036082F02AtanDown ^ 2) = N3.frac (905755050530296444921) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (609612441376689291604819811246636334476612077026129900320497617463033360863441742430757778711600983168601 : Int) * (905755050530296444921 : Int) * (((1 * 2 ^ 480 : Nat) : Int) : Int) = (552159547643040588593658002715533492198561996949700188838657839693210639966831916990163784362239695144754174299647468253125521 : Int) * ((1 * 2 ^ 400 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G036082F02AtanP5 * (q11EdgeS001G036082F02AtanDown ^ 2)) = N3.frac (552159547643040588593658002715533492198561996949700188838657839693210639966831916990163784362239695144754174299647468253125521) (((1 * 2 ^ 480 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (552159547643040588593658002715533492198561996949700188838657839693210639966831916990163784362239695144754174299647468253125521 : Int) * ((1 * 2 ^ 480 : Nat) : Int) = (552159547643040588593658002715533492198561996949700188838657839693210639966831916990163784362239695144754174299647468253125521 : Int) * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G036082F02AtanP5 * (q11EdgeS001G036082F02AtanDown ^ 2)) = q11EdgeS001G036082F02AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G036082F02AtanDown ^ 2) 5 q11EdgeS001G036082F02AtanP5 q11EdgeS001G036082F02AtanP6 q11EdgeS001G036082F02AtanP5_exact hBridge19
def q11EdgeS001G036082F02AtanSeries : QI := ⟨((4230984810613351440124670513549463905365923024881500891900656000313270146843914983405279903914256147110126404160774563612948266957970771319297725817733863474899 : Rat) / (45045 * 2 ^ 520)), ((4230984810753970603688814793754288878428240770917389239965180437109438362883162704711007302061980146863614034974326014356157946578143808753458270421279167183149 : Rat) / (45045 * 2 ^ 520))⟩
def q11EdgeS001G036082F02AtanShifted : QI := ⟨((4230984810613351440124670513549463905365923024881500891900656000313270146843914983405279903914256147110126404160774563612948266957970771319297725817733863474899 : Rat) / (45045 * 2 ^ 520)), ((4230984810753970603688814793754288878428240770917389239965180437109438362883162704711007302061980146863614034974326014356157946578143808753458270421279167183149 : Rat) / (45045 * 2 ^ 520))⟩
def q11EdgeS001G036082F02AtanPositive : QI := ⟨((4551574964749678987212076963912422020822603772203396777795261611416267846828090944216655895234901249844767043304460946061837142023485119018221553376030011549355305327044436807 : Rat) / (859165191650390625 * 2 ^ 520)), ((4551574964752361084920535030980641840074440874135396780498819173663230512318330692934979781722634948535622820631951552404450180286553245230529787485472977901047380918340312249 : Rat) / (859165191650390625 * 2 ^ 520))⟩
def q11EdgeS001G036082F02AtanValue : QI := ⟨((848510287143 : Rat) / 549755813888), ((106063785893 : Rat) / 68719476736)⟩
private theorem root158SharedFracBridge_264f78ee45349780 : q11EdgeS001G036082F02AtanSeries.lo = N3.frac (4230984810613351440124670513549463905365923024881500891900656000313270146843914983405279903914256147110126404160774563612948266957970771319297725817733863474899) (((45045 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS001G036082F02AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_8161a5f840b14d11 : q11EdgeS001G036082F02AtanSeries.hi = N3.frac (4230984810753970603688814793754288878428240770917389239965180437109438362883162704711007302061980146863614034974326014356157946578143808753458270421279167183149) (((45045 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS001G036082F02AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G036082F02AtanSeries_exact : atser q11EdgeS001G036082F02AtanRatio = q11EdgeS001G036082F02AtanSeries := by
  refine q11Atser082_exact q11EdgeS001G036082F02AtanRatio q11EdgeS001G036082F02AtanDown q11EdgeS001G036082F02AtanUp q11EdgeS001G036082F02AtanH0 q11EdgeS001G036082F02AtanP6 q11EdgeS001G036082F02AtanSeries
    q11EdgeS001G036082F02AtanDown_exact q11EdgeS001G036082F02AtanUp_exact q11EdgeS001G036082F02AtanH0_exact q11EdgeS001G036082F02AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G036082F02AtanDown = N3.frac (30095764661) (1099511627776) := rfl
  have hBridge5 : q11EdgeS001G036082F02AtanUp = N3.frac (15047882331) (549755813888) := rfl
  have hBridge6 : q11EdgeS001G036082F02AtanH0 = N3.frac (8945262274934897056699035613435631839136044930873826229390452717174487118564625151243303308294058946310552560912352509902973) (((3465 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_38b3c8a21ea3c33a
  have hBridge7 : q11EdgeS001G036082F02AtanP6 = N3.frac (552159547643040588593658002715533492198561996949700188838657839693210639966831916990163784362239695144754174299647468253125521) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_dc7d5ed96dadefb1
  have hInt8 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt9 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt10 : (0 : Int) * 1099511627776 ≤ (30095764661 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 30095764661 rfl
  have hBridge11 : (0 : Rat) ≤ q11EdgeS001G036082F02AtanDown := by simpa only [hBridge1, hBridge4] using N3.le hInt8 hInt9 hInt10
  have hInt12 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt14 : (((3465 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt15 : (30095764661 : Int) * (8945262274934897056699035613435631839136044930873826229390452717174487118564625151243303308294058946310552560912352509902973 : Int) * (((3465 * 2 ^ 440 : Nat) : Int) : Int) = (269214508257362140914675749327616545502477017801900687284344066456331357193696962671499987918660727432624024094089028585912547352237153 : Int) * 1099511627776 * ((3465 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS001G036082F02AtanDown * q11EdgeS001G036082F02AtanH0) = N3.frac (269214508257362140914675749327616545502477017801900687284344066456331357193696962671499987918660727432624024094089028585912547352237153) (((3465 * 2 ^ 440 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hInt17 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt19 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (30095764661 : Int) * (552159547643040588593658002715533492198561996949700188838657839693210639966831916990163784362239695144754174299647468253125521 : Int) * (((1 * 2 ^ 520 : Nat) : Int) : Int) = (16617663801189166788785652206845994910271401342816376737795505242509531859942974219479456706011117839948905958419564699810534457709013381 : Int) * 1099511627776 * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge21 : (q11EdgeS001G036082F02AtanDown * q11EdgeS001G036082F02AtanP6) = N3.frac (16617663801189166788785652206845994910271401342816376737795505242509531859942974219479456706011117839948905958419564699810534457709013381) (((1 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt23 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt26 : (13 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (16617663801189166788785652206845994910271401342816376737795505242509531859942974219479456706011117839948905958419564699810534457709013381 : Int) * 1 * (((13 * 2 ^ 520 : Nat) : Int) : Int) = (16617663801189166788785652206845994910271401342816376737795505242509531859942974219479456706011117839948905958419564699810534457709013381 : Int) * ((1 * 2 ^ 520 : Nat) : Int) * (13 : Int) := rfl
  have hBridge28 : ((q11EdgeS001G036082F02AtanDown * q11EdgeS001G036082F02AtanP6) / (13 : Rat)) = N3.frac (16617663801189166788785652206845994910271401342816376737795505242509531859942974219479456706011117839948905958419564699810534457709013381) (((13 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge21 hBridge22).trans (N3.div hInt23 hInt26 hInt24 hInt25 hInt27)
  have hInt29 : (((3465 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt30 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt31 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt32 : ((269214508257362140914675749327616545502477017801900687284344066456331357193696962671499987918660727432624024094089028585912547352237153 : Int) * ((13 * 2 ^ 520 : Nat) : Int) - (16617663801189166788785652206845994910271401342816376737795505242509531859942974219479456706011117839948905958419564699810534457709013381 : Int) * ((3465 * 2 ^ 440 : Nat) : Int)) * (((45045 * 2 ^ 520 : Nat) : Int) : Int) = (4230984810613351440124670513549463905365923024881500891900656000313270146843914983405279903914256147110126404160774563612948266957970771319297725817733863474899 : Int) * ((3465 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge33 : ((q11EdgeS001G036082F02AtanDown * q11EdgeS001G036082F02AtanH0) - ((q11EdgeS001G036082F02AtanDown * q11EdgeS001G036082F02AtanP6) / (13 : Rat))) = N3.frac (4230984810613351440124670513549463905365923024881500891900656000313270146843914983405279903914256147110126404160774563612948266957970771319297725817733863474899) (((45045 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge28).trans (N3.sub hInt29 hInt30 hInt31 hInt32)
  have hInt34 : (((3465 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt35 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt36 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt37 : ((269214508257362140914675749327616545502477017801900687284344066456331357193696962671499987918660727432624024094089028585912547352237153 : Int) * ((13 * 2 ^ 520 : Nat) : Int) + (16617663801189166788785652206845994910271401342816376737795505242509531859942974219479456706011117839948905958419564699810534457709013381 : Int) * ((3465 * 2 ^ 440 : Nat) : Int)) * (((45045 * 2 ^ 520 : Nat) : Int) : Int) = (4230984810613351440239830923691704831212207594674943636628836811618987637636837834735870959703660958451119039133431610243794185249818354688984729609657326205229 : Int) * ((3465 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge38 : ((q11EdgeS001G036082F02AtanDown * q11EdgeS001G036082F02AtanH0) + ((q11EdgeS001G036082F02AtanDown * q11EdgeS001G036082F02AtanP6) / (13 : Rat))) = N3.frac (4230984810613351440239830923691704831212207594674943636628836811618987637636837834735870959703660958451119039133431610243794185249818354688984729609657326205229) (((45045 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge28).trans (N3.add hInt34 hInt35 hInt36 hInt37)
  have hInt39 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((15047882331 : Int) * 1099511627776 - (30095764661 : Int) * 549755813888) * (1099511627776 : Int) = (1 : Int) * 549755813888 * 1099511627776 := rfl
  have hBridge43 : (q11EdgeS001G036082F02AtanUp - q11EdgeS001G036082F02AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt45 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt47 : ((4230984810613351440239830923691704831212207594674943636628836811618987637636837834735870959703660958451119039133431610243794185249818354688984729609657326205229 : Int) * 1099511627776 + (1 : Int) * ((45045 * 2 ^ 520 : Nat) : Int)) * (((45045 * 2 ^ 520 : Nat) : Int) : Int) = (4230984810753970603688814793754288878428240770917389239965180437109438362883162704711007302061980146863614034974326014356157946578143808753458270421279167183149 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) * 1099511627776 := rfl
  have hBridge48 : (((q11EdgeS001G036082F02AtanDown * q11EdgeS001G036082F02AtanH0) + ((q11EdgeS001G036082F02AtanDown * q11EdgeS001G036082F02AtanP6) / (13 : Rat))) + (q11EdgeS001G036082F02AtanUp - q11EdgeS001G036082F02AtanDown)) = N3.frac (4230984810753970603688814793754288878428240770917389239965180437109438362883162704711007302061980146863614034974326014356157946578143808753458270421279167183149) (((45045 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge38 hBridge43).trans (N3.add hInt44 hInt45 hInt46 hInt47)
  have hInt49 : (2 : Nat) * 6 + 1 = 13 := rfl
  have hBridge50 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt49
  have hBridge51 : q11EdgeS001G036082F02AtanSeries.lo = N3.frac (4230984810613351440124670513549463905365923024881500891900656000313270146843914983405279903914256147110126404160774563612948266957970771319297725817733863474899) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_264f78ee45349780
  have hBridge52 : q11EdgeS001G036082F02AtanSeries.hi = N3.frac (4230984810753970603688814793754288878428240770917389239965180437109438362883162704711007302061980146863614034974326014356157946578143808753458270421279167183149) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_8161a5f840b14d11
  have hInt53 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt54 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt55 : (4230984810613351440124670513549463905365923024881500891900656000313270146843914983405279903914256147110126404160774563612948266957970771319297725817733863474899 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) = (4230984810613351440124670513549463905365923024881500891900656000313270146843914983405279903914256147110126404160774563612948266957970771319297725817733863474899 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge56 : ((q11EdgeS001G036082F02AtanDown * q11EdgeS001G036082F02AtanH0) - ((q11EdgeS001G036082F02AtanDown * q11EdgeS001G036082F02AtanP6) / (13 : Rat))) = q11EdgeS001G036082F02AtanSeries.lo := by simpa only [hBridge33, hBridge51] using N3.eq hInt53 hInt54 hInt55
  have hInt57 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt58 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt59 : (4230984810753970603688814793754288878428240770917389239965180437109438362883162704711007302061980146863614034974326014356157946578143808753458270421279167183149 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) = (4230984810753970603688814793754288878428240770917389239965180437109438362883162704711007302061980146863614034974326014356157946578143808753458270421279167183149 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge60 : (((q11EdgeS001G036082F02AtanDown * q11EdgeS001G036082F02AtanH0) + ((q11EdgeS001G036082F02AtanDown * q11EdgeS001G036082F02AtanP6) / (13 : Rat))) + (q11EdgeS001G036082F02AtanUp - q11EdgeS001G036082F02AtanDown)) = q11EdgeS001G036082F02AtanSeries.hi := by simpa only [hBridge48, hBridge52] using N3.eq hInt57 hInt58 hInt59
  simp only [q11QIFields082, q11AtserFinish082, abs_of_nonneg hBridge11, nAtan, hBridge50]
  exact ⟨hBridge56, hBridge60⟩
private theorem root158SharedFracBridge_647d4ec2b986fe02 : q11EdgeS001G036082F02AtanShifted.lo = N3.frac (4230984810613351440124670513549463905365923024881500891900656000313270146843914983405279903914256147110126404160774563612948266957970771319297725817733863474899) (((45045 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS001G036082F02AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_ba7c227e286775fd : q11EdgeS001G036082F02AtanShifted.hi = N3.frac (4230984810753970603688814793754288878428240770917389239965180437109438362883162704711007302061980146863614034974326014356157946578143808753458270421279167183149) (((45045 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS001G036082F02AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G036082F02AtanShifted_exact : atanS q11EdgeS001G036082F02AtanReduced = q11EdgeS001G036082F02AtanShifted := by
  refine q11AtanS082_exact q11EdgeS001G036082F02AtanReduced q11EdgeS001G036082F02AtanRatio q11EdgeS001G036082F02AtanIndex q11EdgeS001G036082F02AtanSeries q11EdgeS001G036082F02AtanShifted
    q11EdgeS001G036082F02AtanIndex_exact q11EdgeS001G036082F02AtanRatio_exact q11EdgeS001G036082F02AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G036082F02AtanSeries.lo = N3.frac (4230984810613351440124670513549463905365923024881500891900656000313270146843914983405279903914256147110126404160774563612948266957970771319297725817733863474899) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_264f78ee45349780
  have hBridge5 : q11EdgeS001G036082F02AtanSeries.hi = N3.frac (4230984810753970603688814793754288878428240770917389239965180437109438362883162704711007302061980146863614034974326014356157946578143808753458270421279167183149) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_8161a5f840b14d11
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt8 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt9 : ((0 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) + (4230984810613351440124670513549463905365923024881500891900656000313270146843914983405279903914256147110126404160774563612948266957970771319297725817733863474899 : Int) * 1) * (((45045 * 2 ^ 520 : Nat) : Int) : Int) = (4230984810613351440124670513549463905365923024881500891900656000313270146843914983405279903914256147110126404160774563612948266957970771319297725817733863474899 : Int) * 1 * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge10 : ((0 : Rat) + q11EdgeS001G036082F02AtanSeries.lo) = N3.frac (4230984810613351440124670513549463905365923024881500891900656000313270146843914983405279903914256147110126404160774563612948266957970771319297725817733863474899) (((45045 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge4).trans (N3.add hInt6 hInt7 hInt8 hInt9)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt13 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt14 : ((0 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) + (4230984810753970603688814793754288878428240770917389239965180437109438362883162704711007302061980146863614034974326014356157946578143808753458270421279167183149 : Int) * 1) * (((45045 * 2 ^ 520 : Nat) : Int) : Int) = (4230984810753970603688814793754288878428240770917389239965180437109438362883162704711007302061980146863614034974326014356157946578143808753458270421279167183149 : Int) * 1 * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge15 : ((0 : Rat) + q11EdgeS001G036082F02AtanSeries.hi) = N3.frac (4230984810753970603688814793754288878428240770917389239965180437109438362883162704711007302061980146863614034974326014356157946578143808753458270421279167183149) (((45045 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge5).trans (N3.add hInt11 hInt12 hInt13 hInt14)
  have hBridge16 : q11EdgeS001G036082F02AtanShifted.lo = N3.frac (4230984810613351440124670513549463905365923024881500891900656000313270146843914983405279903914256147110126404160774563612948266957970771319297725817733863474899) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_647d4ec2b986fe02
  have hBridge17 : q11EdgeS001G036082F02AtanShifted.hi = N3.frac (4230984810753970603688814793754288878428240770917389239965180437109438362883162704711007302061980146863614034974326014356157946578143808753458270421279167183149) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_ba7c227e286775fd
  have hInt18 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt19 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt20 : (4230984810613351440124670513549463905365923024881500891900656000313270146843914983405279903914256147110126404160774563612948266957970771319297725817733863474899 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) = (4230984810613351440124670513549463905365923024881500891900656000313270146843914983405279903914256147110126404160774563612948266957970771319297725817733863474899 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge21 : ((0 : Rat) + q11EdgeS001G036082F02AtanSeries.lo) = q11EdgeS001G036082F02AtanShifted.lo := by simpa only [hBridge10, hBridge16] using N3.eq hInt18 hInt19 hInt20
  have hInt22 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt23 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt24 : (4230984810753970603688814793754288878428240770917389239965180437109438362883162704711007302061980146863614034974326014356157946578143808753458270421279167183149 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) = (4230984810753970603688814793754288878428240770917389239965180437109438362883162704711007302061980146863614034974326014356157946578143808753458270421279167183149 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge25 : ((0 : Rat) + q11EdgeS001G036082F02AtanSeries.hi) = q11EdgeS001G036082F02AtanShifted.hi := by simpa only [hBridge15, hBridge17] using N3.eq hInt22 hInt23 hInt24
  simp only [q11QIFields082, q11EdgeS001G036082F02AtanIndex, atTab, add, pt]
  exact ⟨hBridge21, hBridge25⟩
private theorem root158SharedFracBridge_0f878ffc4a03bb78 : q11EdgeS001G036082F02AtanPositive.lo = N3.frac (4551574964749678987212076963912422020822603772203396777795261611416267846828090944216655895234901249844767043304460946061837142023485119018221553376030011549355305327044436807) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS001G036082F02AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_808f054910833c70 : q11EdgeS001G036082F02AtanPositive.hi = N3.frac (4551574964752361084920535030980641840074440874135396780498819173663230512318330692934979781722634948535622820631951552404450180286553245230529787485472977901047380918340312249) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS001G036082F02AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G036082F02AtanPositive_exact : atanP q11EdgeS001G036082F02AtanMagnitude = q11EdgeS001G036082F02AtanPositive := by
  refine q11AtanP082_exact q11EdgeS001G036082F02AtanMagnitude q11EdgeS001G036082F02AtanReduced q11EdgeS001G036082F02AtanShifted q11EdgeS001G036082F02AtanPositive
    q11EdgeS001G036082F02AtanReduced_exact q11EdgeS001G036082F02AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G036082F02AtanMagnitude = N3.frac (95986490740336781981) (2627336321875000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (2627336321875000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2627336321874999999 rfl
  have hInt7 : (1 : Int) * 2627336321875000000 < (95986490740336781981 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 93359154418461781980 rfl
  have hBridge8 : (1 : Rat) < q11EdgeS001G036082F02AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS001G036082F02AtanShifted.lo = N3.frac (4230984810613351440124670513549463905365923024881500891900656000313270146843914983405279903914256147110126404160774563612948266957970771319297725817733863474899) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_647d4ec2b986fe02
  have hBridge24 : q11EdgeS001G036082F02AtanShifted.hi = N3.frac (4230984810753970603688814793754288878428240770917389239965180437109438362883162704711007302061980146863614034974326014356157946578143808753458270421279167183149) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_ba7c227e286775fd
  have hInt25 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt32 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt33 : ((157079632679489661923 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) - (4230984810753970603688814793754288878428240770917389239965180437109438362883162704711007302061980146863614034974326014356157946578143808753458270421279167183149 : Int) * 100000000000000000000) * (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) = (4551574964749678987212076963912422020822603772203396777795261611416267846828090944216655895234901249844767043304460946061837142023485119018221553376030011549355305327044436807 : Int) * 100000000000000000000 * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS001G036082F02AtanShifted.hi) = N3.frac (4551574964749678987212076963912422020822603772203396777795261611416267846828090944216655895234901249844767043304460946061837142023485119018221553376030011549355305327044436807) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt42 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt43 : ((314159265358979323847 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) - (4230984810613351440124670513549463905365923024881500891900656000313270146843914983405279903914256147110126404160774563612948266957970771319297725817733863474899 : Int) * 200000000000000000000) * (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) = (4551574964752361084920535030980641840074440874135396780498819173663230512318330692934979781722634948535622820631951552404450180286553245230529787485472977901047380918340312249 : Int) * 200000000000000000000 * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS001G036082F02AtanShifted.lo) = N3.frac (4551574964752361084920535030980641840074440874135396780498819173663230512318330692934979781722634948535622820631951552404450180286553245230529787485472977901047380918340312249) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS001G036082F02AtanPositive.lo = N3.frac (4551574964749678987212076963912422020822603772203396777795261611416267846828090944216655895234901249844767043304460946061837142023485119018221553376030011549355305327044436807) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_0f878ffc4a03bb78
  have hBridge46 : q11EdgeS001G036082F02AtanPositive.hi = N3.frac (4551574964752361084920535030980641840074440874135396780498819173663230512318330692934979781722634948535622820631951552404450180286553245230529787485472977901047380918340312249) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_808f054910833c70
  have hInt47 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt48 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt49 : (4551574964749678987212076963912422020822603772203396777795261611416267846828090944216655895234901249844767043304460946061837142023485119018221553376030011549355305327044436807 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) = (4551574964749678987212076963912422020822603772203396777795261611416267846828090944216655895234901249844767043304460946061837142023485119018221553376030011549355305327044436807 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS001G036082F02AtanShifted.hi) = q11EdgeS001G036082F02AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt52 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt53 : (4551574964752361084920535030980641840074440874135396780498819173663230512318330692934979781722634948535622820631951552404450180286553245230529787485472977901047380918340312249 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) = (4551574964752361084920535030980641840074440874135396780498819173663230512318330692934979781722634948535622820631951552404450180286553245230529787485472977901047380918340312249 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS001G036082F02AtanShifted.lo) = q11EdgeS001G036082F02AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS001G036082F02AtanValue_exact : atanI q11EdgeS001G036082F02AtanArgument = q11EdgeS001G036082F02AtanValue := by
  refine q11AtanI082_exact q11EdgeS001G036082F02AtanArgument q11EdgeS001G036082F02AtanMagnitude q11EdgeS001G036082F02AtanPositive q11EdgeS001G036082F02AtanValue
    q11EdgeS001G036082F02AtanMagnitude_exact q11EdgeS001G036082F02AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G036082F02AtanArgument = N3.frac (95986490740336781981) (2627336321875000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (2627336321875000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2627336321874999999 rfl
  have hInt7 : (0 : Int) * 2627336321875000000 ≤ (95986490740336781981 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 95986490740336781981 rfl
  have hBridge8 : (0 : Rat) ≤ q11EdgeS001G036082F02AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS001G036082F02AtanPositive.lo = N3.frac (4551574964749678987212076963912422020822603772203396777795261611416267846828090944216655895234901249844767043304460946061837142023485119018221553376030011549355305327044436807) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_0f878ffc4a03bb78
  have hBridge10 : q11EdgeS001G036082F02AtanPositive.hi = N3.frac (4551574964752361084920535030980641840074440874135396780498819173663230512318330692934979781722634948535622820631951552404450180286553245230529787485472977901047380918340312249) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_808f054910833c70
  have hInt11 : 0 < ((859165191650390625 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt12 : (1697020574286 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) ≤ (4551574964749678987212076963912422020822603772203396777795261611416267846828090944216655895234901249844767043304460946061837142023485119018221553376030011549355305327044436807 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 1184094968607841355077127063898723380412170390621940479275439890638260059910897991698793582465263009343455395723542979229421605322574963269142288871602141120112748749737951232 rfl
  have hInt13 : (4551574964749678987212076963912422020822603772203396777795261611416267846828090944216655895234901249844767043304460946061837142023485119018221553376030011549355305327044436807 : Int) * 1099511627776 < ((1697020574286 : Int)+1) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 1764902630045792855617755533973260695819802428658256589570057302879546877270073314795544443711144045833778418006975888742782221099613187332601381633666697279887251250262048767 rfl
  have hBridge14 : (rdn q11EdgeS001G036082F02AtanPositive.lo) = N3.frac (1697020574286) 1099511627776 := root129_rdn_cert (1697020574286 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((859165191650390625 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt16 : ((1697020574288 : Int)-1) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) < (4551574964752361084920535030980641840074440874135396780498819173663230512318330692934979781722634948535622820631951552404450180286553245230529787485472977901047380918340312249 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 1184094987235215949599197970198653727823955007166719462702307142193740276511432835715186061080811889969213195108715765164224934577626664589120284349283428025878453218101428223 rfl
  have hInt17 : (4551574964752361084920535030980641840074440874135396780498819173663230512318330692934979781722634948535622820631951552404450180286553245230529787485472977901047380918340312249 : Int) * 1099511627776 ≤ (1697020574288 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 1764902611418418261095684627673330348408017812113477606143190051324066660669538470779151965095595165208020618621803102807978891844561486012623386155985410374121546781898571776 rfl
  have hBridge18 : (rup q11EdgeS001G036082F02AtanPositive.hi) = N3.frac (1697020574288) 1099511627776 := root129_rup_cert (1697020574288 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS001G036082F02AtanValue.lo = N3.frac (848510287143) (549755813888) := rfl
  have hBridge20 : q11EdgeS001G036082F02AtanValue.hi = N3.frac (106063785893) (68719476736) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1697020574286 : Int) * 549755813888 = (848510287143 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn q11EdgeS001G036082F02AtanPositive.lo) = q11EdgeS001G036082F02AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1697020574288 : Int) * 68719476736 = (106063785893 : Int) * 1099511627776 := rfl
  have hBridge28 : (rup q11EdgeS001G036082F02AtanPositive.hi) = q11EdgeS001G036082F02AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS001G036082F02 : EV := ⟨⟨((3399903401607 : Rat) / 1099511627776), ((13280872663 : Rat) / 4294967296)⟩, ⟨((1747257544223 : Rat) / 1099511627776), ((3494515088495 : Rat) / 2199023255552)⟩, ⟨((848510287143 : Rat) / 549755813888), ((106063785893 : Rat) / 68719476736)⟩⟩
theorem q11EdgeS001G036082F02AtU_exact : edge q11EdgeS001G036082F02U q11EdgeS001G036082Y = q11EdgeS001G036082F02 := by
  refine q11Edge082_exact q11EdgeS001G036082F02U q11EdgeS001G036082Y q11EdgeS001G036082F02LogArgument q11EdgeS001G036082F02AtanArgument q11EdgeS001G036082F02LogValue q11EdgeS001G036082F02AtanValue q11EdgeS001G036082F02
    q11EdgeS001G036082F02LogArgument_exact q11EdgeS001G036082F02AtanArgument_exact q11EdgeS001G036082F02LogValue_exact q11EdgeS001G036082F02AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G036082F02U = N3.frac (95986490740336781981) (19598645412518845000) := rfl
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
  have hInt18 : (0 : Int) * 19598645412518845000 ≤ (95986490740336781981 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 95986490740336781981 rfl
  have hBridge19 : (0 : Rat) ≤ q11EdgeS001G036082F02U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt21 : 0 < (3919729082503769 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 3919729082503768 rfl
  have hInt22 : (0 : Int) * 3919729082503769 ≤ (525467264375000 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 525467264375000 rfl
  have hBridge23 : (0 : Rat) ≤ q11EdgeS001G036082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS001G036082F02LogValue.lo = N3.frac (1747257544223) (549755813888) := rfl
  have hBridge25 : q11EdgeS001G036082F02LogValue.hi = N3.frac (3494515088495) (1099511627776) := rfl
  have hInt26 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) * (1747257544223 : Int) * (1099511627776 : Int) = (1747257544223 : Int) * 2 * 549755813888 := rfl
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS001G036082F02LogValue.lo) = N3.frac (1747257544223) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1 : Int) * (3494515088495 : Int) * (2199023255552 : Int) = (3494515088495 : Int) * 2 * 1099511627776 := rfl
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS001G036082F02LogValue.hi) = N3.frac (3494515088495) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS001G036082F02AtanValue.lo = N3.frac (848510287143) (549755813888) := rfl
  have hBridge37 : q11EdgeS001G036082F02AtanValue.hi = N3.frac (106063785893) (68719476736) := rfl
  have hInt38 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : ((1747257544223 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (647745916447 : Int) * 1099511627776 * 1 := rfl
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G036082F02LogValue.lo) - (1 : Rat)) = N3.frac (647745916447) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (19598645412518845000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt44 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (21548938519723230274225438720000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (95986490740336781981 : Int) * (647745916447 : Int) * (21548938519723230274225438720000 : Int) = (62174857411130928353705681141507 : Int) * 19598645412518845000 * 1099511627776 := rfl
  have hBridge47 : (q11EdgeS001G036082F02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G036082F02LogValue.lo) - (1 : Rat))) = N3.frac (62174857411130928353705681141507) (21548938519723230274225438720000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (3919729082503769 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt50 : (269361731496540378427817984 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (525467264375000 : Int) * (848510287143 : Int) * (269361731496540378427817984 : Int) = (55733047422384743053828125 : Int) * 3919729082503769 * 549755813888 := rfl
  have hBridge52 : (q11EdgeS001G036082Y * q11EdgeS001G036082F02AtanValue.lo) = N3.frac (55733047422384743053828125) (269361731496540378427817984) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (21548938519723230274225438720000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (269361731496540378427817984 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt55 : (21548938519723230274225438720000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt56 : ((62174857411130928353705681141507 : Int) * 269361731496540378427817984 + (55733047422384743053828125 : Int) * 21548938519723230274225438720000) * (21548938519723230274225438720000 : Int) = (66633501204921707798011931141507 : Int) * 21548938519723230274225438720000 * 269361731496540378427817984 := rfl
  have hBridge57 : ((q11EdgeS001G036082F02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G036082F02LogValue.lo) - (1 : Rat))) + (q11EdgeS001G036082Y * q11EdgeS001G036082F02AtanValue.lo)) = N3.frac (66633501204921707798011931141507) (21548938519723230274225438720000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt59 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt60 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt61 : ((3494515088495 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (1295491832943 : Int) * 2199023255552 * 1 := rfl
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G036082F02LogValue.hi) - (1 : Rat)) = N3.frac (1295491832943) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (19598645412518845000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt64 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt65 : (43097877039446460548450877440000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt66 : (95986490740336781981 : Int) * (1295491832943 : Int) * (43097877039446460548450877440000 : Int) = (124349714826965194753687864600083 : Int) * 19598645412518845000 * 2199023255552 := rfl
  have hBridge67 : (q11EdgeS001G036082F02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G036082F02LogValue.hi) - (1 : Rat))) = N3.frac (124349714826965194753687864600083) (43097877039446460548450877440000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (3919729082503769 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : (33670216437067547303477248 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt71 : (525467264375000 : Int) * (106063785893 : Int) * (33670216437067547303477248 : Int) = (6966630927806303307734375 : Int) * 3919729082503769 * 68719476736 := rfl
  have hBridge72 : (q11EdgeS001G036082Y * q11EdgeS001G036082F02AtanValue.hi) = N3.frac (6966630927806303307734375) (33670216437067547303477248) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (43097877039446460548450877440000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (33670216437067547303477248 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (43097877039446460548450877440000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : ((124349714826965194753687864600083 : Int) * 33670216437067547303477248 + (6966630927806303307734375 : Int) * 43097877039446460548450877440000) * (43097877039446460548450877440000 : Int) = (133267002414557262987587864600083 : Int) * 43097877039446460548450877440000 * 33670216437067547303477248 := rfl
  have hBridge77 : ((q11EdgeS001G036082F02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G036082F02LogValue.hi) - (1 : Rat))) + (q11EdgeS001G036082Y * q11EdgeS001G036082F02AtanValue.hi)) = N3.frac (133267002414557262987587864600083) (43097877039446460548450877440000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (21548938519723230274225438720000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt79 : (3399903401607 : Int) * 21548938519723230274225438720000 ≤ (66633501204921707798011931141507 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 10402414112698504767659344658432 rfl
  have hInt80 : (66633501204921707798011931141507 : Int) * 1099511627776 < ((3399903401607 : Int)+1) * 21548938519723230274225438720000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 11146524407024725506566094061567 rfl
  have hBridge81 : (rdn ((q11EdgeS001G036082F02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G036082F02LogValue.lo) - (1 : Rat))) + (q11EdgeS001G036082Y * q11EdgeS001G036082F02AtanValue.lo))) = N3.frac (3399903401607) 1099511627776 := root129_rdn_cert (3399903401607 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (43097877039446460548450877440000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt83 : ((3399903401728 : Int)-1) * 43097877039446460548450877440000 < (133267002414557262987587864600083 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 31989602078009581847185255825407 rfl
  have hInt84 : (133267002414557262987587864600083 : Int) * 1099511627776 ≤ (3399903401728 : Int) * 43097877039446460548450877440000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 11108274961436878701265621614592 rfl
  have hBridge85 : (rup ((q11EdgeS001G036082F02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G036082F02LogValue.hi) - (1 : Rat))) + (q11EdgeS001G036082Y * q11EdgeS001G036082F02AtanValue.hi))) = N3.frac (3399903401728) 1099511627776 := root129_rup_cert (3399903401728 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS001G036082F02.g.lo = N3.frac (3399903401607) (1099511627776) := rfl
  have hInt87 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (3399903401607 : Int) * 1099511627776 = (3399903401607 : Int) * 1099511627776 := rfl
  have hBridge90 : (rdn ((q11EdgeS001G036082F02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G036082F02LogValue.lo) - (1 : Rat))) + (q11EdgeS001G036082Y * q11EdgeS001G036082F02AtanValue.lo))) = q11EdgeS001G036082F02.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS001G036082F02.g.hi = N3.frac (13280872663) (4294967296) := rfl
  have hInt92 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (4294967296 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (3399903401728 : Int) * 4294967296 = (13280872663 : Int) * 1099511627776 := rfl
  have hBridge95 : (rup ((q11EdgeS001G036082F02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G036082F02LogValue.hi) - (1 : Rat))) + (q11EdgeS001G036082Y * q11EdgeS001G036082F02AtanValue.hi))) = q11EdgeS001G036082F02.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS001G036082F02.l.lo = N3.frac (1747257544223) (1099511627776) := rfl
  have hInt97 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (1747257544223 : Int) * 1099511627776 = (1747257544223 : Int) * 1099511627776 := rfl
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS001G036082F02LogValue.lo) = q11EdgeS001G036082F02.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS001G036082F02.l.hi = N3.frac (3494515088495) (2199023255552) := rfl
  have hInt102 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (3494515088495 : Int) * 2199023255552 = (3494515088495 : Int) * 2199023255552 := rfl
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS001G036082F02LogValue.hi) = q11EdgeS001G036082F02.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS001G036082F02.a.lo = N3.frac (848510287143) (549755813888) := rfl
  have hInt107 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (848510287143 : Int) * 549755813888 = (848510287143 : Int) * 549755813888 := rfl
  have hBridge110 : q11EdgeS001G036082F02AtanValue.lo = q11EdgeS001G036082F02.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS001G036082F02.a.hi = N3.frac (106063785893) (68719476736) := rfl
  have hInt112 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt113 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt114 : (106063785893 : Int) * 68719476736 = (106063785893 : Int) * 68719476736 := rfl
  have hBridge115 : q11EdgeS001G036082F02AtanValue.hi = q11EdgeS001G036082F02.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS001G036082F02_exact : edge (q11EdgeS001G036082X + frequencyEdge 2) q11EdgeS001G036082Y = q11EdgeS001G036082F02 := by
  rw [q11EdgeS001G036082F02U_exact]
  exact q11EdgeS001G036082F02AtU_exact

end Li2Lean.P0.Q11Data
end
