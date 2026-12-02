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
def q11EdgeS001G036082F00U : Rat := ((56789199915299091981 : Rat) / 19598645412518845000)
def q11EdgeS001G036082F00LogArgument : Rat := ((3231916123168050049432569844243098504361 : Rat) / 384106902005645968101847480134025000000)
def q11EdgeS001G036082F00AtanArgument : Rat := ((56789199915299091981 : Rat) / 2627336321875000000)
theorem q11EdgeS001G036082F00U_exact : q11EdgeS001G036082X + frequencyEdge 0 = q11EdgeS001G036082F00U := by
  have hBridge1 : q11EdgeS001G036082X = N3.frac (46989877209039669481) (19598645412518845000) := rfl
  have hBridge2 : frequencyEdge 0 = N3.frac (1) (2) := by simp only [frequencyEdge, frequencyEdge2Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, Nat.cast_one, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (19598645412518845000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (19598645412518845000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((46989877209039669481 : Int) * 2 + (1 : Int) * 19598645412518845000) * (19598645412518845000 : Int) = (56789199915299091981 : Int) * 19598645412518845000 * 2 := rfl
  have hBridge7 : (q11EdgeS001G036082X + frequencyEdge 0) = N3.frac (56789199915299091981) (19598645412518845000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge2).trans (N3.add hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS001G036082F00U = N3.frac (56789199915299091981) (19598645412518845000) := rfl
  have hInt9 : (19598645412518845000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (19598645412518845000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (56789199915299091981 : Int) * 19598645412518845000 = (56789199915299091981 : Int) * 19598645412518845000 := rfl
  have hBridge12 : (q11EdgeS001G036082X + frequencyEdge 0) = q11EdgeS001G036082F00U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS001G036082F00LogArgument_exact : q11EdgeS001G036082F00U ^ 2 + q11EdgeS001G036082Y ^ 2 = q11EdgeS001G036082F00LogArgument := by
  have hBridge1 : q11EdgeS001G036082F00U = N3.frac (56789199915299091981) (19598645412518845000) := rfl
  have hInt2 : (19598645412518845000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (19598645412518845000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (384106902005645968101847480134025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (56789199915299091981 : Int) * (56789199915299091981 : Int) * (384106902005645968101847480134025000000 : Int) = (3225013227019806395829054219243098504361 : Int) * 19598645412518845000 * 19598645412518845000 := rfl
  have hBridge6 : (q11EdgeS001G036082F00U * q11EdgeS001G036082F00U) = N3.frac (3225013227019806395829054219243098504361) (384106902005645968101847480134025000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G036082F00U ^ 2) = (q11EdgeS001G036082F00U * q11EdgeS001G036082F00U) := pow_two q11EdgeS001G036082F00U
  have hBridge8 : (q11EdgeS001G036082F00U ^ 2) = N3.frac (3225013227019806395829054219243098504361) (384106902005645968101847480134025000000) := hBridge7.trans hBridge6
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
  have hInt20 : ((3225013227019806395829054219243098504361 : Int) * 15364276080225838724073899205361 + (276115845929746144140625000000 : Int) * 384106902005645968101847480134025000000) * (384106902005645968101847480134025000000 : Int) = (3231916123168050049432569844243098504361 : Int) * 384106902005645968101847480134025000000 * 15364276080225838724073899205361 := rfl
  have hBridge21 : ((q11EdgeS001G036082F00U ^ 2) + (q11EdgeS001G036082Y ^ 2)) = N3.frac (3231916123168050049432569844243098504361) (384106902005645968101847480134025000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS001G036082F00LogArgument = N3.frac (3231916123168050049432569844243098504361) (384106902005645968101847480134025000000) := rfl
  have hInt23 : (384106902005645968101847480134025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (384106902005645968101847480134025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (3231916123168050049432569844243098504361 : Int) * 384106902005645968101847480134025000000 = (3231916123168050049432569844243098504361 : Int) * 384106902005645968101847480134025000000 := rfl
  have hBridge26 : ((q11EdgeS001G036082F00U ^ 2) + (q11EdgeS001G036082Y ^ 2)) = q11EdgeS001G036082F00LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS001G036082F00AtanArgument_exact : q11EdgeS001G036082F00U / q11EdgeS001G036082Y = q11EdgeS001G036082F00AtanArgument := by
  have hBridge1 : q11EdgeS001G036082F00U = N3.frac (56789199915299091981) (19598645412518845000) := rfl
  have hBridge2 : q11EdgeS001G036082Y = N3.frac (525467264375000) (3919729082503769) := rfl
  have hInt3 : (19598645412518845000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3919729082503769 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2627336321875000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (525467264375000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (56789199915299091981 : Int) * 3919729082503769 * (2627336321875000000 : Int) = (56789199915299091981 : Int) * 19598645412518845000 * (525467264375000 : Int) := rfl
  have hBridge8 : (q11EdgeS001G036082F00U / q11EdgeS001G036082Y) = N3.frac (56789199915299091981) (2627336321875000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS001G036082F00AtanArgument = N3.frac (56789199915299091981) (2627336321875000000) := rfl
  have hInt10 : (2627336321875000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (2627336321875000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (56789199915299091981 : Int) * 2627336321875000000 = (56789199915299091981 : Int) * 2627336321875000000 := rfl
  have hBridge13 : (q11EdgeS001G036082F00U / q11EdgeS001G036082Y) = q11EdgeS001G036082F00AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS001G036082F00LogK : Int := 3
def q11EdgeS001G036082F00LogDown : Rat := ((1156425899555 : Rat) / 1099511627776)
def q11EdgeS001G036082F00LogUp : Rat := ((289106474889 : Rat) / 274877906944)
def q11EdgeS001G036082F00LogY : Rat := ((56914271779 : Rat) / 2255937527331)
theorem q11EdgeS001G036082F00LogK_exact : logRed q11EdgeS001G036082F00LogArgument = q11EdgeS001G036082F00LogK := by
  have hBridge1 : q11EdgeS001G036082F00LogArgument = N3.frac (3231916123168050049432569844243098504361) (384106902005645968101847480134025000000) := rfl
  have hInt2 : (384106902005645968101847480134025000000 : Nat) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.natNe0 _ rfl
  have hInt3 : (183567523838099057503002334510784209241 : Int) * 3231916123168050049432569844243098504361 + (-1544556572361897313501568384252027934607 : Int) * 384106902005645968101847480134025000000 = 1 := rfl
  have hBridge4 : q11EdgeS001G036082F00LogArgument.num = (3231916123168050049432569844243098504361 : Int) ∧ q11EdgeS001G036082F00LogArgument.den = (384106902005645968101847480134025000000 : Nat) := N3.canonical hInt2 (183567523838099057503002334510784209241) (-1544556572361897313501568384252027934607) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 131 ≤ 3231916123168050049432569844243098504361 := Nat.le_of_ble_eq_true rfl
  have hInt6 : (3231916123168050049432569844243098504361 : Nat) < 2 ^ (131 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge7 : Nat.log2 3231916123168050049432569844243098504361 = 131 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 128 ≤ 384106902005645968101847480134025000000 := Nat.le_of_ble_eq_true rfl
  have hInt9 : (384106902005645968101847480134025000000 : Nat) < 2 ^ (128 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge10 : Nat.log2 384106902005645968101847480134025000000 = 128 := N3.log2 hInt8 hInt9
  have hBridge11 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt12 : 0 ≤ (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3 rfl
  have hInt13 : ((2 : Int) ^ 3) = 8 := rfl
  have hBridge14 : pow2z (3 : Int) = (8 : Rat) := by rw [root129_pow2z_nonneg _ hInt12]; exact_mod_cast hInt13
  have hBridge15 : pow2z (3 : Int) = (8 : Rat) := hBridge14
  have hBridge16 : pow2z (3 : Int) = N3.frac (8) (1) := hBridge15.trans hBridge11
  have hInt17 : (384106902005645968101847480134025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (3072855216045167744814779841072200000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (3231916123168050049432569844243098504361 : Int) * 1 * (3072855216045167744814779841072200000000 : Int) = (3231916123168050049432569844243098504361 : Int) * 384106902005645968101847480134025000000 * (8 : Int) := rfl
  have hBridge22 : (q11EdgeS001G036082F00LogArgument / pow2z (3 : Int)) = N3.frac (3231916123168050049432569844243098504361) (3072855216045167744814779841072200000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt39 : 0 < (3072855216045167744814779841072200000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 3072855216045167744814779841072199999999 rfl
  have hInt40 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt41 : (3231916123168050049432569844243098504361 : Int) * 3 ≤ (4 : Int) * 3072855216045167744814779841072200000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2595672494676520830961409831559504486917 rfl
  have hBridge42 : (q11EdgeS001G036082F00LogArgument / pow2z (3 : Int)) ≤ ((4 : Rat) / (3 : Rat)) := by simpa only [hBridge22, hBridge30] using N3.le hInt39 hInt40 hInt41
  have hInt43 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt44 : 0 < (3072855216045167744814779841072200000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 3072855216045167744814779841072199999999 rfl
  have hInt45 : (2 : Int) * 3072855216045167744814779841072200000000 ≤ (3231916123168050049432569844243098504361 : Int) * 3 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3550037937413814658668149850584895513083 rfl
  have hBridge46 : ((2 : Rat) / (3 : Rat)) ≤ (q11EdgeS001G036082F00LogArgument / pow2z (3 : Int)) := by simpa only [hBridge38, hBridge22] using N3.le hInt43 hInt44 hInt45
  have hInt47 : (131 : Int) - 128 = 3 := rfl
  have he : (Nat.log2 q11EdgeS001G036082F00LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS001G036082F00LogArgument.den : Int) = 3 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 3231916123168050049432569844243098504361 : Int) - (Nat.log2 384106902005645968101847480134025000000 : Int)) = 3
    rw [hBridge7, hBridge10]
    exact hInt47
  exact root129_logRed_middle q11EdgeS001G036082F00LogArgument (3) he hBridge42 hBridge46
theorem q11EdgeS001G036082F00LogDown_exact : rdn (q11EdgeS001G036082F00LogArgument / pow2z q11EdgeS001G036082F00LogK) = q11EdgeS001G036082F00LogDown := by
  have hBridge1 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt2 : 0 ≤ (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3 rfl
  have hInt3 : ((2 : Int) ^ 3) = 8 := rfl
  have hBridge4 : pow2z (3 : Int) = (8 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (3 : Int) = (8 : Rat) := hBridge4
  have hBridge6 : pow2z (3 : Int) = N3.frac (8) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS001G036082F00LogK = pow2z (3 : Int) := by simp only [q11EdgeS001G036082F00LogK]
  have hBridge8 : pow2z q11EdgeS001G036082F00LogK = N3.frac (8) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G036082F00LogArgument = N3.frac (3231916123168050049432569844243098504361) (384106902005645968101847480134025000000) := rfl
  have hInt10 : (384106902005645968101847480134025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3072855216045167744814779841072200000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3231916123168050049432569844243098504361 : Int) * 1 * (3072855216045167744814779841072200000000 : Int) = (3231916123168050049432569844243098504361 : Int) * 384106902005645968101847480134025000000 * (8 : Int) := rfl
  have hBridge15 : (q11EdgeS001G036082F00LogArgument / pow2z q11EdgeS001G036082F00LogK) = N3.frac (3231916123168050049432569844243098504361) (3072855216045167744814779841072200000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (3072855216045167744814779841072200000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : (1156425899555 : Int) * 3072855216045167744814779841072200000000 ≤ (3231916123168050049432569844243098504361 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2695037039139670023341198481003144731136 rfl
  have hInt18 : (3231916123168050049432569844243098504361 : Int) * 1099511627776 < ((1156425899555 : Int)+1) * 3072855216045167744814779841072200000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 377818176905497721473581360069055268863 rfl
  have hBridge19 : (rdn (q11EdgeS001G036082F00LogArgument / pow2z q11EdgeS001G036082F00LogK)) = N3.frac (1156425899555) 1099511627776 := root129_rdn_cert (1156425899555 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS001G036082F00LogDown = N3.frac (1156425899555) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1156425899555 : Int) * 1099511627776 = (1156425899555 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn (q11EdgeS001G036082F00LogArgument / pow2z q11EdgeS001G036082F00LogK)) = q11EdgeS001G036082F00LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS001G036082F00LogUp_exact : rup (q11EdgeS001G036082F00LogArgument / pow2z q11EdgeS001G036082F00LogK) = q11EdgeS001G036082F00LogUp := by
  have hBridge1 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt2 : 0 ≤ (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3 rfl
  have hInt3 : ((2 : Int) ^ 3) = 8 := rfl
  have hBridge4 : pow2z (3 : Int) = (8 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (3 : Int) = (8 : Rat) := hBridge4
  have hBridge6 : pow2z (3 : Int) = N3.frac (8) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS001G036082F00LogK = pow2z (3 : Int) := by simp only [q11EdgeS001G036082F00LogK]
  have hBridge8 : pow2z q11EdgeS001G036082F00LogK = N3.frac (8) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G036082F00LogArgument = N3.frac (3231916123168050049432569844243098504361) (384106902005645968101847480134025000000) := rfl
  have hInt10 : (384106902005645968101847480134025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3072855216045167744814779841072200000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3231916123168050049432569844243098504361 : Int) * 1 * (3072855216045167744814779841072200000000 : Int) = (3231916123168050049432569844243098504361 : Int) * 384106902005645968101847480134025000000 * (8 : Int) := rfl
  have hBridge15 : (q11EdgeS001G036082F00LogArgument / pow2z q11EdgeS001G036082F00LogK) = N3.frac (3231916123168050049432569844243098504361) (3072855216045167744814779841072200000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (3072855216045167744814779841072200000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : ((1156425899556 : Int)-1) * 3072855216045167744814779841072200000000 < (3231916123168050049432569844243098504361 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2695037039139670023341198481003144731135 rfl
  have hInt18 : (3231916123168050049432569844243098504361 : Int) * 1099511627776 ≤ (1156425899556 : Int) * 3072855216045167744814779841072200000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 377818176905497721473581360069055268864 rfl
  have hBridge19 : (rup (q11EdgeS001G036082F00LogArgument / pow2z q11EdgeS001G036082F00LogK)) = N3.frac (1156425899556) 1099511627776 := root129_rup_cert (1156425899556 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS001G036082F00LogUp = N3.frac (289106474889) (274877906944) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1156425899556 : Int) * 274877906944 = (289106474889 : Int) * 1099511627776 := rfl
  have hBridge24 : (rup (q11EdgeS001G036082F00LogArgument / pow2z q11EdgeS001G036082F00LogK)) = q11EdgeS001G036082F00LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS001G036082F00LogY_exact : logCoordinate q11EdgeS001G036082F00LogDown = q11EdgeS001G036082F00LogY := by
  have hBridge1 : q11EdgeS001G036082F00LogDown = N3.frac (1156425899555) (1099511627776) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((1156425899555 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (56914271779 : Int) * 1099511627776 * 1 := rfl
  have hBridge7 : (q11EdgeS001G036082F00LogDown - (1 : Rat)) = N3.frac (56914271779) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : ((1156425899555 : Int) * 1 + (1 : Int) * 1099511627776) * (1099511627776 : Int) = (2255937527331 : Int) * 1099511627776 * 1 := rfl
  have hBridge13 : (q11EdgeS001G036082F00LogDown + (1 : Rat)) = N3.frac (2255937527331) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (2255937527331 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (2255937527331 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (56914271779 : Int) * 1099511627776 * (2255937527331 : Int) = (56914271779 : Int) * 1099511627776 * (2255937527331 : Int) := rfl
  have hBridge19 : ((q11EdgeS001G036082F00LogDown - (1 : Rat)) / (q11EdgeS001G036082F00LogDown + (1 : Rat))) = N3.frac (56914271779) (2255937527331) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS001G036082F00LogDown = ((q11EdgeS001G036082F00LogDown - (1 : Rat)) / (q11EdgeS001G036082F00LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS001G036082F00LogDown = N3.frac (56914271779) (2255937527331) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS001G036082F00LogY = N3.frac (56914271779) (2255937527331) := rfl
  have hInt23 : (2255937527331 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (2255937527331 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (56914271779 : Int) * 2255937527331 = (56914271779 : Int) * 2255937527331 := rfl
  have hBridge26 : logCoordinate q11EdgeS001G036082F00LogDown = q11EdgeS001G036082F00LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS001G036082F00LogH0 : Rat := ((1314690676839627339636820296055997290735767537833334825232894267503725500600398910971540075863665522626927377944309517642839532 : Rat) / 1314411702480510533307300793972857170793301528163717570719112918535706995113576421700474865483195794478547382054659590407313385)
def q11EdgeS001G036082F00LogH1 : Rat := ((86123549738073246705784371062694754664049108260810075769474312971693770441440845306063267118975029867 : Rat) / 258271972596194069371060823526313814448133954236535429720536854267841310488897795152733446760620938785)
def q11EdgeS001G036082F00LogH2 : Rat := ((10154315074478995156708515883072781468037839536867903052415049482090651888992 : Rat) / 50748492046173243336003644265302909788939102943712813489868263760857283180185)
def q11EdgeS001G036082F00LogH3 : Rat := ((285046697520350015791529995025004444914121306795751 : Rat) / 1994339083000027021311284376402877092634827376535517)
def q11EdgeS001G036082F00LogH4 : Rat := ((6223438723156952774915860 : Rat) / 55981795399423370091819171)
def q11EdgeS001G036082F00LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS001G036082F00LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS001G036082F00LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS001G036082F00LogP1 : Rat := ((3239234332133875824841 : Rat) / 5089254127220306371983561)
def q11EdgeS001G036082F00LogP2 : Rat := ((10492639058474796560117494018900858112675281 : Rat) / 25900507571428922354692004888349053151101654240721)
def q11EdgeS001G036082F00LogP3 : Rat := ((33988116672900427282960295600723715458492731006984401761066455321 : Rat) / 131814265054995437236373101987799765685556111542111203869787698080148787481)
def q11EdgeS001G036082F00LogP4 : Rat := ((110095474411430865226811157397100473237548846253820702835090496327110985277914948428961 : Rat) / 670836292457646933431326814354061855709438842172819297975420400695691715555578688708398563014599841)
def q11EdgeS001G036082F00LogP5 : Rat := ((356625040526073474335243184002629258409194118748793904321053009469467893281240726431733005630623130967620201 : Rat) / 3414056370079248138460521542786642002060523449775889794075617970222615571723575121299934715540768297346876317025089845213801)
def q11EdgeS001G036082F00LogP6 : Rat := ((1155192074970692010680623738133911197521436421785829096614658945480315311412717490632682070339194043189531504443044856871689213041 : Rat) / 17375000471988591278356801525403583295629076826447125197365696453644570043481608574414855400355910783621942501870831714196562013604245610674502325361)
theorem q11EdgeS001G036082F00LogH6_exact : hsum (q11EdgeS001G036082F00LogY ^ 2) 6 0 = q11EdgeS001G036082F00LogH6 := by
  have hBridge1 : q11EdgeS001G036082F00LogY = N3.frac (56914271779) (2255937527331) := rfl
  have hInt2 : (2255937527331 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2255937527331 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (5089254127220306371983561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (56914271779 : Int) * (56914271779 : Int) * (5089254127220306371983561 : Int) = (3239234332133875824841 : Int) * 2255937527331 * 2255937527331 := rfl
  have hBridge6 : (q11EdgeS001G036082F00LogY * q11EdgeS001G036082F00LogY) = N3.frac (3239234332133875824841) (5089254127220306371983561) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G036082F00LogY ^ 2) = (q11EdgeS001G036082F00LogY * q11EdgeS001G036082F00LogY) := pow_two q11EdgeS001G036082F00LogY
  have hBridge8 : (q11EdgeS001G036082F00LogY ^ 2) = N3.frac (3239234332133875824841) (5089254127220306371983561) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G036082F00LogH6 = N3.frac (0) (1) := rfl
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge14 : (0 : Rat) = q11EdgeS001G036082F00LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS001G036082F00LogH5_exact : hsum (q11EdgeS001G036082F00LogY ^ 2) 5 1 = q11EdgeS001G036082F00LogH5 := by
  have hBridge1 : q11EdgeS001G036082F00LogY = N3.frac (56914271779) (2255937527331) := rfl
  have hInt2 : (2255937527331 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2255937527331 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (5089254127220306371983561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (56914271779 : Int) * (56914271779 : Int) * (5089254127220306371983561 : Int) = (3239234332133875824841 : Int) * 2255937527331 * 2255937527331 := rfl
  have hBridge6 : (q11EdgeS001G036082F00LogY * q11EdgeS001G036082F00LogY) = N3.frac (3239234332133875824841) (5089254127220306371983561) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G036082F00LogY ^ 2) = (q11EdgeS001G036082F00LogY * q11EdgeS001G036082F00LogY) := pow_two q11EdgeS001G036082F00LogY
  have hBridge8 : (q11EdgeS001G036082F00LogY ^ 2) = N3.frac (3239234332133875824841) (5089254127220306371983561) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G036082F00LogH5 = N3.frac (1) (11) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G036082F00LogH6 = N3.frac (0) (1) := rfl
  have hInt19 : (5089254127220306371983561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (3239234332133875824841 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 5089254127220306371983561 * 1 := rfl
  have hBridge23 : ((q11EdgeS001G036082F00LogY ^ 2) * q11EdgeS001G036082F00LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS001G036082F00LogY ^ 2) * q11EdgeS001G036082F00LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS001G036082F00LogY ^ 2) * q11EdgeS001G036082F00LogH6)) = q11EdgeS001G036082F00LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G036082F00LogY ^ 2) 5 0 q11EdgeS001G036082F00LogH6 q11EdgeS001G036082F00LogH5 q11EdgeS001G036082F00LogH6_exact hBridge32
theorem q11EdgeS001G036082F00LogH4_exact : hsum (q11EdgeS001G036082F00LogY ^ 2) 4 2 = q11EdgeS001G036082F00LogH4 := by
  have hBridge1 : q11EdgeS001G036082F00LogY = N3.frac (56914271779) (2255937527331) := rfl
  have hInt2 : (2255937527331 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2255937527331 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (5089254127220306371983561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (56914271779 : Int) * (56914271779 : Int) * (5089254127220306371983561 : Int) = (3239234332133875824841 : Int) * 2255937527331 * 2255937527331 := rfl
  have hBridge6 : (q11EdgeS001G036082F00LogY * q11EdgeS001G036082F00LogY) = N3.frac (3239234332133875824841) (5089254127220306371983561) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G036082F00LogY ^ 2) = (q11EdgeS001G036082F00LogY * q11EdgeS001G036082F00LogY) := pow_two q11EdgeS001G036082F00LogY
  have hBridge8 : (q11EdgeS001G036082F00LogY ^ 2) = N3.frac (3239234332133875824841) (5089254127220306371983561) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G036082F00LogH4 = N3.frac (6223438723156952774915860) (55981795399423370091819171) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G036082F00LogH5 = N3.frac (1) (11) := rfl
  have hInt19 : (5089254127220306371983561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (55981795399423370091819171 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (3239234332133875824841 : Int) * (1 : Int) * (55981795399423370091819171 : Int) = (3239234332133875824841 : Int) * 5089254127220306371983561 * 11 := rfl
  have hBridge23 : ((q11EdgeS001G036082F00LogY ^ 2) * q11EdgeS001G036082F00LogH5) = N3.frac (3239234332133875824841) (55981795399423370091819171) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (55981795399423370091819171 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (55981795399423370091819171 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 55981795399423370091819171 + (3239234332133875824841 : Int) * 9) * (55981795399423370091819171 : Int) = (6223438723156952774915860 : Int) * 9 * 55981795399423370091819171 := rfl
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS001G036082F00LogY ^ 2) * q11EdgeS001G036082F00LogH5)) = N3.frac (6223438723156952774915860) (55981795399423370091819171) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (55981795399423370091819171 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (55981795399423370091819171 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (6223438723156952774915860 : Int) * 55981795399423370091819171 = (6223438723156952774915860 : Int) * 55981795399423370091819171 := rfl
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS001G036082F00LogY ^ 2) * q11EdgeS001G036082F00LogH5)) = q11EdgeS001G036082F00LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G036082F00LogY ^ 2) 4 1 q11EdgeS001G036082F00LogH5 q11EdgeS001G036082F00LogH4 q11EdgeS001G036082F00LogH5_exact hBridge32
theorem q11EdgeS001G036082F00LogH3_exact : hsum (q11EdgeS001G036082F00LogY ^ 2) 3 3 = q11EdgeS001G036082F00LogH3 := by
  have hBridge1 : q11EdgeS001G036082F00LogY = N3.frac (56914271779) (2255937527331) := rfl
  have hInt2 : (2255937527331 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2255937527331 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (5089254127220306371983561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (56914271779 : Int) * (56914271779 : Int) * (5089254127220306371983561 : Int) = (3239234332133875824841 : Int) * 2255937527331 * 2255937527331 := rfl
  have hBridge6 : (q11EdgeS001G036082F00LogY * q11EdgeS001G036082F00LogY) = N3.frac (3239234332133875824841) (5089254127220306371983561) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G036082F00LogY ^ 2) = (q11EdgeS001G036082F00LogY * q11EdgeS001G036082F00LogY) := pow_two q11EdgeS001G036082F00LogY
  have hBridge8 : (q11EdgeS001G036082F00LogY ^ 2) = N3.frac (3239234332133875824841) (5089254127220306371983561) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G036082F00LogH3 = N3.frac (285046697520350015791529995025004444914121306795751) (1994339083000027021311284376402877092634827376535517) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G036082F00LogH4 = N3.frac (6223438723156952774915860) (55981795399423370091819171) := rfl
  have hInt19 : (5089254127220306371983561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (55981795399423370091819171 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (284905583285718145901612053771839584662118196647931 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (3239234332133875824841 : Int) * (6223438723156952774915860 : Int) * (284905583285718145901612053771839584662118196647931 : Int) = (20159176375981412845420179023551464571872878260 : Int) * 5089254127220306371983561 * 55981795399423370091819171 := rfl
  have hBridge23 : ((q11EdgeS001G036082F00LogY ^ 2) * q11EdgeS001G036082F00LogH4) = N3.frac (20159176375981412845420179023551464571872878260) (284905583285718145901612053771839584662118196647931) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (284905583285718145901612053771839584662118196647931 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1994339083000027021311284376402877092634827376535517 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 284905583285718145901612053771839584662118196647931 + (20159176375981412845420179023551464571872878260 : Int) * 7) * (1994339083000027021311284376402877092634827376535517 : Int) = (285046697520350015791529995025004444914121306795751 : Int) * 7 * 284905583285718145901612053771839584662118196647931 := rfl
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS001G036082F00LogY ^ 2) * q11EdgeS001G036082F00LogH4)) = N3.frac (285046697520350015791529995025004444914121306795751) (1994339083000027021311284376402877092634827376535517) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (1994339083000027021311284376402877092634827376535517 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (1994339083000027021311284376402877092634827376535517 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (285046697520350015791529995025004444914121306795751 : Int) * 1994339083000027021311284376402877092634827376535517 = (285046697520350015791529995025004444914121306795751 : Int) * 1994339083000027021311284376402877092634827376535517 := rfl
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS001G036082F00LogY ^ 2) * q11EdgeS001G036082F00LogH4)) = q11EdgeS001G036082F00LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G036082F00LogY ^ 2) 3 2 q11EdgeS001G036082F00LogH4 q11EdgeS001G036082F00LogH3 q11EdgeS001G036082F00LogH4_exact hBridge32
theorem q11EdgeS001G036082F00LogH2_exact : hsum (q11EdgeS001G036082F00LogY ^ 2) 2 4 = q11EdgeS001G036082F00LogH2 := by
  have hBridge1 : q11EdgeS001G036082F00LogY = N3.frac (56914271779) (2255937527331) := rfl
  have hInt2 : (2255937527331 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2255937527331 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (5089254127220306371983561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (56914271779 : Int) * (56914271779 : Int) * (5089254127220306371983561 : Int) = (3239234332133875824841 : Int) * 2255937527331 * 2255937527331 := rfl
  have hBridge6 : (q11EdgeS001G036082F00LogY * q11EdgeS001G036082F00LogY) = N3.frac (3239234332133875824841) (5089254127220306371983561) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G036082F00LogY ^ 2) = (q11EdgeS001G036082F00LogY * q11EdgeS001G036082F00LogY) := pow_two q11EdgeS001G036082F00LogY
  have hBridge8 : (q11EdgeS001G036082F00LogY ^ 2) = N3.frac (3239234332133875824841) (5089254127220306371983561) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G036082F00LogH2 = N3.frac (10154315074478995156708515883072781468037839536867903052415049482090651888992) (50748492046173243336003644265302909788939102943712813489868263760857283180185) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G036082F00LogH3 = N3.frac (285046697520350015791529995025004444914121306795751) (1994339083000027021311284376402877092634827376535517) := rfl
  have hInt19 : (5089254127220306371983561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1994339083000027021311284376402877092634827376535517 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (10149698409234648667200728853060581957787820588742562697973652752171456636037 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (3239234332133875824841 : Int) * (285046697520350015791529995025004444914121306795751 : Int) * (10149698409234648667200728853060581957787820588742562697973652752171456636037 : Int) = (923333048869297901557406002439902050003789625068070888279345983839050591 : Int) * 5089254127220306371983561 * 1994339083000027021311284376402877092634827376535517 := rfl
  have hBridge23 : ((q11EdgeS001G036082F00LogY ^ 2) * q11EdgeS001G036082F00LogH3) = N3.frac (923333048869297901557406002439902050003789625068070888279345983839050591) (10149698409234648667200728853060581957787820588742562697973652752171456636037) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (10149698409234648667200728853060581957787820588742562697973652752171456636037 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (50748492046173243336003644265302909788939102943712813489868263760857283180185 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 10149698409234648667200728853060581957787820588742562697973652752171456636037 + (923333048869297901557406002439902050003789625068070888279345983839050591 : Int) * 5) * (50748492046173243336003644265302909788939102943712813489868263760857283180185 : Int) = (10154315074478995156708515883072781468037839536867903052415049482090651888992 : Int) * 5 * 10149698409234648667200728853060581957787820588742562697973652752171456636037 := rfl
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS001G036082F00LogY ^ 2) * q11EdgeS001G036082F00LogH3)) = N3.frac (10154315074478995156708515883072781468037839536867903052415049482090651888992) (50748492046173243336003644265302909788939102943712813489868263760857283180185) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (50748492046173243336003644265302909788939102943712813489868263760857283180185 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (50748492046173243336003644265302909788939102943712813489868263760857283180185 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (10154315074478995156708515883072781468037839536867903052415049482090651888992 : Int) * 50748492046173243336003644265302909788939102943712813489868263760857283180185 = (10154315074478995156708515883072781468037839536867903052415049482090651888992 : Int) * 50748492046173243336003644265302909788939102943712813489868263760857283180185 := rfl
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS001G036082F00LogY ^ 2) * q11EdgeS001G036082F00LogH3)) = q11EdgeS001G036082F00LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G036082F00LogY ^ 2) 2 3 q11EdgeS001G036082F00LogH3 q11EdgeS001G036082F00LogH2 q11EdgeS001G036082F00LogH3_exact hBridge32
theorem q11EdgeS001G036082F00LogH1_exact : hsum (q11EdgeS001G036082F00LogY ^ 2) 1 5 = q11EdgeS001G036082F00LogH1 := by
  have hBridge1 : q11EdgeS001G036082F00LogY = N3.frac (56914271779) (2255937527331) := rfl
  have hInt2 : (2255937527331 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2255937527331 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (5089254127220306371983561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (56914271779 : Int) * (56914271779 : Int) * (5089254127220306371983561 : Int) = (3239234332133875824841 : Int) * 2255937527331 * 2255937527331 := rfl
  have hBridge6 : (q11EdgeS001G036082F00LogY * q11EdgeS001G036082F00LogY) = N3.frac (3239234332133875824841) (5089254127220306371983561) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G036082F00LogY ^ 2) = (q11EdgeS001G036082F00LogY * q11EdgeS001G036082F00LogY) := pow_two q11EdgeS001G036082F00LogY
  have hBridge8 : (q11EdgeS001G036082F00LogY ^ 2) = N3.frac (3239234332133875824841) (5089254127220306371983561) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G036082F00LogH1 = N3.frac (86123549738073246705784371062694754664049108260810075769474312971693770441440845306063267118975029867) (258271972596194069371060823526313814448133954236535429720536854267841310488897795152733446760620938785) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G036082F00LogH2 = N3.frac (10154315074478995156708515883072781468037839536867903052415049482090651888992) (50748492046173243336003644265302909788939102943712813489868263760857283180185) := rfl
  have hInt19 : (5089254127220306371983561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (50748492046173243336003644265302909788939102943712813489868263760857283180185 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (258271972596194069371060823526313814448133954236535429720536854267841310488897795152733446760620938785 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (3239234332133875824841 : Int) * (10154315074478995156708515883072781468037839536867903052415049482090651888992 : Int) * (258271972596194069371060823526313814448133954236535429720536854267841310488897795152733446760620938785 : Int) = (32892206008556915430763220590149848004456848631599195962028215746666945141580255152118198768050272 : Int) * 5089254127220306371983561 * 50748492046173243336003644265302909788939102943712813489868263760857283180185 := rfl
  have hBridge23 : ((q11EdgeS001G036082F00LogY ^ 2) * q11EdgeS001G036082F00LogH2) = N3.frac (32892206008556915430763220590149848004456848631599195962028215746666945141580255152118198768050272) (258271972596194069371060823526313814448133954236535429720536854267841310488897795152733446760620938785) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (258271972596194069371060823526313814448133954236535429720536854267841310488897795152733446760620938785 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (258271972596194069371060823526313814448133954236535429720536854267841310488897795152733446760620938785 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 258271972596194069371060823526313814448133954236535429720536854267841310488897795152733446760620938785 + (32892206008556915430763220590149848004456848631599195962028215746666945141580255152118198768050272 : Int) * 3) * (258271972596194069371060823526313814448133954236535429720536854267841310488897795152733446760620938785 : Int) = (86123549738073246705784371062694754664049108260810075769474312971693770441440845306063267118975029867 : Int) * 3 * 258271972596194069371060823526313814448133954236535429720536854267841310488897795152733446760620938785 := rfl
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS001G036082F00LogY ^ 2) * q11EdgeS001G036082F00LogH2)) = N3.frac (86123549738073246705784371062694754664049108260810075769474312971693770441440845306063267118975029867) (258271972596194069371060823526313814448133954236535429720536854267841310488897795152733446760620938785) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (258271972596194069371060823526313814448133954236535429720536854267841310488897795152733446760620938785 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (258271972596194069371060823526313814448133954236535429720536854267841310488897795152733446760620938785 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (86123549738073246705784371062694754664049108260810075769474312971693770441440845306063267118975029867 : Int) * 258271972596194069371060823526313814448133954236535429720536854267841310488897795152733446760620938785 = (86123549738073246705784371062694754664049108260810075769474312971693770441440845306063267118975029867 : Int) * 258271972596194069371060823526313814448133954236535429720536854267841310488897795152733446760620938785 := rfl
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS001G036082F00LogY ^ 2) * q11EdgeS001G036082F00LogH2)) = q11EdgeS001G036082F00LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G036082F00LogY ^ 2) 1 4 q11EdgeS001G036082F00LogH2 q11EdgeS001G036082F00LogH1 q11EdgeS001G036082F00LogH2_exact hBridge32
theorem q11EdgeS001G036082F00LogH0_exact : hsum (q11EdgeS001G036082F00LogY ^ 2) 0 6 = q11EdgeS001G036082F00LogH0 := by
  have hBridge1 : q11EdgeS001G036082F00LogY = N3.frac (56914271779) (2255937527331) := rfl
  have hInt2 : (2255937527331 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2255937527331 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (5089254127220306371983561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (56914271779 : Int) * (56914271779 : Int) * (5089254127220306371983561 : Int) = (3239234332133875824841 : Int) * 2255937527331 * 2255937527331 := rfl
  have hBridge6 : (q11EdgeS001G036082F00LogY * q11EdgeS001G036082F00LogY) = N3.frac (3239234332133875824841) (5089254127220306371983561) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G036082F00LogY ^ 2) = (q11EdgeS001G036082F00LogY * q11EdgeS001G036082F00LogY) := pow_two q11EdgeS001G036082F00LogY
  have hBridge8 : (q11EdgeS001G036082F00LogY ^ 2) = N3.frac (3239234332133875824841) (5089254127220306371983561) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G036082F00LogH0 = N3.frac (1314690676839627339636820296055997290735767537833334825232894267503725500600398910971540075863665522626927377944309517642839532) (1314411702480510533307300793972857170793301528163717570719112918535706995113576421700474865483195794478547382054659590407313385) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G036082F00LogH1 = N3.frac (86123549738073246705784371062694754664049108260810075769474312971693770441440845306063267118975029867) (258271972596194069371060823526313814448133954236535429720536854267841310488897795152733446760620938785) := rfl
  have hInt19 : (5089254127220306371983561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (258271972596194069371060823526313814448133954236535429720536854267841310488897795152733446760620938785 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1314411702480510533307300793972857170793301528163717570719112918535706995113576421700474865483195794478547382054659590407313385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (3239234332133875824841 : Int) * (86123549738073246705784371062694754664049108260810075769474312971693770441440845306063267118975029867 : Int) * (1314411702480510533307300793972857170793301528163717570719112918535706995113576421700474865483195794478547382054659590407313385 : Int) = (278974359116806329519502083140119942466009669617254513781348968018505486822489271065210380469728148379995889649927235526147 : Int) * 5089254127220306371983561 * 258271972596194069371060823526313814448133954236535429720536854267841310488897795152733446760620938785 := rfl
  have hBridge23 : ((q11EdgeS001G036082F00LogY ^ 2) * q11EdgeS001G036082F00LogH1) = N3.frac (278974359116806329519502083140119942466009669617254513781348968018505486822489271065210380469728148379995889649927235526147) (1314411702480510533307300793972857170793301528163717570719112918535706995113576421700474865483195794478547382054659590407313385) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1314411702480510533307300793972857170793301528163717570719112918535706995113576421700474865483195794478547382054659590407313385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1314411702480510533307300793972857170793301528163717570719112918535706995113576421700474865483195794478547382054659590407313385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1314411702480510533307300793972857170793301528163717570719112918535706995113576421700474865483195794478547382054659590407313385 + (278974359116806329519502083140119942466009669617254513781348968018505486822489271065210380469728148379995889649927235526147 : Int) * 1) * (1314411702480510533307300793972857170793301528163717570719112918535706995113576421700474865483195794478547382054659590407313385 : Int) = (1314690676839627339636820296055997290735767537833334825232894267503725500600398910971540075863665522626927377944309517642839532 : Int) * 1 * 1314411702480510533307300793972857170793301528163717570719112918535706995113576421700474865483195794478547382054659590407313385 := rfl
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS001G036082F00LogY ^ 2) * q11EdgeS001G036082F00LogH1)) = N3.frac (1314690676839627339636820296055997290735767537833334825232894267503725500600398910971540075863665522626927377944309517642839532) (1314411702480510533307300793972857170793301528163717570719112918535706995113576421700474865483195794478547382054659590407313385) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (1314411702480510533307300793972857170793301528163717570719112918535706995113576421700474865483195794478547382054659590407313385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (1314411702480510533307300793972857170793301528163717570719112918535706995113576421700474865483195794478547382054659590407313385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1314690676839627339636820296055997290735767537833334825232894267503725500600398910971540075863665522626927377944309517642839532 : Int) * 1314411702480510533307300793972857170793301528163717570719112918535706995113576421700474865483195794478547382054659590407313385 = (1314690676839627339636820296055997290735767537833334825232894267503725500600398910971540075863665522626927377944309517642839532 : Int) * 1314411702480510533307300793972857170793301528163717570719112918535706995113576421700474865483195794478547382054659590407313385 := rfl
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS001G036082F00LogY ^ 2) * q11EdgeS001G036082F00LogH1)) = q11EdgeS001G036082F00LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G036082F00LogY ^ 2) 0 5 q11EdgeS001G036082F00LogH1 q11EdgeS001G036082F00LogH0 q11EdgeS001G036082F00LogH1_exact hBridge32
theorem q11EdgeS001G036082F00LogP0_exact : (q11EdgeS001G036082F00LogY ^ 2) ^ (0 : Nat) = q11EdgeS001G036082F00LogP0 := by
  have hBridge1 : q11EdgeS001G036082F00LogP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS001G036082F00LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS001G036082F00LogP1_exact : (q11EdgeS001G036082F00LogY ^ 2) ^ (1 : Nat) = q11EdgeS001G036082F00LogP1 := by
  have hBridge1 : q11EdgeS001G036082F00LogP1 = N3.frac (3239234332133875824841) (5089254127220306371983561) := rfl
  have hBridge2 : q11EdgeS001G036082F00LogP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS001G036082F00LogY = N3.frac (56914271779) (2255937527331) := rfl
  have hInt4 : (2255937527331 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2255937527331 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (5089254127220306371983561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (56914271779 : Int) * (56914271779 : Int) * (5089254127220306371983561 : Int) = (3239234332133875824841 : Int) * 2255937527331 * 2255937527331 := rfl
  have hBridge8 : (q11EdgeS001G036082F00LogY * q11EdgeS001G036082F00LogY) = N3.frac (3239234332133875824841) (5089254127220306371983561) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G036082F00LogY ^ 2) = (q11EdgeS001G036082F00LogY * q11EdgeS001G036082F00LogY) := pow_two q11EdgeS001G036082F00LogY
  have hBridge10 : (q11EdgeS001G036082F00LogY ^ 2) = N3.frac (3239234332133875824841) (5089254127220306371983561) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (5089254127220306371983561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (5089254127220306371983561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) * (3239234332133875824841 : Int) * (5089254127220306371983561 : Int) = (3239234332133875824841 : Int) * 1 * 5089254127220306371983561 := rfl
  have hBridge15 : (q11EdgeS001G036082F00LogP0 * (q11EdgeS001G036082F00LogY ^ 2)) = N3.frac (3239234332133875824841) (5089254127220306371983561) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (5089254127220306371983561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (5089254127220306371983561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (3239234332133875824841 : Int) * 5089254127220306371983561 = (3239234332133875824841 : Int) * 5089254127220306371983561 := rfl
  have hBridge19 : (q11EdgeS001G036082F00LogP0 * (q11EdgeS001G036082F00LogY ^ 2)) = q11EdgeS001G036082F00LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G036082F00LogY ^ 2) 0 q11EdgeS001G036082F00LogP0 q11EdgeS001G036082F00LogP1 q11EdgeS001G036082F00LogP0_exact hBridge19
theorem q11EdgeS001G036082F00LogP2_exact : (q11EdgeS001G036082F00LogY ^ 2) ^ (2 : Nat) = q11EdgeS001G036082F00LogP2 := by
  have hBridge1 : q11EdgeS001G036082F00LogP2 = N3.frac (10492639058474796560117494018900858112675281) (25900507571428922354692004888349053151101654240721) := rfl
  have hBridge2 : q11EdgeS001G036082F00LogP1 = N3.frac (3239234332133875824841) (5089254127220306371983561) := rfl
  have hBridge3 : q11EdgeS001G036082F00LogY = N3.frac (56914271779) (2255937527331) := rfl
  have hInt4 : (2255937527331 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2255937527331 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (5089254127220306371983561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (56914271779 : Int) * (56914271779 : Int) * (5089254127220306371983561 : Int) = (3239234332133875824841 : Int) * 2255937527331 * 2255937527331 := rfl
  have hBridge8 : (q11EdgeS001G036082F00LogY * q11EdgeS001G036082F00LogY) = N3.frac (3239234332133875824841) (5089254127220306371983561) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G036082F00LogY ^ 2) = (q11EdgeS001G036082F00LogY * q11EdgeS001G036082F00LogY) := pow_two q11EdgeS001G036082F00LogY
  have hBridge10 : (q11EdgeS001G036082F00LogY ^ 2) = N3.frac (3239234332133875824841) (5089254127220306371983561) := hBridge9.trans hBridge8
  have hInt11 : (5089254127220306371983561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (5089254127220306371983561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (25900507571428922354692004888349053151101654240721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3239234332133875824841 : Int) * (3239234332133875824841 : Int) * (25900507571428922354692004888349053151101654240721 : Int) = (10492639058474796560117494018900858112675281 : Int) * 5089254127220306371983561 * 5089254127220306371983561 := rfl
  have hBridge15 : (q11EdgeS001G036082F00LogP1 * (q11EdgeS001G036082F00LogY ^ 2)) = N3.frac (10492639058474796560117494018900858112675281) (25900507571428922354692004888349053151101654240721) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (25900507571428922354692004888349053151101654240721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (25900507571428922354692004888349053151101654240721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (10492639058474796560117494018900858112675281 : Int) * 25900507571428922354692004888349053151101654240721 = (10492639058474796560117494018900858112675281 : Int) * 25900507571428922354692004888349053151101654240721 := rfl
  have hBridge19 : (q11EdgeS001G036082F00LogP1 * (q11EdgeS001G036082F00LogY ^ 2)) = q11EdgeS001G036082F00LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G036082F00LogY ^ 2) 1 q11EdgeS001G036082F00LogP1 q11EdgeS001G036082F00LogP2 q11EdgeS001G036082F00LogP1_exact hBridge19
theorem q11EdgeS001G036082F00LogP3_exact : (q11EdgeS001G036082F00LogY ^ 2) ^ (3 : Nat) = q11EdgeS001G036082F00LogP3 := by
  have hBridge1 : q11EdgeS001G036082F00LogP3 = N3.frac (33988116672900427282960295600723715458492731006984401761066455321) (131814265054995437236373101987799765685556111542111203869787698080148787481) := rfl
  have hBridge2 : q11EdgeS001G036082F00LogP2 = N3.frac (10492639058474796560117494018900858112675281) (25900507571428922354692004888349053151101654240721) := rfl
  have hBridge3 : q11EdgeS001G036082F00LogY = N3.frac (56914271779) (2255937527331) := rfl
  have hInt4 : (2255937527331 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2255937527331 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (5089254127220306371983561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (56914271779 : Int) * (56914271779 : Int) * (5089254127220306371983561 : Int) = (3239234332133875824841 : Int) * 2255937527331 * 2255937527331 := rfl
  have hBridge8 : (q11EdgeS001G036082F00LogY * q11EdgeS001G036082F00LogY) = N3.frac (3239234332133875824841) (5089254127220306371983561) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G036082F00LogY ^ 2) = (q11EdgeS001G036082F00LogY * q11EdgeS001G036082F00LogY) := pow_two q11EdgeS001G036082F00LogY
  have hBridge10 : (q11EdgeS001G036082F00LogY ^ 2) = N3.frac (3239234332133875824841) (5089254127220306371983561) := hBridge9.trans hBridge8
  have hInt11 : (25900507571428922354692004888349053151101654240721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (5089254127220306371983561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (131814265054995437236373101987799765685556111542111203869787698080148787481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (10492639058474796560117494018900858112675281 : Int) * (3239234332133875824841 : Int) * (131814265054995437236373101987799765685556111542111203869787698080148787481 : Int) = (33988116672900427282960295600723715458492731006984401761066455321 : Int) * 25900507571428922354692004888349053151101654240721 * 5089254127220306371983561 := rfl
  have hBridge15 : (q11EdgeS001G036082F00LogP2 * (q11EdgeS001G036082F00LogY ^ 2)) = N3.frac (33988116672900427282960295600723715458492731006984401761066455321) (131814265054995437236373101987799765685556111542111203869787698080148787481) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (131814265054995437236373101987799765685556111542111203869787698080148787481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (131814265054995437236373101987799765685556111542111203869787698080148787481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (33988116672900427282960295600723715458492731006984401761066455321 : Int) * 131814265054995437236373101987799765685556111542111203869787698080148787481 = (33988116672900427282960295600723715458492731006984401761066455321 : Int) * 131814265054995437236373101987799765685556111542111203869787698080148787481 := rfl
  have hBridge19 : (q11EdgeS001G036082F00LogP2 * (q11EdgeS001G036082F00LogY ^ 2)) = q11EdgeS001G036082F00LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G036082F00LogY ^ 2) 2 q11EdgeS001G036082F00LogP2 q11EdgeS001G036082F00LogP3 q11EdgeS001G036082F00LogP2_exact hBridge19
theorem q11EdgeS001G036082F00LogP4_exact : (q11EdgeS001G036082F00LogY ^ 2) ^ (4 : Nat) = q11EdgeS001G036082F00LogP4 := by
  have hBridge1 : q11EdgeS001G036082F00LogP4 = N3.frac (110095474411430865226811157397100473237548846253820702835090496327110985277914948428961) (670836292457646933431326814354061855709438842172819297975420400695691715555578688708398563014599841) := rfl
  have hBridge2 : q11EdgeS001G036082F00LogP3 = N3.frac (33988116672900427282960295600723715458492731006984401761066455321) (131814265054995437236373101987799765685556111542111203869787698080148787481) := rfl
  have hBridge3 : q11EdgeS001G036082F00LogY = N3.frac (56914271779) (2255937527331) := rfl
  have hInt4 : (2255937527331 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2255937527331 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (5089254127220306371983561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (56914271779 : Int) * (56914271779 : Int) * (5089254127220306371983561 : Int) = (3239234332133875824841 : Int) * 2255937527331 * 2255937527331 := rfl
  have hBridge8 : (q11EdgeS001G036082F00LogY * q11EdgeS001G036082F00LogY) = N3.frac (3239234332133875824841) (5089254127220306371983561) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G036082F00LogY ^ 2) = (q11EdgeS001G036082F00LogY * q11EdgeS001G036082F00LogY) := pow_two q11EdgeS001G036082F00LogY
  have hBridge10 : (q11EdgeS001G036082F00LogY ^ 2) = N3.frac (3239234332133875824841) (5089254127220306371983561) := hBridge9.trans hBridge8
  have hInt11 : (131814265054995437236373101987799765685556111542111203869787698080148787481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (5089254127220306371983561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (670836292457646933431326814354061855709438842172819297975420400695691715555578688708398563014599841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (33988116672900427282960295600723715458492731006984401761066455321 : Int) * (3239234332133875824841 : Int) * (670836292457646933431326814354061855709438842172819297975420400695691715555578688708398563014599841 : Int) = (110095474411430865226811157397100473237548846253820702835090496327110985277914948428961 : Int) * 131814265054995437236373101987799765685556111542111203869787698080148787481 * 5089254127220306371983561 := rfl
  have hBridge15 : (q11EdgeS001G036082F00LogP3 * (q11EdgeS001G036082F00LogY ^ 2)) = N3.frac (110095474411430865226811157397100473237548846253820702835090496327110985277914948428961) (670836292457646933431326814354061855709438842172819297975420400695691715555578688708398563014599841) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (670836292457646933431326814354061855709438842172819297975420400695691715555578688708398563014599841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (670836292457646933431326814354061855709438842172819297975420400695691715555578688708398563014599841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (110095474411430865226811157397100473237548846253820702835090496327110985277914948428961 : Int) * 670836292457646933431326814354061855709438842172819297975420400695691715555578688708398563014599841 = (110095474411430865226811157397100473237548846253820702835090496327110985277914948428961 : Int) * 670836292457646933431326814354061855709438842172819297975420400695691715555578688708398563014599841 := rfl
  have hBridge19 : (q11EdgeS001G036082F00LogP3 * (q11EdgeS001G036082F00LogY ^ 2)) = q11EdgeS001G036082F00LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G036082F00LogY ^ 2) 3 q11EdgeS001G036082F00LogP3 q11EdgeS001G036082F00LogP4 q11EdgeS001G036082F00LogP3_exact hBridge19
theorem q11EdgeS001G036082F00LogP5_exact : (q11EdgeS001G036082F00LogY ^ 2) ^ (5 : Nat) = q11EdgeS001G036082F00LogP5 := by
  have hBridge1 : q11EdgeS001G036082F00LogP5 = N3.frac (356625040526073474335243184002629258409194118748793904321053009469467893281240726431733005630623130967620201) (3414056370079248138460521542786642002060523449775889794075617970222615571723575121299934715540768297346876317025089845213801) := rfl
  have hBridge2 : q11EdgeS001G036082F00LogP4 = N3.frac (110095474411430865226811157397100473237548846253820702835090496327110985277914948428961) (670836292457646933431326814354061855709438842172819297975420400695691715555578688708398563014599841) := rfl
  have hBridge3 : q11EdgeS001G036082F00LogY = N3.frac (56914271779) (2255937527331) := rfl
  have hInt4 : (2255937527331 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2255937527331 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (5089254127220306371983561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (56914271779 : Int) * (56914271779 : Int) * (5089254127220306371983561 : Int) = (3239234332133875824841 : Int) * 2255937527331 * 2255937527331 := rfl
  have hBridge8 : (q11EdgeS001G036082F00LogY * q11EdgeS001G036082F00LogY) = N3.frac (3239234332133875824841) (5089254127220306371983561) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G036082F00LogY ^ 2) = (q11EdgeS001G036082F00LogY * q11EdgeS001G036082F00LogY) := pow_two q11EdgeS001G036082F00LogY
  have hBridge10 : (q11EdgeS001G036082F00LogY ^ 2) = N3.frac (3239234332133875824841) (5089254127220306371983561) := hBridge9.trans hBridge8
  have hInt11 : (670836292457646933431326814354061855709438842172819297975420400695691715555578688708398563014599841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (5089254127220306371983561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (3414056370079248138460521542786642002060523449775889794075617970222615571723575121299934715540768297346876317025089845213801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (110095474411430865226811157397100473237548846253820702835090496327110985277914948428961 : Int) * (3239234332133875824841 : Int) * (3414056370079248138460521542786642002060523449775889794075617970222615571723575121299934715540768297346876317025089845213801 : Int) = (356625040526073474335243184002629258409194118748793904321053009469467893281240726431733005630623130967620201 : Int) * 670836292457646933431326814354061855709438842172819297975420400695691715555578688708398563014599841 * 5089254127220306371983561 := rfl
  have hBridge15 : (q11EdgeS001G036082F00LogP4 * (q11EdgeS001G036082F00LogY ^ 2)) = N3.frac (356625040526073474335243184002629258409194118748793904321053009469467893281240726431733005630623130967620201) (3414056370079248138460521542786642002060523449775889794075617970222615571723575121299934715540768297346876317025089845213801) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (3414056370079248138460521542786642002060523449775889794075617970222615571723575121299934715540768297346876317025089845213801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (3414056370079248138460521542786642002060523449775889794075617970222615571723575121299934715540768297346876317025089845213801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (356625040526073474335243184002629258409194118748793904321053009469467893281240726431733005630623130967620201 : Int) * 3414056370079248138460521542786642002060523449775889794075617970222615571723575121299934715540768297346876317025089845213801 = (356625040526073474335243184002629258409194118748793904321053009469467893281240726431733005630623130967620201 : Int) * 3414056370079248138460521542786642002060523449775889794075617970222615571723575121299934715540768297346876317025089845213801 := rfl
  have hBridge19 : (q11EdgeS001G036082F00LogP4 * (q11EdgeS001G036082F00LogY ^ 2)) = q11EdgeS001G036082F00LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G036082F00LogY ^ 2) 4 q11EdgeS001G036082F00LogP4 q11EdgeS001G036082F00LogP5 q11EdgeS001G036082F00LogP4_exact hBridge19
theorem q11EdgeS001G036082F00LogP6_exact : (q11EdgeS001G036082F00LogY ^ 2) ^ (6 : Nat) = q11EdgeS001G036082F00LogP6 := by
  have hBridge1 : q11EdgeS001G036082F00LogP6 = N3.frac (1155192074970692010680623738133911197521436421785829096614658945480315311412717490632682070339194043189531504443044856871689213041) (17375000471988591278356801525403583295629076826447125197365696453644570043481608574414855400355910783621942501870831714196562013604245610674502325361) := rfl
  have hBridge2 : q11EdgeS001G036082F00LogP5 = N3.frac (356625040526073474335243184002629258409194118748793904321053009469467893281240726431733005630623130967620201) (3414056370079248138460521542786642002060523449775889794075617970222615571723575121299934715540768297346876317025089845213801) := rfl
  have hBridge3 : q11EdgeS001G036082F00LogY = N3.frac (56914271779) (2255937527331) := rfl
  have hInt4 : (2255937527331 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2255937527331 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (5089254127220306371983561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (56914271779 : Int) * (56914271779 : Int) * (5089254127220306371983561 : Int) = (3239234332133875824841 : Int) * 2255937527331 * 2255937527331 := rfl
  have hBridge8 : (q11EdgeS001G036082F00LogY * q11EdgeS001G036082F00LogY) = N3.frac (3239234332133875824841) (5089254127220306371983561) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G036082F00LogY ^ 2) = (q11EdgeS001G036082F00LogY * q11EdgeS001G036082F00LogY) := pow_two q11EdgeS001G036082F00LogY
  have hBridge10 : (q11EdgeS001G036082F00LogY ^ 2) = N3.frac (3239234332133875824841) (5089254127220306371983561) := hBridge9.trans hBridge8
  have hInt11 : (3414056370079248138460521542786642002060523449775889794075617970222615571723575121299934715540768297346876317025089845213801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (5089254127220306371983561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (17375000471988591278356801525403583295629076826447125197365696453644570043481608574414855400355910783621942501870831714196562013604245610674502325361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (356625040526073474335243184002629258409194118748793904321053009469467893281240726431733005630623130967620201 : Int) * (3239234332133875824841 : Int) * (17375000471988591278356801525403583295629076826447125197365696453644570043481608574414855400355910783621942501870831714196562013604245610674502325361 : Int) = (1155192074970692010680623738133911197521436421785829096614658945480315311412717490632682070339194043189531504443044856871689213041 : Int) * 3414056370079248138460521542786642002060523449775889794075617970222615571723575121299934715540768297346876317025089845213801 * 5089254127220306371983561 := rfl
  have hBridge15 : (q11EdgeS001G036082F00LogP5 * (q11EdgeS001G036082F00LogY ^ 2)) = N3.frac (1155192074970692010680623738133911197521436421785829096614658945480315311412717490632682070339194043189531504443044856871689213041) (17375000471988591278356801525403583295629076826447125197365696453644570043481608574414855400355910783621942501870831714196562013604245610674502325361) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (17375000471988591278356801525403583295629076826447125197365696453644570043481608574414855400355910783621942501870831714196562013604245610674502325361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (17375000471988591278356801525403583295629076826447125197365696453644570043481608574414855400355910783621942501870831714196562013604245610674502325361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1155192074970692010680623738133911197521436421785829096614658945480315311412717490632682070339194043189531504443044856871689213041 : Int) * 17375000471988591278356801525403583295629076826447125197365696453644570043481608574414855400355910783621942501870831714196562013604245610674502325361 = (1155192074970692010680623738133911197521436421785829096614658945480315311412717490632682070339194043189531504443044856871689213041 : Int) * 17375000471988591278356801525403583295629076826447125197365696453644570043481608574414855400355910783621942501870831714196562013604245610674502325361 := rfl
  have hBridge19 : (q11EdgeS001G036082F00LogP5 * (q11EdgeS001G036082F00LogY ^ 2)) = q11EdgeS001G036082F00LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G036082F00LogY ^ 2) 5 q11EdgeS001G036082F00LogP5 q11EdgeS001G036082F00LogP6 q11EdgeS001G036082F00LogP5_exact hBridge19
def q11EdgeS001G036082F00LogPositive : QI := ⟨((1170930165221 : Rat) / 549755813888), ((585465082611 : Rat) / 274877906944)⟩
theorem q11EdgeS001G036082F00LogPositive_exact : logPos q11EdgeS001G036082F00LogArgument q11EdgeS001G036082F00LogK = q11EdgeS001G036082F00LogPositive := by
  refine q11LogPos082_exact q11EdgeS001G036082F00LogArgument q11EdgeS001G036082F00LogK q11EdgeS001G036082F00LogDown q11EdgeS001G036082F00LogUp q11EdgeS001G036082F00LogY q11EdgeS001G036082F00LogH0 q11EdgeS001G036082F00LogP6 q11EdgeS001G036082F00LogPositive
    q11EdgeS001G036082F00LogDown_exact q11EdgeS001G036082F00LogUp_exact q11EdgeS001G036082F00LogY_exact q11EdgeS001G036082F00LogH0_exact q11EdgeS001G036082F00LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G036082F00LogDown = N3.frac (1156425899555) (1099511627776) := rfl
  have hBridge5 : q11EdgeS001G036082F00LogUp = N3.frac (289106474889) (274877906944) := rfl
  have hBridge6 : q11EdgeS001G036082F00LogY = N3.frac (56914271779) (2255937527331) := rfl
  have hBridge7 : q11EdgeS001G036082F00LogH0 = N3.frac (1314690676839627339636820296055997290735767537833334825232894267503725500600398910971540075863665522626927377944309517642839532) (1314411702480510533307300793972857170793301528163717570719112918535706995113576421700474865483195794478547382054659590407313385) := rfl
  have hBridge8 : q11EdgeS001G036082F00LogP6 = N3.frac (1155192074970692010680623738133911197521436421785829096614658945480315311412717490632682070339194043189531504443044856871689213041) (17375000471988591278356801525403583295629076826447125197365696453644570043481608574414855400355910783621942501870831714196562013604245610674502325361) := rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt11 : (0 : Int) * 1099511627776 < (1156425899555 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1156425899554 rfl
  have hBridge12 : (0 : Rat) < q11EdgeS001G036082F00LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt14 : 0 < (2255937527331 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2255937527330 rfl
  have hInt15 : (0 : Int) * 2255937527331 ≤ (56914271779 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 56914271779 rfl
  have hBridge16 : (0 : Rat) ≤ q11EdgeS001G036082F00LogY := by simpa only [hBridge1, hBridge6] using N3.le hInt13 hInt14 hInt15
  have hInt17 : (2255937527331 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1314411702480510533307300793972857170793301528163717570719112918535706995113576421700474865483195794478547382054659590407313385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (2965230685988812971727772270724980473808673001143560673436713724983221675788441692279072198346675561127672243597112118670399804895719625435 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (56914271779 : Int) * (1314690676839627339636820296055997290735767537833334825232894267503725500600398910971540075863665522626927377944309517642839532 : Int) * (2965230685988812971727772270724980473808673001143560673436713724983221675788441692279072198346675561127672243597112118670399804895719625435 : Int) = (74824662486968011205168729485114271607823152524412083049210411311478161036183931294849856811894937705941018812018282213620964577533167428 : Int) * 2255937527331 * 1314411702480510533307300793972857170793301528163717570719112918535706995113576421700474865483195794478547382054659590407313385 := rfl
  have hBridge21 : (q11EdgeS001G036082F00LogY * q11EdgeS001G036082F00LogH0) = N3.frac (74824662486968011205168729485114271607823152524412083049210411311478161036183931294849856811894937705941018812018282213620964577533167428) (2965230685988812971727772270724980473808673001143560673436713724983221675788441692279072198346675561127672243597112118670399804895719625435) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (2965230685988812971727772270724980473808673001143560673436713724983221675788441692279072198346675561127672243597112118670399804895719625435 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (2965230685988812971727772270724980473808673001143560673436713724983221675788441692279072198346675561127672243597112118670399804895719625435 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (2 : Int) * (74824662486968011205168729485114271607823152524412083049210411311478161036183931294849856811894937705941018812018282213620964577533167428 : Int) * (2965230685988812971727772270724980473808673001143560673436713724983221675788441692279072198346675561127672243597112118670399804895719625435 : Int) = (149649324973936022410337458970228543215646305048824166098420822622956322072367862589699713623789875411882037624036564427241929155066334856 : Int) * 1 * 2965230685988812971727772270724980473808673001143560673436713724983221675788441692279072198346675561127672243597112118670399804895719625435 := rfl
  have hBridge26 : ((2 : Rat) * (q11EdgeS001G036082F00LogY * q11EdgeS001G036082F00LogH0)) = N3.frac (149649324973936022410337458970228543215646305048824166098420822622956322072367862589699713623789875411882037624036564427241929155066334856) (2965230685988812971727772270724980473808673001143560673436713724983221675788441692279072198346675561127672243597112118670399804895719625435) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge21).trans (N3.mul hInt22 hInt23 hInt24 hInt25)
  have hInt27 : (2255937527331 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (17375000471988591278356801525403583295629076826447125197365696453644570043481608574414855400355910783621942501870831714196562013604245610674502325361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (39196915602152900536938235169984888681788555556001360243558554612595647007026535201739856802072825430554523539985539938877008198271564226148646874963903991941491 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (56914271779 : Int) * (1155192074970692010680623738133911197521436421785829096614658945480315311412717490632682070339194043189531504443044856871689213041 : Int) * (39196915602152900536938235169984888681788555556001360243558554612595647007026535201739856802072825430554523539985539938877008198271564226148646874963903991941491 : Int) = (65746915711828908555580990201392348191986383687987953735572748058460209328358423698815354010985284489906860051554201010283475601838105069939 : Int) * 2255937527331 * 17375000471988591278356801525403583295629076826447125197365696453644570043481608574414855400355910783621942501870831714196562013604245610674502325361 := rfl
  have hBridge31 : (q11EdgeS001G036082F00LogY * q11EdgeS001G036082F00LogP6) = N3.frac (65746915711828908555580990201392348191986383687987953735572748058460209328358423698815354010985284489906860051554201010283475601838105069939) (39196915602152900536938235169984888681788555556001360243558554612595647007026535201739856802072825430554523539985539938877008198271564226148646874963903991941491) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge8).trans (N3.mul hInt27 hInt28 hInt29 hInt30)
  have hInt32 : (2255937527331 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (2255937527331 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (5089254127220306371983561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (56914271779 : Int) * (56914271779 : Int) * (5089254127220306371983561 : Int) = (3239234332133875824841 : Int) * 2255937527331 * 2255937527331 := rfl
  have hBridge36 : (q11EdgeS001G036082F00LogY * q11EdgeS001G036082F00LogY) = N3.frac (3239234332133875824841) (5089254127220306371983561) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt32 hInt33 hInt34 hInt35)
  have hBridge37 : (q11EdgeS001G036082F00LogY ^ 2) = (q11EdgeS001G036082F00LogY * q11EdgeS001G036082F00LogY) := pow_two q11EdgeS001G036082F00LogY
  have hBridge38 : (q11EdgeS001G036082F00LogY ^ 2) = N3.frac (3239234332133875824841) (5089254127220306371983561) := hBridge37.trans hBridge36
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (5089254127220306371983561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (5089254127220306371983561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((1 : Int) * 5089254127220306371983561 - (3239234332133875824841 : Int) * 1) * (5089254127220306371983561 : Int) = (5086014892888172496158720 : Int) * 1 * 5089254127220306371983561 := rfl
  have hBridge43 : ((1 : Rat) - (q11EdgeS001G036082F00LogY ^ 2)) = N3.frac (5086014892888172496158720) (5089254127220306371983561) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge38).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (39196915602152900536938235169984888681788555556001360243558554612595647007026535201739856802072825430554523539985539938877008198271564226148646874963903991941491 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (5089254127220306371983561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (39171967350098999635509980255970606886447149335994449978392401405716079923223093622703123612720723716769105428520814182023573700334013905263849751926851051192320 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (5086014892888172496158720 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt48 : (65746915711828908555580990201392348191986383687987953735572748058460209328358423698815354010985284489906860051554201010283475601838105069939 : Int) * 5089254127220306371983561 * (39171967350098999635509980255970606886447149335994449978392401405716079923223093622703123612720723716769105428520814182023573700334013905263849751926851051192320 : Int) = (65746915711828908555580990201392348191986383687987953735572748058460209328358423698815354010985284489906860051554201010283475601838105069939 : Int) * 39196915602152900536938235169984888681788555556001360243558554612595647007026535201739856802072825430554523539985539938877008198271564226148646874963903991941491 * (5086014892888172496158720 : Int) := rfl
  have hBridge49 : ((q11EdgeS001G036082F00LogY * q11EdgeS001G036082F00LogP6) / ((1 : Rat) - (q11EdgeS001G036082F00LogY ^ 2))) = N3.frac (65746915711828908555580990201392348191986383687987953735572748058460209328358423698815354010985284489906860051554201010283475601838105069939) (39171967350098999635509980255970606886447149335994449978392401405716079923223093622703123612720723716769105428520814182023573700334013905263849751926851051192320) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge31 hBridge43).trans (N3.div hInt44 hInt47 hInt45 hInt46 hInt48)
  have hInt50 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (39171967350098999635509980255970606886447149335994449978392401405716079923223093622703123612720723716769105428520814182023573700334013905263849751926851051192320 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt52 : (19585983675049499817754990127985303443223574667997224989196200702858039961611546811351561806360361858384552714260407091011786850167006952631924875963425525596160 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt53 : (2 : Int) * (65746915711828908555580990201392348191986383687987953735572748058460209328358423698815354010985284489906860051554201010283475601838105069939 : Int) * (19585983675049499817754990127985303443223574667997224989196200702858039961611546811351561806360361858384552714260407091011786850167006952631924875963425525596160 : Int) = (65746915711828908555580990201392348191986383687987953735572748058460209328358423698815354010985284489906860051554201010283475601838105069939 : Int) * 1 * 39171967350098999635509980255970606886447149335994449978392401405716079923223093622703123612720723716769105428520814182023573700334013905263849751926851051192320 := rfl
  have hBridge54 : ((2 : Rat) * ((q11EdgeS001G036082F00LogY * q11EdgeS001G036082F00LogP6) / ((1 : Rat) - (q11EdgeS001G036082F00LogY ^ 2)))) = N3.frac (65746915711828908555580990201392348191986383687987953735572748058460209328358423698815354010985284489906860051554201010283475601838105069939) (19585983675049499817754990127985303443223574667997224989196200702858039961611546811351561806360361858384552714260407091011786850167006952631924875963425525596160) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge49).trans (N3.mul hInt50 hInt51 hInt52 hInt53)
  have hInt55 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge56 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt55
  have hBridge57 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge56, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge58 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge56, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hBridge60 : (q11EdgeS001G036082F00LogK : Rat) = (3 : Rat) := by simp only [q11EdgeS001G036082F00LogK, Int.cast_ofNat]
  have hBridge61 : (q11EdgeS001G036082F00LogK : Rat) = N3.frac (3) (1) := hBridge60.trans hBridge59
  have hInt62 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt63 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt64 : (0 : Int) * 1 ≤ (3 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3 rfl
  have hBridge65 : (0 : Rat) ≤ (q11EdgeS001G036082F00LogK : Rat) := by simpa only [hBridge1, hBridge61] using N3.le hInt62 hInt63 hInt64
  have hInt66 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt67 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt68 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : ((289106474889 : Int) * 1099511627776 - (1156425899555 : Int) * 274877906944) * (1099511627776 : Int) = (1 : Int) * 274877906944 * 1099511627776 := rfl
  have hBridge70 : (q11EdgeS001G036082F00LogUp - q11EdgeS001G036082F00LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt66 hInt67 hInt68 hInt69)
  have hInt71 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt72 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt73 : (1156425899555 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (1156425899555 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (1 : Int) * 1099511627776 * (1156425899555 : Int) = (1 : Int) * 1099511627776 * (1156425899555 : Int) := rfl
  have hBridge76 : ((q11EdgeS001G036082F00LogUp - q11EdgeS001G036082F00LogDown) / q11EdgeS001G036082F00LogDown) = N3.frac (1) (1156425899555) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge70 hBridge4).trans (N3.div hInt71 hInt74 hInt72 hInt73 hInt75)
  have hInt77 : (2965230685988812971727772270724980473808673001143560673436713724983221675788441692279072198346675561127672243597112118670399804895719625435 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt78 : (19585983675049499817754990127985303443223574667997224989196200702858039961611546811351561806360361858384552714260407091011786850167006952631924875963425525596160 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt79 : (502706914326270495322378079951622788376071749811928774722702484706689692348029701491356753029915954365203519666017115335969195820953178450886071816394588490301440 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt80 : ((149649324973936022410337458970228543215646305048824166098420822622956322072367862589699713623789875411882037624036564427241929155066334856 : Int) * 19585983675049499817754990127985303443223574667997224989196200702858039961611546811351561806360361858384552714260407091011786850167006952631924875963425525596160 - (65746915711828908555580990201392348191986383687987953735572748058460209328358423698815354010985284489906860051554201010283475601838105069939 : Int) * 2965230685988812971727772270724980473808673001143560673436713724983221675788441692279072198346675561127672243597112118670399804895719625435) * (502706914326270495322378079951622788376071749811928774722702484706689692348029701491356753029915954365203519666017115335969195820953178450886071816394588490301440 : Int) = (25370623184270017876472171959942585948776651627802050238193308970319933535992199042303951756723315042184421722838794040390733398802499322231955866956736944683043 : Int) * 2965230685988812971727772270724980473808673001143560673436713724983221675788441692279072198346675561127672243597112118670399804895719625435 * 19585983675049499817754990127985303443223574667997224989196200702858039961611546811351561806360361858384552714260407091011786850167006952631924875963425525596160 := rfl
  have hBridge81 : (((2 : Rat) * (q11EdgeS001G036082F00LogY * q11EdgeS001G036082F00LogH0)) - ((2 : Rat) * ((q11EdgeS001G036082F00LogY * q11EdgeS001G036082F00LogP6) / ((1 : Rat) - (q11EdgeS001G036082F00LogY ^ 2))))) = N3.frac (25370623184270017876472171959942585948776651627802050238193308970319933535992199042303951756723315042184421722838794040390733398802499322231955866956736944683043) (502706914326270495322378079951622788376071749811928774722702484706689692348029701491356753029915954365203519666017115335969195820953178450886071816394588490301440) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge26 hBridge54).trans (N3.sub hInt77 hInt78 hInt79 hInt80)
  have hInt82 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt83 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt84 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt85 : (3 : Int) * (693147180559945309417 : Int) * (1000000000000000000000 : Int) = (2079441541679835928251 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge86 : ((q11EdgeS001G036082F00LogK : Rat) * L2.lo) = N3.frac (2079441541679835928251) (1000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge61 hBridge57).trans (N3.mul hInt82 hInt83 hInt84 hInt85)
  have hInt87 : (502706914326270495322378079951622788376071749811928774722702484706689692348029701491356753029915954365203519666017115335969195820953178450886071816394588490301440 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (47941867287280129940259750361597327077490973454659345123548744650525063738635034703384089758864970623512603727914535077664298612685506672943694287909945344000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt90 : ((25370623184270017876472171959942585948776651627802050238193308970319933535992199042303951756723315042184421722838794040390733398802499322231955866956736944683043 : Int) * 1000000000000000000000 + (2079441541679835928251 : Int) * 502706914326270495322378079951622788376071749811928774722702484706689692348029701491356753029915954365203519666017115335969195820953178450886071816394588490301440) * (47941867287280129940259750361597327077490973454659345123548744650525063738635034703384089758864970623512603727914535077664298612685506672943694287909945344000000000000000000000 : Int) = (102111841595077813643614518240124582093898653992913947357195095509494131967055464581689569504003822664007108215727607720725281695340927389018075554661174006057929768993022935219 : Int) * 502706914326270495322378079951622788376071749811928774722702484706689692348029701491356753029915954365203519666017115335969195820953178450886071816394588490301440 * 1000000000000000000000 := rfl
  have hBridge91 : ((((2 : Rat) * (q11EdgeS001G036082F00LogY * q11EdgeS001G036082F00LogH0)) - ((2 : Rat) * ((q11EdgeS001G036082F00LogY * q11EdgeS001G036082F00LogP6) / ((1 : Rat) - (q11EdgeS001G036082F00LogY ^ 2))))) + ((q11EdgeS001G036082F00LogK : Rat) * L2.lo)) = N3.frac (102111841595077813643614518240124582093898653992913947357195095509494131967055464581689569504003822664007108215727607720725281695340927389018075554661174006057929768993022935219) (47941867287280129940259750361597327077490973454659345123548744650525063738635034703384089758864970623512603727914535077664298612685506672943694287909945344000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge81 hBridge86).trans (N3.add hInt87 hInt88 hInt89 hInt90)
  have hInt92 : (2965230685988812971727772270724980473808673001143560673436713724983221675788441692279072198346675561127672243597112118670399804895719625435 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (19585983675049499817754990127985303443223574667997224989196200702858039961611546811351561806360361858384552714260407091011786850167006952631924875963425525596160 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (301624148595762297193426847970973673025643049887157264833621490824013815408817820894814051817949572619122111799610269201581517492571907070531643089836753094180864 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt95 : ((149649324973936022410337458970228543215646305048824166098420822622956322072367862589699713623789875411882037624036564427241929155066334856 : Int) * 19585983675049499817754990127985303443223574667997224989196200702858039961611546811351561806360361858384552714260407091011786850167006952631924875963425525596160 + (65746915711828908555580990201392348191986383687987953735572748058460209328358423698815354010985284489906860051554201010283475601838105069939 : Int) * 2965230685988812971727772270724980473808673001143560673436713724983221675788441692279072198346675561127672243597112118670399804895719625435) * (301624148595762297193426847970973673025643049887157264833621490824013815408817820894814051817949572619122111799610269201581517492571907070531643089836753094180864 : Int) = (15222373910562010727908308179889881952777885474884114467229165999781989096650960065582945501347428475234165937241623186523571328869368984455904568710655802963947 : Int) * 2965230685988812971727772270724980473808673001143560673436713724983221675788441692279072198346675561127672243597112118670399804895719625435 * 19585983675049499817754990127985303443223574667997224989196200702858039961611546811351561806360361858384552714260407091011786850167006952631924875963425525596160 := rfl
  have hBridge96 : (((2 : Rat) * (q11EdgeS001G036082F00LogY * q11EdgeS001G036082F00LogH0)) + ((2 : Rat) * ((q11EdgeS001G036082F00LogY * q11EdgeS001G036082F00LogP6) / ((1 : Rat) - (q11EdgeS001G036082F00LogY ^ 2))))) = N3.frac (15222373910562010727908308179889881952777885474884114467229165999781989096650960065582945501347428475234165937241623186523571328869368984455904568710655802963947) (301624148595762297193426847970973673025643049887157264833621490824013815408817820894814051817949572619122111799610269201581517492571907070531643089836753094180864) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge26 hBridge54).trans (N3.add hInt92 hInt93 hInt94 hInt95)
  have hInt97 : (301624148595762297193426847970973673025643049887157264833621490824013815408817820894814051817949572619122111799610269201581517492571907070531643089836753094180864 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (1156425899555 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (1508120742978811485967134239854868365128215249435786324168107454120069077044089104474070259089747863095610558998051346007907587462859535352658215449183765470904320 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt100 : ((15222373910562010727908308179889881952777885474884114467229165999781989096650960065582945501347428475234165937241623186523571328869368984455904568710655802963947 : Int) * 1156425899555 + (1 : Int) * 301624148595762297193426847970973673025643049887157264833621490824013815408817820894814051817949572619122111799610269201581517492571907070531643089836753094180864) * (1508120742978811485967134239854868365128215249435786324168107454120069077044089104474070259089747863095610558998051346007907587462859535352658215449183765470904320 : Int) = (76111869554114175886854702846117580466501850987373848250495373801114353432005369313128645928050833081796101679077573972103966539999671870403365043272057359652759 : Int) * 301624148595762297193426847970973673025643049887157264833621490824013815408817820894814051817949572619122111799610269201581517492571907070531643089836753094180864 * 1156425899555 := rfl
  have hBridge101 : ((((2 : Rat) * (q11EdgeS001G036082F00LogY * q11EdgeS001G036082F00LogH0)) + ((2 : Rat) * ((q11EdgeS001G036082F00LogY * q11EdgeS001G036082F00LogP6) / ((1 : Rat) - (q11EdgeS001G036082F00LogY ^ 2))))) + ((q11EdgeS001G036082F00LogUp - q11EdgeS001G036082F00LogDown) / q11EdgeS001G036082F00LogDown)) = N3.frac (76111869554114175886854702846117580466501850987373848250495373801114353432005369313128645928050833081796101679077573972103966539999671870403365043272057359652759) (1508120742978811485967134239854868365128215249435786324168107454120069077044089104474070259089747863095610558998051346007907587462859535352658215449183765470904320) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge96 hBridge76).trans (N3.add hInt97 hInt98 hInt99 hInt100)
  have hInt102 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt105 : (3 : Int) * (693147180559945309418 : Int) * (500000000000000000000 : Int) = (1039720770839917964127 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge106 : ((q11EdgeS001G036082F00LogK : Rat) * L2.hi) = N3.frac (1039720770839917964127) (500000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge61 hBridge58).trans (N3.mul hInt102 hInt103 hInt104 hInt105)
  have hInt107 : (1508120742978811485967134239854868365128215249435786324168107454120069077044089104474070259089747863095610558998051346007907587462859535352658215449183765470904320 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (143825601861840389820779251084791981232472920363978035370646233951575191215905104110152269276594911870537811183743605232992895838056520018831082863729836032000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt110 : ((76111869554114175886854702846117580466501850987373848250495373801114353432005369313128645928050833081796101679077573972103966539999671870403365043272057359652759 : Int) * 500000000000000000000 + (1039720770839917964127 : Int) * 1508120742978811485967134239854868365128215249435786324168107454120069077044089104474070259089747863095610558998051346007907587462859535352658215449183765470904320) * (143825601861840389820779251084791981232472920363978035370646233951575191215905104110152269276594911870537811183743605232992895838056520018831082863729836032000000000000000000000 : Int) = (306335524785357811721512285379403349961169199857878147177872297926651142067065011923300615201561215007847077600505275272487219561557824733518767165081241700072059403409613782503 : Int) * 1508120742978811485967134239854868365128215249435786324168107454120069077044089104474070259089747863095610558998051346007907587462859535352658215449183765470904320 * 500000000000000000000 := rfl
  have hBridge111 : (((((2 : Rat) * (q11EdgeS001G036082F00LogY * q11EdgeS001G036082F00LogH0)) + ((2 : Rat) * ((q11EdgeS001G036082F00LogY * q11EdgeS001G036082F00LogP6) / ((1 : Rat) - (q11EdgeS001G036082F00LogY ^ 2))))) + ((q11EdgeS001G036082F00LogUp - q11EdgeS001G036082F00LogDown) / q11EdgeS001G036082F00LogDown)) + ((q11EdgeS001G036082F00LogK : Rat) * L2.hi)) = N3.frac (306335524785357811721512285379403349961169199857878147177872297926651142067065011923300615201561215007847077600505275272487219561557824733518767165081241700072059403409613782503) (143825601861840389820779251084791981232472920363978035370646233951575191215905104110152269276594911870537811183743605232992895838056520018831082863729836032000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge101 hBridge106).trans (N3.add hInt107 hInt108 hInt109 hInt110)
  have hInt112 : 0 < (47941867287280129940259750361597327077490973454659345123548744650525063738635034703384089758864970623512603727914535077664298612685506672943694287909945344000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt113 : (2341860330442 : Int) * 47941867287280129940259750361597327077490973454659345123548744650525063738635034703384089758864970623512603727914535077664298612685506672943694287909945344000000000000000000000 ≤ (102111841595077813643614518240124582093898653992913947357195095509494131967055464581689569504003822664007108215727607720725281695340927389018075554661174006057929768993022935219 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 12715903356383797342676718457286294923431952625968306274775525654356375384211591327023803391047340103510752723325205510597158648569913447449006709933883210206299889544089042944 rfl
  have hInt114 : (102111841595077813643614518240124582093898653992913947357195095509494131967055464581689569504003822664007108215727607720725281695340927389018075554661174006057929768993022935219 : Int) * 1099511627776 < ((2341860330442 : Int)+1) * 47941867287280129940259750361597327077490973454659345123548744650525063738635034703384089758864970623512603727914535077664298612685506672943694287909945344000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 35225963930896332597583031904311032154059020828691038848773218996168688354423443376360286367817630520001851004589329567067139964115593225494687577976062133793700110455910957055 rfl
  have hBridge115 : (rdn ((((2 : Rat) * (q11EdgeS001G036082F00LogY * q11EdgeS001G036082F00LogH0)) - ((2 : Rat) * ((q11EdgeS001G036082F00LogY * q11EdgeS001G036082F00LogP6) / ((1 : Rat) - (q11EdgeS001G036082F00LogY ^ 2))))) + ((q11EdgeS001G036082F00LogK : Rat) * L2.lo))) = N3.frac (2341860330442) 1099511627776 := root129_rdn_cert (2341860330442 : Int) hInt112 hBridge91 hInt113 hInt114
  have hInt116 : 0 < (143825601861840389820779251084791981232472920363978035370646233951575191215905104110152269276594911870537811183743605232992895838056520018831082863729836032000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt117 : ((2341860330444 : Int)-1) * 143825601861840389820779251084791981232472920363978035370646233951575191215905104110152269276594911870537811183743605232992895838056520018831082863729836032000000000000000000000 < (306335524785357811721512285379403349961169199857878147177872297926651142067065011923300615201561215007847077600505275272487219561557824733518767165081241700072059403409613782503 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 31069238703275200700607678476845642256243713905739477300464105407642549873597083717904970796119170928403114202497675102231520890528816069348419551791688963471894487357957603327 rfl
  have hInt118 : (306335524785357811721512285379403349961169199857878147177872297926651142067065011923300615201561215007847077600505275272487219561557824733518767165081241700072059403409613782503 : Int) * 1099511627776 ≤ (2341860330444 : Int) * 143825601861840389820779251084791981232472920363978035370646233951575191215905104110152269276594911870537811183743605232992895838056520018831082863729836032000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 112756363158565189120171572607946338976229206458238558070182128543932641342308020392247298480475740942134696981245930130761374947527703949482663311938147068528105512642042396672 rfl
  have hBridge119 : (rup (((((2 : Rat) * (q11EdgeS001G036082F00LogY * q11EdgeS001G036082F00LogH0)) + ((2 : Rat) * ((q11EdgeS001G036082F00LogY * q11EdgeS001G036082F00LogP6) / ((1 : Rat) - (q11EdgeS001G036082F00LogY ^ 2))))) + ((q11EdgeS001G036082F00LogUp - q11EdgeS001G036082F00LogDown) / q11EdgeS001G036082F00LogDown)) + ((q11EdgeS001G036082F00LogK : Rat) * L2.hi))) = N3.frac (2341860330444) 1099511627776 := root129_rup_cert (2341860330444 : Int) hInt116 hBridge111 hInt117 hInt118
  have hBridge120 : q11EdgeS001G036082F00LogPositive.lo = N3.frac (1170930165221) (549755813888) := rfl
  have hBridge121 : q11EdgeS001G036082F00LogPositive.hi = N3.frac (585465082611) (274877906944) := rfl
  have hInt122 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt123 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt124 : (2341860330442 : Int) * 549755813888 = (1170930165221 : Int) * 1099511627776 := rfl
  have hBridge125 : (rdn ((((2 : Rat) * (q11EdgeS001G036082F00LogY * q11EdgeS001G036082F00LogH0)) - ((2 : Rat) * ((q11EdgeS001G036082F00LogY * q11EdgeS001G036082F00LogP6) / ((1 : Rat) - (q11EdgeS001G036082F00LogY ^ 2))))) + ((q11EdgeS001G036082F00LogK : Rat) * L2.lo))) = q11EdgeS001G036082F00LogPositive.lo := by simpa only [hBridge115, hBridge120] using N3.eq hInt122 hInt123 hInt124
  have hInt126 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt127 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt128 : (2341860330444 : Int) * 274877906944 = (585465082611 : Int) * 1099511627776 := rfl
  have hBridge129 : (rup (((((2 : Rat) * (q11EdgeS001G036082F00LogY * q11EdgeS001G036082F00LogH0)) + ((2 : Rat) * ((q11EdgeS001G036082F00LogY * q11EdgeS001G036082F00LogP6) / ((1 : Rat) - (q11EdgeS001G036082F00LogY ^ 2))))) + ((q11EdgeS001G036082F00LogUp - q11EdgeS001G036082F00LogDown) / q11EdgeS001G036082F00LogDown)) + ((q11EdgeS001G036082F00LogK : Rat) * L2.hi))) = q11EdgeS001G036082F00LogPositive.hi := by simpa only [hBridge119, hBridge121] using N3.eq hInt126 hInt127 hInt128
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge65, abs_of_nonneg hBridge16]
  exact ⟨hBridge125, hBridge129⟩
def q11EdgeS001G036082F00LogValue : QI := ⟨((1170930165221 : Rat) / 549755813888), ((585465082611 : Rat) / 274877906944)⟩
theorem q11EdgeS001G036082F00LogValue_exact : logI q11EdgeS001G036082F00LogArgument = q11EdgeS001G036082F00LogValue := by
  refine q11LogI082_exact q11EdgeS001G036082F00LogArgument q11EdgeS001G036082F00LogK q11EdgeS001G036082F00LogPositive q11EdgeS001G036082F00LogValue q11EdgeS001G036082F00LogK_exact q11EdgeS001G036082F00LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G036082F00LogArgument = N3.frac (3231916123168050049432569844243098504361) (384106902005645968101847480134025000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (384106902005645968101847480134025000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 384106902005645968101847480134024999999 rfl
  have hInt7 : (0 : Int) * 384106902005645968101847480134025000000 < (3231916123168050049432569844243098504361 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 3231916123168050049432569844243098504360 rfl
  have hBridge8 : (0 : Rat) < q11EdgeS001G036082F00LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS001G036082F00LogPositive.lo = N3.frac (1170930165221) (549755813888) := rfl
  have hBridge10 : q11EdgeS001G036082F00LogPositive.hi = N3.frac (585465082611) (274877906944) := rfl
  have hBridge11 : q11EdgeS001G036082F00LogValue.lo = N3.frac (1170930165221) (549755813888) := rfl
  have hBridge12 : q11EdgeS001G036082F00LogValue.hi = N3.frac (585465082611) (274877906944) := rfl
  have hInt13 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1170930165221 : Int) * 549755813888 = (1170930165221 : Int) * 549755813888 := rfl
  have hBridge16 : q11EdgeS001G036082F00LogPositive.lo = q11EdgeS001G036082F00LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (585465082611 : Int) * 274877906944 = (585465082611 : Int) * 274877906944 := rfl
  have hBridge20 : q11EdgeS001G036082F00LogPositive.hi = q11EdgeS001G036082F00LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS001G036082F00AtanMagnitude : Rat := ((56789199915299091981 : Rat) / 2627336321875000000)
def q11EdgeS001G036082F00AtanReduced : Rat := ((2627336321875000000 : Rat) / 56789199915299091981)
def q11EdgeS001G036082F00AtanRatio : Rat := ((2627336321875000000 : Rat) / 56789199915299091981)
def q11EdgeS001G036082F00AtanDown : Rat := ((25434297721 : Rat) / 549755813888)
def q11EdgeS001G036082F00AtanUp : Rat := ((50868595443 : Rat) / 1099511627776)
def q11EdgeS001G036082F00AtanIndex : Nat := 0
theorem q11EdgeS001G036082F00AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS001G036082F00AtanArgument = q11EdgeS001G036082F00AtanMagnitude := by
  have hBridge1 : q11EdgeS001G036082F00AtanArgument = N3.frac (56789199915299091981) (2627336321875000000) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (2627336321875000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2627336321874999999 rfl
  have hInt5 : (0 : Int) * 2627336321875000000 ≤ (56789199915299091981 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 56789199915299091981 rfl
  have hBridge6 : (0 : Rat) ≤ q11EdgeS001G036082F00AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS001G036082F00AtanMagnitude = N3.frac (56789199915299091981) (2627336321875000000) := rfl
  have hInt8 : (2627336321875000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (2627336321875000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (56789199915299091981 : Int) * 2627336321875000000 = (56789199915299091981 : Int) * 2627336321875000000 := rfl
  have hBridge11 : q11EdgeS001G036082F00AtanArgument = q11EdgeS001G036082F00AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS001G036082F00AtanReduced_exact : q11AtanPArg082 q11EdgeS001G036082F00AtanMagnitude = q11EdgeS001G036082F00AtanReduced := by
  have hBridge1 : q11EdgeS001G036082F00AtanMagnitude = N3.frac (56789199915299091981) (2627336321875000000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (2627336321875000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2627336321874999999 rfl
  have hInt5 : (1 : Int) * 2627336321875000000 < (56789199915299091981 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 54161863593424091980 rfl
  have hBridge6 : (1 : Rat) < q11EdgeS001G036082F00AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (2627336321875000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (56789199915299091981 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (56789199915299091981 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) * 2627336321875000000 * (56789199915299091981 : Int) = (2627336321875000000 : Int) * 1 * (56789199915299091981 : Int) := rfl
  have hBridge12 : ((1 : Rat) / q11EdgeS001G036082F00AtanMagnitude) = N3.frac (2627336321875000000) (56789199915299091981) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS001G036082F00AtanReduced = N3.frac (2627336321875000000) (56789199915299091981) := rfl
  have hInt14 : (56789199915299091981 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (56789199915299091981 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (2627336321875000000 : Int) * 56789199915299091981 = (2627336321875000000 : Int) * 56789199915299091981 := rfl
  have hBridge17 : ((1 : Rat) / q11EdgeS001G036082F00AtanMagnitude) = q11EdgeS001G036082F00AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS001G036082F00AtanIndex_exact : atIdx q11EdgeS001G036082F00AtanReduced = q11EdgeS001G036082F00AtanIndex := by
  have hBridge1 : q11EdgeS001G036082F00AtanReduced = N3.frac (2627336321875000000) (56789199915299091981) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (56789199915299091981 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 56789199915299091980 rfl
  have hInt11 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt12 : (2627336321875000000 : Int) * 8 < (1 : Int) * 56789199915299091981 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 35770509340299091980 rfl
  have hBridge13 : q11EdgeS001G036082F00AtanReduced < ((1 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge9] using N3.lt hInt10 hInt11 hInt12
  simp only [atIdx, if_pos hBridge13, q11EdgeS001G036082F00AtanIndex]
theorem q11EdgeS001G036082F00AtanRatio_exact : (q11EdgeS001G036082F00AtanReduced - (q11EdgeS001G036082F00AtanIndex : Rat) / 4) / (1 + q11EdgeS001G036082F00AtanReduced * ((q11EdgeS001G036082F00AtanIndex : Rat) / 4)) = q11EdgeS001G036082F00AtanRatio := by
  have hBridge1 : q11EdgeS001G036082F00AtanReduced = N3.frac (2627336321875000000) (56789199915299091981) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge3 : (q11EdgeS001G036082F00AtanIndex : Rat) = (0 : Rat) := by simp only [q11EdgeS001G036082F00AtanIndex, Nat.cast_zero]
  have hBridge4 : (q11EdgeS001G036082F00AtanIndex : Rat) = N3.frac (0) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (0 : Int) * 1 * (1 : Int) = (0 : Int) * 1 * (4 : Int) := rfl
  have hBridge11 : ((q11EdgeS001G036082F00AtanIndex : Rat) / (4 : Rat)) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (56789199915299091981 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (56789199915299091981 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : ((2627336321875000000 : Int) * 1 - (0 : Int) * 56789199915299091981) * (56789199915299091981 : Int) = (2627336321875000000 : Int) * 56789199915299091981 * 1 := rfl
  have hBridge16 : (q11EdgeS001G036082F00AtanReduced - ((q11EdgeS001G036082F00AtanIndex : Rat) / (4 : Rat))) = N3.frac (2627336321875000000) (56789199915299091981) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (56789199915299091981 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (2627336321875000000 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 56789199915299091981 * 1 := rfl
  have hBridge22 : (q11EdgeS001G036082F00AtanReduced * ((q11EdgeS001G036082F00AtanIndex : Rat) / (4 : Rat))) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : ((1 : Int) * 1 + (0 : Int) * 1) * (1 : Int) = (1 : Int) * 1 * 1 := rfl
  have hBridge27 : ((1 : Rat) + (q11EdgeS001G036082F00AtanReduced * ((q11EdgeS001G036082F00AtanIndex : Rat) / (4 : Rat)))) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (56789199915299091981 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (56789199915299091981 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (2627336321875000000 : Int) * 1 * (56789199915299091981 : Int) = (2627336321875000000 : Int) * 56789199915299091981 * (1 : Int) := rfl
  have hBridge33 : ((q11EdgeS001G036082F00AtanReduced - ((q11EdgeS001G036082F00AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS001G036082F00AtanReduced * ((q11EdgeS001G036082F00AtanIndex : Rat) / (4 : Rat))))) = N3.frac (2627336321875000000) (56789199915299091981) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS001G036082F00AtanRatio = N3.frac (2627336321875000000) (56789199915299091981) := rfl
  have hInt35 : (56789199915299091981 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (56789199915299091981 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (2627336321875000000 : Int) * 56789199915299091981 = (2627336321875000000 : Int) * 56789199915299091981 := rfl
  have hBridge38 : ((q11EdgeS001G036082F00AtanReduced - ((q11EdgeS001G036082F00AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS001G036082F00AtanReduced * ((q11EdgeS001G036082F00AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS001G036082F00AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS001G036082F00AtanDown_exact : rdn q11EdgeS001G036082F00AtanRatio = q11EdgeS001G036082F00AtanDown := by
  have hBridge1 : q11EdgeS001G036082F00AtanRatio = N3.frac (2627336321875000000) (56789199915299091981) := rfl
  have hInt2 : 0 < (56789199915299091981 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : (50868595442 : Int) * 56789199915299091981 ≤ (2627336321875000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 13579749988564649398 rfl
  have hInt4 : (2627336321875000000 : Int) * 1099511627776 < ((50868595442 : Int)+1) * 56789199915299091981 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 43209449926734442582 rfl
  have hBridge5 : (rdn q11EdgeS001G036082F00AtanRatio) = N3.frac (50868595442) 1099511627776 := root129_rdn_cert (50868595442 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS001G036082F00AtanDown = N3.frac (25434297721) (549755813888) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (50868595442 : Int) * 549755813888 = (25434297721 : Int) * 1099511627776 := rfl
  have hBridge10 : (rdn q11EdgeS001G036082F00AtanRatio) = q11EdgeS001G036082F00AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS001G036082F00AtanUp_exact : rup q11EdgeS001G036082F00AtanRatio = q11EdgeS001G036082F00AtanUp := by
  have hBridge1 : q11EdgeS001G036082F00AtanRatio = N3.frac (2627336321875000000) (56789199915299091981) := rfl
  have hInt2 : 0 < (56789199915299091981 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : ((50868595443 : Int)-1) * 56789199915299091981 < (2627336321875000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 13579749988564649397 rfl
  have hInt4 : (2627336321875000000 : Int) * 1099511627776 ≤ (50868595443 : Int) * 56789199915299091981 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 43209449926734442583 rfl
  have hBridge5 : (rup q11EdgeS001G036082F00AtanRatio) = N3.frac (50868595443) 1099511627776 := root129_rup_cert (50868595443 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS001G036082F00AtanUp = N3.frac (50868595443) (1099511627776) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (50868595443 : Int) * 1099511627776 = (50868595443 : Int) * 1099511627776 := rfl
  have hBridge10 : (rup q11EdgeS001G036082F00AtanRatio) = q11EdgeS001G036082F00AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS001G036082F00AtanH0 : Rat := ((1247366099538194648045887387718571580408551904034493185627217903907139940258574653649927354815327231582282611791879385251 : Rat) / (495 * 2 ^ 390))
def q11EdgeS001G036082F00AtanH1 : Rat := ((1374945046381483068501954590549063923942320339371139278242991477182441375728102067839647280626669 : Rat) / (495 * 2 ^ 312))
def q11EdgeS001G036082F00AtanH2 : Rat := ((2728919943834809610802584625438949675605151666404319386364710090876736131 : Rat) / (495 * 2 ^ 234))
def q11EdgeS001G036082F00AtanH3 : Rat := ((9028013122351658460318095530675409520438850062559 : Rat) / (693 * 2 ^ 156))
def q11EdgeS001G036082F00AtanH4 : Rat := ((3318723872435186038297415 : Rat) / (99 * 2 ^ 78))
def q11EdgeS001G036082F00AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS001G036082F00AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS001G036082F00AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS001G036082F00AtanP1 : Rat := ((646903500560465793841 : Rat) / (1 * 2 ^ 78))
def q11EdgeS001G036082F00AtanP2 : Rat := ((418484139037384567646164593065822313533281 : Rat) / (1 * 2 ^ 156))
def q11EdgeS001G036082F00AtanP3 : Rat := ((270718854472316752851745796112566388454359672303381533238322321 : Rat) / (1 * 2 ^ 234))
def q11EdgeS001G036082F00AtanP4 : Rat := ((175128974625861018207982498660962698874448914972797646422088395598139547082294624961 : Rat) / (1 * 2 ^ 312))
def q11EdgeS001G036082F00AtanP5 : Rat := ((113291546735034482980551147860595549626378242209063050583841604244433272491936512196632715834614238665201 : Rat) / (1 * 2 ^ 390))
def q11EdgeS001G036082F00AtanP6 : Rat := ((73288698166803416337134822670240375987120230733270411616796873361632662741746700590141057667575905909712695242993714686827041 : Rat) / (1 * 2 ^ 468))
theorem q11EdgeS001G036082F00AtanH6_exact : hsum (-q11EdgeS001G036082F00AtanDown ^ 2) 6 0 = q11EdgeS001G036082F00AtanH6 := by
  have hBridge1 : q11EdgeS001G036082F00AtanDown = N3.frac (25434297721) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (25434297721 : Int) * (25434297721 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (646903500560465793841 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS001G036082F00AtanDown * q11EdgeS001G036082F00AtanDown) = N3.frac (646903500560465793841) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G036082F00AtanDown ^ 2) = (q11EdgeS001G036082F00AtanDown * q11EdgeS001G036082F00AtanDown) := pow_two q11EdgeS001G036082F00AtanDown
  have hBridge8 : (q11EdgeS001G036082F00AtanDown ^ 2) = N3.frac (646903500560465793841) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G036082F00AtanDown ^ 2)) = N3.frac (-646903500560465793841) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (646903500560465793841) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G036082F00AtanH6 = N3.frac (0) (1) := rfl
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge15 : (0 : Rat) = q11EdgeS001G036082F00AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS001G036082F00AtanH5_exact : hsum (-q11EdgeS001G036082F00AtanDown ^ 2) 5 1 = q11EdgeS001G036082F00AtanH5 := by
  have hBridge1 : q11EdgeS001G036082F00AtanDown = N3.frac (25434297721) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (25434297721 : Int) * (25434297721 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (646903500560465793841 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS001G036082F00AtanDown * q11EdgeS001G036082F00AtanDown) = N3.frac (646903500560465793841) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G036082F00AtanDown ^ 2) = (q11EdgeS001G036082F00AtanDown * q11EdgeS001G036082F00AtanDown) := pow_two q11EdgeS001G036082F00AtanDown
  have hBridge8 : (q11EdgeS001G036082F00AtanDown ^ 2) = N3.frac (646903500560465793841) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G036082F00AtanDown ^ 2)) = N3.frac (-646903500560465793841) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (646903500560465793841) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G036082F00AtanH5 = N3.frac (1) (11) := rfl
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G036082F00AtanH6 = N3.frac (0) (1) := rfl
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (-646903500560465793841 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS001G036082F00AtanDown ^ 2)) * q11EdgeS001G036082F00AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS001G036082F00AtanDown ^ 2)) * q11EdgeS001G036082F00AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS001G036082F00AtanDown ^ 2)) * q11EdgeS001G036082F00AtanH6)) = q11EdgeS001G036082F00AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G036082F00AtanDown ^ 2) 5 0 q11EdgeS001G036082F00AtanH6 q11EdgeS001G036082F00AtanH5 q11EdgeS001G036082F00AtanH6_exact hBridge33
private theorem root158SharedFracBridge_d0a50abb92c18e1d : q11EdgeS001G036082F00AtanH4 = N3.frac (3318723872435186038297415) (((99 * 2 ^ 78 : Nat) : Int)) := by simp only [q11EdgeS001G036082F00AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G036082F00AtanH4_exact : hsum (-q11EdgeS001G036082F00AtanDown ^ 2) 4 2 = q11EdgeS001G036082F00AtanH4 := by
  have hBridge1 : q11EdgeS001G036082F00AtanDown = N3.frac (25434297721) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (25434297721 : Int) * (25434297721 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (646903500560465793841 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS001G036082F00AtanDown * q11EdgeS001G036082F00AtanDown) = N3.frac (646903500560465793841) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G036082F00AtanDown ^ 2) = (q11EdgeS001G036082F00AtanDown * q11EdgeS001G036082F00AtanDown) := pow_two q11EdgeS001G036082F00AtanDown
  have hBridge8 : (q11EdgeS001G036082F00AtanDown ^ 2) = N3.frac (646903500560465793841) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G036082F00AtanDown ^ 2)) = N3.frac (-646903500560465793841) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (646903500560465793841) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G036082F00AtanH4 = N3.frac (3318723872435186038297415) (((99 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_d0a50abb92c18e1d
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G036082F00AtanH5 = N3.frac (1) (11) := rfl
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (((11 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-646903500560465793841 : Int) * (1 : Int) * (((11 * 2 ^ 78 : Nat) : Int) : Int) = (-646903500560465793841 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS001G036082F00AtanDown ^ 2)) * q11EdgeS001G036082F00AtanH5) = N3.frac (-646903500560465793841) (((11 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 78 : Nat) : Int) + (-646903500560465793841 : Int) * 9) * (((99 * 2 ^ 78 : Nat) : Int) : Int) = (3318723872435186038297415 : Int) * 9 * ((11 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS001G036082F00AtanDown ^ 2)) * q11EdgeS001G036082F00AtanH5)) = N3.frac (3318723872435186038297415) (((99 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (3318723872435186038297415 : Int) * ((99 * 2 ^ 78 : Nat) : Int) = (3318723872435186038297415 : Int) * ((99 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS001G036082F00AtanDown ^ 2)) * q11EdgeS001G036082F00AtanH5)) = q11EdgeS001G036082F00AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G036082F00AtanDown ^ 2) 4 1 q11EdgeS001G036082F00AtanH5 q11EdgeS001G036082F00AtanH4 q11EdgeS001G036082F00AtanH5_exact hBridge33
private theorem root158SharedFracBridge_f8e2830016217591 : q11EdgeS001G036082F00AtanH3 = N3.frac (9028013122351658460318095530675409520438850062559) (((693 * 2 ^ 156 : Nat) : Int)) := by simp only [q11EdgeS001G036082F00AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G036082F00AtanH3_exact : hsum (-q11EdgeS001G036082F00AtanDown ^ 2) 3 3 = q11EdgeS001G036082F00AtanH3 := by
  have hBridge1 : q11EdgeS001G036082F00AtanDown = N3.frac (25434297721) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (25434297721 : Int) * (25434297721 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (646903500560465793841 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS001G036082F00AtanDown * q11EdgeS001G036082F00AtanDown) = N3.frac (646903500560465793841) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G036082F00AtanDown ^ 2) = (q11EdgeS001G036082F00AtanDown * q11EdgeS001G036082F00AtanDown) := pow_two q11EdgeS001G036082F00AtanDown
  have hBridge8 : (q11EdgeS001G036082F00AtanDown ^ 2) = N3.frac (646903500560465793841) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G036082F00AtanDown ^ 2)) = N3.frac (-646903500560465793841) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (646903500560465793841) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G036082F00AtanH3 = N3.frac (9028013122351658460318095530675409520438850062559) (((693 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_f8e2830016217591
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G036082F00AtanH4 = N3.frac (3318723872435186038297415) (((99 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_d0a50abb92c18e1d
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((99 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt23 : (-646903500560465793841 : Int) * (3318723872435186038297415 : Int) * (((99 * 2 ^ 156 : Nat) : Int) : Int) = (-2146894090471906581029195965227380526033221015 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((99 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS001G036082F00AtanDown ^ 2)) * q11EdgeS001G036082F00AtanH4) = N3.frac (-2146894090471906581029195965227380526033221015) (((99 * 2 ^ 156 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((99 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt27 : (((693 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt28 : ((1 : Int) * ((99 * 2 ^ 156 : Nat) : Int) + (-2146894090471906581029195965227380526033221015 : Int) * 7) * (((693 * 2 ^ 156 : Nat) : Int) : Int) = (9028013122351658460318095530675409520438850062559 : Int) * 7 * ((99 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS001G036082F00AtanDown ^ 2)) * q11EdgeS001G036082F00AtanH4)) = N3.frac (9028013122351658460318095530675409520438850062559) (((693 * 2 ^ 156 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((693 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt31 : (((693 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt32 : (9028013122351658460318095530675409520438850062559 : Int) * ((693 * 2 ^ 156 : Nat) : Int) = (9028013122351658460318095530675409520438850062559 : Int) * ((693 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS001G036082F00AtanDown ^ 2)) * q11EdgeS001G036082F00AtanH4)) = q11EdgeS001G036082F00AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G036082F00AtanDown ^ 2) 3 2 q11EdgeS001G036082F00AtanH4 q11EdgeS001G036082F00AtanH3 q11EdgeS001G036082F00AtanH4_exact hBridge33
private theorem root158SharedFracBridge_e814bdebd8bb1186 : q11EdgeS001G036082F00AtanH2 = N3.frac (2728919943834809610802584625438949675605151666404319386364710090876736131) (((495 * 2 ^ 234 : Nat) : Int)) := by simp only [q11EdgeS001G036082F00AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G036082F00AtanH2_exact : hsum (-q11EdgeS001G036082F00AtanDown ^ 2) 2 4 = q11EdgeS001G036082F00AtanH2 := by
  have hBridge1 : q11EdgeS001G036082F00AtanDown = N3.frac (25434297721) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (25434297721 : Int) * (25434297721 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (646903500560465793841 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS001G036082F00AtanDown * q11EdgeS001G036082F00AtanDown) = N3.frac (646903500560465793841) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G036082F00AtanDown ^ 2) = (q11EdgeS001G036082F00AtanDown * q11EdgeS001G036082F00AtanDown) := pow_two q11EdgeS001G036082F00AtanDown
  have hBridge8 : (q11EdgeS001G036082F00AtanDown ^ 2) = N3.frac (646903500560465793841) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G036082F00AtanDown ^ 2)) = N3.frac (-646903500560465793841) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (646903500560465793841) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G036082F00AtanH2 = N3.frac (2728919943834809610802584625438949675605151666404319386364710090876736131) (((495 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_e814bdebd8bb1186
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G036082F00AtanH3 = N3.frac (9028013122351658460318095530675409520438850062559) (((693 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_f8e2830016217591
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((693 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt22 : (((99 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt23 : (-646903500560465793841 : Int) * (9028013122351658460318095530675409520438850062559 : Int) * (((99 * 2 ^ 234 : Nat) : Int) : Int) = (-834321898850729804315739204550480713097497315030737895929900349557017 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((693 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS001G036082F00AtanDown ^ 2)) * q11EdgeS001G036082F00AtanH3) = N3.frac (-834321898850729804315739204550480713097497315030737895929900349557017) (((99 * 2 ^ 234 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((99 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt27 : (((495 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt28 : ((1 : Int) * ((99 * 2 ^ 234 : Nat) : Int) + (-834321898850729804315739204550480713097497315030737895929900349557017 : Int) * 5) * (((495 * 2 ^ 234 : Nat) : Int) : Int) = (2728919943834809610802584625438949675605151666404319386364710090876736131 : Int) * 5 * ((99 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS001G036082F00AtanDown ^ 2)) * q11EdgeS001G036082F00AtanH3)) = N3.frac (2728919943834809610802584625438949675605151666404319386364710090876736131) (((495 * 2 ^ 234 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((495 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt31 : (((495 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt32 : (2728919943834809610802584625438949675605151666404319386364710090876736131 : Int) * ((495 * 2 ^ 234 : Nat) : Int) = (2728919943834809610802584625438949675605151666404319386364710090876736131 : Int) * ((495 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS001G036082F00AtanDown ^ 2)) * q11EdgeS001G036082F00AtanH3)) = q11EdgeS001G036082F00AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G036082F00AtanDown ^ 2) 2 3 q11EdgeS001G036082F00AtanH3 q11EdgeS001G036082F00AtanH2 q11EdgeS001G036082F00AtanH3_exact hBridge33
private theorem root158SharedFracBridge_de13a9db7d56c861 : q11EdgeS001G036082F00AtanH1 = N3.frac (1374945046381483068501954590549063923942320339371139278242991477182441375728102067839647280626669) (((495 * 2 ^ 312 : Nat) : Int)) := by simp only [q11EdgeS001G036082F00AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G036082F00AtanH1_exact : hsum (-q11EdgeS001G036082F00AtanDown ^ 2) 1 5 = q11EdgeS001G036082F00AtanH1 := by
  have hBridge1 : q11EdgeS001G036082F00AtanDown = N3.frac (25434297721) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (25434297721 : Int) * (25434297721 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (646903500560465793841 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS001G036082F00AtanDown * q11EdgeS001G036082F00AtanDown) = N3.frac (646903500560465793841) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G036082F00AtanDown ^ 2) = (q11EdgeS001G036082F00AtanDown * q11EdgeS001G036082F00AtanDown) := pow_two q11EdgeS001G036082F00AtanDown
  have hBridge8 : (q11EdgeS001G036082F00AtanDown ^ 2) = N3.frac (646903500560465793841) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G036082F00AtanDown ^ 2)) = N3.frac (-646903500560465793841) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (646903500560465793841) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G036082F00AtanH1 = N3.frac (1374945046381483068501954590549063923942320339371139278242991477182441375728102067839647280626669) (((495 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_de13a9db7d56c861
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G036082F00AtanH2 = N3.frac (2728919943834809610802584625438949675605151666404319386364710090876736131) (((495 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_e814bdebd8bb1186
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((495 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt22 : (((495 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt23 : (-646903500560465793841 : Int) * (2728919943834809610802584625438949675605151666404319386364710090876736131 : Int) * (((495 * 2 ^ 312 : Nat) : Int) : Int) = (-1765347864416008041711743505530212422704059804047077386937684109223681903951411667340001969171 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((495 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS001G036082F00AtanDown ^ 2)) * q11EdgeS001G036082F00AtanH2) = N3.frac (-1765347864416008041711743505530212422704059804047077386937684109223681903951411667340001969171) (((495 * 2 ^ 312 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((495 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt27 : (((495 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt28 : ((1 : Int) * ((495 * 2 ^ 312 : Nat) : Int) + (-1765347864416008041711743505530212422704059804047077386937684109223681903951411667340001969171 : Int) * 3) * (((495 * 2 ^ 312 : Nat) : Int) : Int) = (1374945046381483068501954590549063923942320339371139278242991477182441375728102067839647280626669 : Int) * 3 * ((495 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS001G036082F00AtanDown ^ 2)) * q11EdgeS001G036082F00AtanH2)) = N3.frac (1374945046381483068501954590549063923942320339371139278242991477182441375728102067839647280626669) (((495 * 2 ^ 312 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((495 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt31 : (((495 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt32 : (1374945046381483068501954590549063923942320339371139278242991477182441375728102067839647280626669 : Int) * ((495 * 2 ^ 312 : Nat) : Int) = (1374945046381483068501954590549063923942320339371139278242991477182441375728102067839647280626669 : Int) * ((495 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS001G036082F00AtanDown ^ 2)) * q11EdgeS001G036082F00AtanH2)) = q11EdgeS001G036082F00AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G036082F00AtanDown ^ 2) 1 4 q11EdgeS001G036082F00AtanH2 q11EdgeS001G036082F00AtanH1 q11EdgeS001G036082F00AtanH2_exact hBridge33
private theorem root158SharedFracBridge_c311d8183a73350e : q11EdgeS001G036082F00AtanH0 = N3.frac (1247366099538194648045887387718571580408551904034493185627217903907139940258574653649927354815327231582282611791879385251) (((495 * 2 ^ 390 : Nat) : Int)) := by simp only [q11EdgeS001G036082F00AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G036082F00AtanH0_exact : hsum (-q11EdgeS001G036082F00AtanDown ^ 2) 0 6 = q11EdgeS001G036082F00AtanH0 := by
  have hBridge1 : q11EdgeS001G036082F00AtanDown = N3.frac (25434297721) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (25434297721 : Int) * (25434297721 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (646903500560465793841 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS001G036082F00AtanDown * q11EdgeS001G036082F00AtanDown) = N3.frac (646903500560465793841) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G036082F00AtanDown ^ 2) = (q11EdgeS001G036082F00AtanDown * q11EdgeS001G036082F00AtanDown) := pow_two q11EdgeS001G036082F00AtanDown
  have hBridge8 : (q11EdgeS001G036082F00AtanDown ^ 2) = N3.frac (646903500560465793841) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G036082F00AtanDown ^ 2)) = N3.frac (-646903500560465793841) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (646903500560465793841) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G036082F00AtanH0 = N3.frac (1247366099538194648045887387718571580408551904034493185627217903907139940258574653649927354815327231582282611791879385251) (((495 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_c311d8183a73350e
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G036082F00AtanH1 = N3.frac (1374945046381483068501954590549063923942320339371139278242991477182441375728102067839647280626669) (((495 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_de13a9db7d56c861
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((495 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt22 : (((495 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt23 : (-646903500560465793841 : Int) * (1374945046381483068501954590549063923942320339371139278242991477182441375728102067839647280626669 : Int) * (((495 * 2 ^ 390 : Nat) : Int) : Int) = (-889456763582453399112602653978104936374236053852164813384031139364525462456978519676600139426895918471362941040545629 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((495 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS001G036082F00AtanDown ^ 2)) * q11EdgeS001G036082F00AtanH1) = N3.frac (-889456763582453399112602653978104936374236053852164813384031139364525462456978519676600139426895918471362941040545629) (((495 * 2 ^ 390 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((495 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt27 : (((495 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt28 : ((1 : Int) * ((495 * 2 ^ 390 : Nat) : Int) + (-889456763582453399112602653978104936374236053852164813384031139364525462456978519676600139426895918471362941040545629 : Int) * 1) * (((495 * 2 ^ 390 : Nat) : Int) : Int) = (1247366099538194648045887387718571580408551904034493185627217903907139940258574653649927354815327231582282611791879385251 : Int) * 1 * ((495 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS001G036082F00AtanDown ^ 2)) * q11EdgeS001G036082F00AtanH1)) = N3.frac (1247366099538194648045887387718571580408551904034493185627217903907139940258574653649927354815327231582282611791879385251) (((495 * 2 ^ 390 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((495 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt31 : (((495 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt32 : (1247366099538194648045887387718571580408551904034493185627217903907139940258574653649927354815327231582282611791879385251 : Int) * ((495 * 2 ^ 390 : Nat) : Int) = (1247366099538194648045887387718571580408551904034493185627217903907139940258574653649927354815327231582282611791879385251 : Int) * ((495 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS001G036082F00AtanDown ^ 2)) * q11EdgeS001G036082F00AtanH1)) = q11EdgeS001G036082F00AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G036082F00AtanDown ^ 2) 0 5 q11EdgeS001G036082F00AtanH1 q11EdgeS001G036082F00AtanH0 q11EdgeS001G036082F00AtanH1_exact hBridge33
theorem q11EdgeS001G036082F00AtanP0_exact : (q11EdgeS001G036082F00AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS001G036082F00AtanP0 := by
  have hBridge1 : q11EdgeS001G036082F00AtanP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS001G036082F00AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_ac00a239ac3be5d4 : q11EdgeS001G036082F00AtanP1 = N3.frac (646903500560465793841) (((1 * 2 ^ 78 : Nat) : Int)) := by simp only [q11EdgeS001G036082F00AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G036082F00AtanP1_exact : (q11EdgeS001G036082F00AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS001G036082F00AtanP1 := by
  have hBridge1 : q11EdgeS001G036082F00AtanP1 = N3.frac (646903500560465793841) (((1 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_ac00a239ac3be5d4
  have hBridge2 : q11EdgeS001G036082F00AtanP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS001G036082F00AtanDown = N3.frac (25434297721) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (25434297721 : Int) * (25434297721 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (646903500560465793841 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS001G036082F00AtanDown * q11EdgeS001G036082F00AtanDown) = N3.frac (646903500560465793841) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G036082F00AtanDown ^ 2) = (q11EdgeS001G036082F00AtanDown * q11EdgeS001G036082F00AtanDown) := pow_two q11EdgeS001G036082F00AtanDown
  have hBridge10 : (q11EdgeS001G036082F00AtanDown ^ 2) = N3.frac (646903500560465793841) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (646903500560465793841 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (646903500560465793841 : Int) * 1 * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G036082F00AtanP0 * (q11EdgeS001G036082F00AtanDown ^ 2)) = N3.frac (646903500560465793841) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (646903500560465793841 : Int) * ((1 * 2 ^ 78 : Nat) : Int) = (646903500560465793841 : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G036082F00AtanP0 * (q11EdgeS001G036082F00AtanDown ^ 2)) = q11EdgeS001G036082F00AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G036082F00AtanDown ^ 2) 0 q11EdgeS001G036082F00AtanP0 q11EdgeS001G036082F00AtanP1 q11EdgeS001G036082F00AtanP0_exact hBridge19
private theorem root158SharedFracBridge_28e6dc37e4f70d6e : q11EdgeS001G036082F00AtanP2 = N3.frac (418484139037384567646164593065822313533281) (((1 * 2 ^ 156 : Nat) : Int)) := by simp only [q11EdgeS001G036082F00AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G036082F00AtanP2_exact : (q11EdgeS001G036082F00AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS001G036082F00AtanP2 := by
  have hBridge1 : q11EdgeS001G036082F00AtanP2 = N3.frac (418484139037384567646164593065822313533281) (((1 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_28e6dc37e4f70d6e
  have hBridge2 : q11EdgeS001G036082F00AtanP1 = N3.frac (646903500560465793841) (((1 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_ac00a239ac3be5d4
  have hBridge3 : q11EdgeS001G036082F00AtanDown = N3.frac (25434297721) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (25434297721 : Int) * (25434297721 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (646903500560465793841 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS001G036082F00AtanDown * q11EdgeS001G036082F00AtanDown) = N3.frac (646903500560465793841) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G036082F00AtanDown ^ 2) = (q11EdgeS001G036082F00AtanDown * q11EdgeS001G036082F00AtanDown) := pow_two q11EdgeS001G036082F00AtanDown
  have hBridge10 : (q11EdgeS001G036082F00AtanDown ^ 2) = N3.frac (646903500560465793841) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (646903500560465793841 : Int) * (646903500560465793841 : Int) * (((1 * 2 ^ 156 : Nat) : Int) : Int) = (418484139037384567646164593065822313533281 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G036082F00AtanP1 * (q11EdgeS001G036082F00AtanDown ^ 2)) = N3.frac (418484139037384567646164593065822313533281) (((1 * 2 ^ 156 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (418484139037384567646164593065822313533281 : Int) * ((1 * 2 ^ 156 : Nat) : Int) = (418484139037384567646164593065822313533281 : Int) * ((1 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G036082F00AtanP1 * (q11EdgeS001G036082F00AtanDown ^ 2)) = q11EdgeS001G036082F00AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G036082F00AtanDown ^ 2) 1 q11EdgeS001G036082F00AtanP1 q11EdgeS001G036082F00AtanP2 q11EdgeS001G036082F00AtanP1_exact hBridge19
private theorem root158SharedFracBridge_ece80254e7508dda : q11EdgeS001G036082F00AtanP3 = N3.frac (270718854472316752851745796112566388454359672303381533238322321) (((1 * 2 ^ 234 : Nat) : Int)) := by simp only [q11EdgeS001G036082F00AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G036082F00AtanP3_exact : (q11EdgeS001G036082F00AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS001G036082F00AtanP3 := by
  have hBridge1 : q11EdgeS001G036082F00AtanP3 = N3.frac (270718854472316752851745796112566388454359672303381533238322321) (((1 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_ece80254e7508dda
  have hBridge2 : q11EdgeS001G036082F00AtanP2 = N3.frac (418484139037384567646164593065822313533281) (((1 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_28e6dc37e4f70d6e
  have hBridge3 : q11EdgeS001G036082F00AtanDown = N3.frac (25434297721) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (25434297721 : Int) * (25434297721 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (646903500560465793841 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS001G036082F00AtanDown * q11EdgeS001G036082F00AtanDown) = N3.frac (646903500560465793841) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G036082F00AtanDown ^ 2) = (q11EdgeS001G036082F00AtanDown * q11EdgeS001G036082F00AtanDown) := pow_two q11EdgeS001G036082F00AtanDown
  have hBridge10 : (q11EdgeS001G036082F00AtanDown ^ 2) = N3.frac (646903500560465793841) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (418484139037384567646164593065822313533281 : Int) * (646903500560465793841 : Int) * (((1 * 2 ^ 234 : Nat) : Int) : Int) = (270718854472316752851745796112566388454359672303381533238322321 : Int) * ((1 * 2 ^ 156 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G036082F00AtanP2 * (q11EdgeS001G036082F00AtanDown ^ 2)) = N3.frac (270718854472316752851745796112566388454359672303381533238322321) (((1 * 2 ^ 234 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (270718854472316752851745796112566388454359672303381533238322321 : Int) * ((1 * 2 ^ 234 : Nat) : Int) = (270718854472316752851745796112566388454359672303381533238322321 : Int) * ((1 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G036082F00AtanP2 * (q11EdgeS001G036082F00AtanDown ^ 2)) = q11EdgeS001G036082F00AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G036082F00AtanDown ^ 2) 2 q11EdgeS001G036082F00AtanP2 q11EdgeS001G036082F00AtanP3 q11EdgeS001G036082F00AtanP2_exact hBridge19
private theorem root158SharedFracBridge_3f2db7ed83fa6266 : q11EdgeS001G036082F00AtanP4 = N3.frac (175128974625861018207982498660962698874448914972797646422088395598139547082294624961) (((1 * 2 ^ 312 : Nat) : Int)) := by simp only [q11EdgeS001G036082F00AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G036082F00AtanP4_exact : (q11EdgeS001G036082F00AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS001G036082F00AtanP4 := by
  have hBridge1 : q11EdgeS001G036082F00AtanP4 = N3.frac (175128974625861018207982498660962698874448914972797646422088395598139547082294624961) (((1 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_3f2db7ed83fa6266
  have hBridge2 : q11EdgeS001G036082F00AtanP3 = N3.frac (270718854472316752851745796112566388454359672303381533238322321) (((1 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_ece80254e7508dda
  have hBridge3 : q11EdgeS001G036082F00AtanDown = N3.frac (25434297721) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (25434297721 : Int) * (25434297721 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (646903500560465793841 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS001G036082F00AtanDown * q11EdgeS001G036082F00AtanDown) = N3.frac (646903500560465793841) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G036082F00AtanDown ^ 2) = (q11EdgeS001G036082F00AtanDown * q11EdgeS001G036082F00AtanDown) := pow_two q11EdgeS001G036082F00AtanDown
  have hBridge10 : (q11EdgeS001G036082F00AtanDown ^ 2) = N3.frac (646903500560465793841) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (270718854472316752851745796112566388454359672303381533238322321 : Int) * (646903500560465793841 : Int) * (((1 * 2 ^ 312 : Nat) : Int) : Int) = (175128974625861018207982498660962698874448914972797646422088395598139547082294624961 : Int) * ((1 * 2 ^ 234 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G036082F00AtanP3 * (q11EdgeS001G036082F00AtanDown ^ 2)) = N3.frac (175128974625861018207982498660962698874448914972797646422088395598139547082294624961) (((1 * 2 ^ 312 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (175128974625861018207982498660962698874448914972797646422088395598139547082294624961 : Int) * ((1 * 2 ^ 312 : Nat) : Int) = (175128974625861018207982498660962698874448914972797646422088395598139547082294624961 : Int) * ((1 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G036082F00AtanP3 * (q11EdgeS001G036082F00AtanDown ^ 2)) = q11EdgeS001G036082F00AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G036082F00AtanDown ^ 2) 3 q11EdgeS001G036082F00AtanP3 q11EdgeS001G036082F00AtanP4 q11EdgeS001G036082F00AtanP3_exact hBridge19
private theorem root158SharedFracBridge_0b89194ea4d0d62a : q11EdgeS001G036082F00AtanP5 = N3.frac (113291546735034482980551147860595549626378242209063050583841604244433272491936512196632715834614238665201) (((1 * 2 ^ 390 : Nat) : Int)) := by simp only [q11EdgeS001G036082F00AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G036082F00AtanP5_exact : (q11EdgeS001G036082F00AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS001G036082F00AtanP5 := by
  have hBridge1 : q11EdgeS001G036082F00AtanP5 = N3.frac (113291546735034482980551147860595549626378242209063050583841604244433272491936512196632715834614238665201) (((1 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_0b89194ea4d0d62a
  have hBridge2 : q11EdgeS001G036082F00AtanP4 = N3.frac (175128974625861018207982498660962698874448914972797646422088395598139547082294624961) (((1 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_3f2db7ed83fa6266
  have hBridge3 : q11EdgeS001G036082F00AtanDown = N3.frac (25434297721) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (25434297721 : Int) * (25434297721 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (646903500560465793841 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS001G036082F00AtanDown * q11EdgeS001G036082F00AtanDown) = N3.frac (646903500560465793841) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G036082F00AtanDown ^ 2) = (q11EdgeS001G036082F00AtanDown * q11EdgeS001G036082F00AtanDown) := pow_two q11EdgeS001G036082F00AtanDown
  have hBridge10 : (q11EdgeS001G036082F00AtanDown ^ 2) = N3.frac (646903500560465793841) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (175128974625861018207982498660962698874448914972797646422088395598139547082294624961 : Int) * (646903500560465793841 : Int) * (((1 * 2 ^ 390 : Nat) : Int) : Int) = (113291546735034482980551147860595549626378242209063050583841604244433272491936512196632715834614238665201 : Int) * ((1 * 2 ^ 312 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G036082F00AtanP4 * (q11EdgeS001G036082F00AtanDown ^ 2)) = N3.frac (113291546735034482980551147860595549626378242209063050583841604244433272491936512196632715834614238665201) (((1 * 2 ^ 390 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (113291546735034482980551147860595549626378242209063050583841604244433272491936512196632715834614238665201 : Int) * ((1 * 2 ^ 390 : Nat) : Int) = (113291546735034482980551147860595549626378242209063050583841604244433272491936512196632715834614238665201 : Int) * ((1 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G036082F00AtanP4 * (q11EdgeS001G036082F00AtanDown ^ 2)) = q11EdgeS001G036082F00AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G036082F00AtanDown ^ 2) 4 q11EdgeS001G036082F00AtanP4 q11EdgeS001G036082F00AtanP5 q11EdgeS001G036082F00AtanP4_exact hBridge19
private theorem root158SharedFracBridge_7cfe128b261a4d58 : q11EdgeS001G036082F00AtanP6 = N3.frac (73288698166803416337134822670240375987120230733270411616796873361632662741746700590141057667575905909712695242993714686827041) (((1 * 2 ^ 468 : Nat) : Int)) := by simp only [q11EdgeS001G036082F00AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G036082F00AtanP6_exact : (q11EdgeS001G036082F00AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS001G036082F00AtanP6 := by
  have hBridge1 : q11EdgeS001G036082F00AtanP6 = N3.frac (73288698166803416337134822670240375987120230733270411616796873361632662741746700590141057667575905909712695242993714686827041) (((1 * 2 ^ 468 : Nat) : Int)) := root158SharedFracBridge_7cfe128b261a4d58
  have hBridge2 : q11EdgeS001G036082F00AtanP5 = N3.frac (113291546735034482980551147860595549626378242209063050583841604244433272491936512196632715834614238665201) (((1 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_0b89194ea4d0d62a
  have hBridge3 : q11EdgeS001G036082F00AtanDown = N3.frac (25434297721) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (25434297721 : Int) * (25434297721 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (646903500560465793841 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS001G036082F00AtanDown * q11EdgeS001G036082F00AtanDown) = N3.frac (646903500560465793841) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G036082F00AtanDown ^ 2) = (q11EdgeS001G036082F00AtanDown * q11EdgeS001G036082F00AtanDown) := pow_two q11EdgeS001G036082F00AtanDown
  have hBridge10 : (q11EdgeS001G036082F00AtanDown ^ 2) = N3.frac (646903500560465793841) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (113291546735034482980551147860595549626378242209063050583841604244433272491936512196632715834614238665201 : Int) * (646903500560465793841 : Int) * (((1 * 2 ^ 468 : Nat) : Int) : Int) = (73288698166803416337134822670240375987120230733270411616796873361632662741746700590141057667575905909712695242993714686827041 : Int) * ((1 * 2 ^ 390 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G036082F00AtanP5 * (q11EdgeS001G036082F00AtanDown ^ 2)) = N3.frac (73288698166803416337134822670240375987120230733270411616796873361632662741746700590141057667575905909712695242993714686827041) (((1 * 2 ^ 468 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (73288698166803416337134822670240375987120230733270411616796873361632662741746700590141057667575905909712695242993714686827041 : Int) * ((1 * 2 ^ 468 : Nat) : Int) = (73288698166803416337134822670240375987120230733270411616796873361632662741746700590141057667575905909712695242993714686827041 : Int) * ((1 * 2 ^ 468 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G036082F00AtanP5 * (q11EdgeS001G036082F00AtanDown ^ 2)) = q11EdgeS001G036082F00AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G036082F00AtanDown ^ 2) 5 q11EdgeS001G036082F00AtanP5 q11EdgeS001G036082F00AtanP6 q11EdgeS001G036082F00AtanP5_exact hBridge19
def q11EdgeS001G036082F00AtanSeries : QI := ⟨((124651268234705105594523273382598743758281311789293112571183763412462079078154202919057078702429564509949060809314534606308145170762749823876807534622066217 : Rat) / (6435 * 2 ^ 507)), ((124651268237157311043601667714850907828494236512224547133881951058754056791746060302480294877567444320146413052238159514556096827572346039223249967943203287 : Rat) / (6435 * 2 ^ 507))⟩
def q11EdgeS001G036082F00AtanShifted : QI := ⟨((124651268234705105594523273382598743758281311789293112571183763412462079078154202919057078702429564509949060809314534606308145170762749823876807534622066217 : Rat) / (6435 * 2 ^ 507)), ((124651268237157311043601667714850907828494236512224547133881951058754056791746060302480294877567444320146413052238159514556096827572346039223249967943203287 : Rat) / (6435 * 2 ^ 507))⟩
def q11EdgeS001G036082F00AtanPositive : QI := ⟨((78402923951201670219040429713831639072064575048848000020052195196777538735019672102850923671485039028881403911894620743460520929596630259504400194323470811829323624902853 : Rat) / (122737884521484375 * 2 ^ 507)), ((78402923951248442326404312278601605860312165021732106063127512698774832889045700632090393840595354189576071952955233013607046567732932055688764566246530494155656255213371 : Rat) / (122737884521484375 * 2 ^ 507))⟩
def q11EdgeS001G036082F00AtanValue : QI := ⟨((1676276477653 : Rat) / 1099511627776), ((1676276477655 : Rat) / 1099511627776)⟩
private theorem root158SharedFracBridge_d145a3ed4f8cce15 : q11EdgeS001G036082F00AtanSeries.lo = N3.frac (124651268234705105594523273382598743758281311789293112571183763412462079078154202919057078702429564509949060809314534606308145170762749823876807534622066217) (((6435 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS001G036082F00AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_5900e8308b64affc : q11EdgeS001G036082F00AtanSeries.hi = N3.frac (124651268237157311043601667714850907828494236512224547133881951058754056791746060302480294877567444320146413052238159514556096827572346039223249967943203287) (((6435 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS001G036082F00AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G036082F00AtanSeries_exact : atser q11EdgeS001G036082F00AtanRatio = q11EdgeS001G036082F00AtanSeries := by
  refine q11Atser082_exact q11EdgeS001G036082F00AtanRatio q11EdgeS001G036082F00AtanDown q11EdgeS001G036082F00AtanUp q11EdgeS001G036082F00AtanH0 q11EdgeS001G036082F00AtanP6 q11EdgeS001G036082F00AtanSeries
    q11EdgeS001G036082F00AtanDown_exact q11EdgeS001G036082F00AtanUp_exact q11EdgeS001G036082F00AtanH0_exact q11EdgeS001G036082F00AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G036082F00AtanDown = N3.frac (25434297721) (549755813888) := rfl
  have hBridge5 : q11EdgeS001G036082F00AtanUp = N3.frac (50868595443) (1099511627776) := rfl
  have hBridge6 : q11EdgeS001G036082F00AtanH0 = N3.frac (1247366099538194648045887387718571580408551904034493185627217903907139940258574653649927354815327231582282611791879385251) (((495 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_c311d8183a73350e
  have hBridge7 : q11EdgeS001G036082F00AtanP6 = N3.frac (73288698166803416337134822670240375987120230733270411616796873361632662741746700590141057667575905909712695242993714686827041) (((1 * 2 ^ 468 : Nat) : Int)) := root158SharedFracBridge_7cfe128b261a4d58
  have hInt8 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt9 : 0 < (549755813888 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 549755813887 rfl
  have hInt10 : (0 : Int) * 549755813888 ≤ (25434297721 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 25434297721 rfl
  have hBridge11 : (0 : Rat) ≤ q11EdgeS001G036082F00AtanDown := by simpa only [hBridge1, hBridge4] using N3.le hInt8 hInt9 hInt10
  have hInt12 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((495 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt14 : (((495 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt15 : (25434297721 : Int) * (1247366099538194648045887387718571580408551904034493185627217903907139940258574653649927354815327231582282611791879385251 : Int) * (((495 * 2 ^ 429 : Nat) : Int) : Int) = (31725880742736963289247910688873108536960599941694720736588378288915766378146741464036711652395035782102489857076125574596390312971 : Int) * 549755813888 * ((495 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS001G036082F00AtanDown * q11EdgeS001G036082F00AtanH0) = N3.frac (31725880742736963289247910688873108536960599941694720736588378288915766378146741464036711652395035782102489857076125574596390312971) (((495 * 2 ^ 429 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hInt17 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt19 : (((1 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (25434297721 : Int) * (73288698166803416337134822670240375987120230733270411616796873361632662741746700590141057667575905909712695242993714686827041 : Int) * (((1 * 2 ^ 507 : Nat) : Int) : Int) = (1864046568758985009998602387911433929491395209892213789061828641461699242811569718379094058102955439273916036383642578676489237627473561 : Int) * 549755813888 * ((1 * 2 ^ 468 : Nat) : Int) := rfl
  have hBridge21 : (q11EdgeS001G036082F00AtanDown * q11EdgeS001G036082F00AtanP6) = N3.frac (1864046568758985009998602387911433929491395209892213789061828641461699242811569718379094058102955439273916036383642578676489237627473561) (((1 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt23 : (((1 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (((13 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt26 : (13 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1864046568758985009998602387911433929491395209892213789061828641461699242811569718379094058102955439273916036383642578676489237627473561 : Int) * 1 * (((13 * 2 ^ 507 : Nat) : Int) : Int) = (1864046568758985009998602387911433929491395209892213789061828641461699242811569718379094058102955439273916036383642578676489237627473561 : Int) * ((1 * 2 ^ 507 : Nat) : Int) * (13 : Int) := rfl
  have hBridge28 : ((q11EdgeS001G036082F00AtanDown * q11EdgeS001G036082F00AtanP6) / (13 : Rat)) = N3.frac (1864046568758985009998602387911433929491395209892213789061828641461699242811569718379094058102955439273916036383642578676489237627473561) (((13 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge21 hBridge22).trans (N3.div hInt23 hInt26 hInt24 hInt25 hInt27)
  have hInt29 : (((495 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt30 : (((13 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt31 : (((6435 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt32 : ((31725880742736963289247910688873108536960599941694720736588378288915766378146741464036711652395035782102489857076125574596390312971 : Int) * ((13 * 2 ^ 507 : Nat) : Int) - (1864046568758985009998602387911433929491395209892213789061828641461699242811569718379094058102955439273916036383642578676489237627473561 : Int) * ((495 * 2 ^ 429 : Nat) : Int)) * (((6435 * 2 ^ 507 : Nat) : Int) : Int) = (124651268234705105594523273382598743758281311789293112571183763412462079078154202919057078702429564509949060809314534606308145170762749823876807534622066217 : Int) * ((495 * 2 ^ 429 : Nat) : Int) * ((13 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge33 : ((q11EdgeS001G036082F00AtanDown * q11EdgeS001G036082F00AtanH0) - ((q11EdgeS001G036082F00AtanDown * q11EdgeS001G036082F00AtanP6) / (13 : Rat))) = N3.frac (124651268234705105594523273382598743758281311789293112571183763412462079078154202919057078702429564509949060809314534606308145170762749823876807534622066217) (((6435 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge28).trans (N3.sub hInt29 hInt30 hInt31 hInt32)
  have hInt34 : (((495 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt35 : (((13 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt36 : (((6435 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt37 : ((31725880742736963289247910688873108536960599941694720736588378288915766378146741464036711652395035782102489857076125574596390312971 : Int) * ((13 * 2 ^ 507 : Nat) : Int) + (1864046568758985009998602387911433929491395209892213789061828641461699242811569718379094058102955439273916036383642578676489237627473561 : Int) * ((495 * 2 ^ 429 : Nat) : Int)) * (((6435 * 2 ^ 507 : Nat) : Int) : Int) = (124651268234705107439929376453993903656897675821612702767665021205753730249364557966139329085883585705252178331240419487485021190568902713601152785820891607 : Int) * ((495 * 2 ^ 429 : Nat) : Int) * ((13 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge38 : ((q11EdgeS001G036082F00AtanDown * q11EdgeS001G036082F00AtanH0) + ((q11EdgeS001G036082F00AtanDown * q11EdgeS001G036082F00AtanP6) / (13 : Rat))) = N3.frac (124651268234705107439929376453993903656897675821612702767665021205753730249364557966139329085883585705252178331240419487485021190568902713601152785820891607) (((6435 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge28).trans (N3.add hInt34 hInt35 hInt36 hInt37)
  have hInt39 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((50868595443 : Int) * 549755813888 - (25434297721 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 549755813888 := rfl
  have hBridge43 : (q11EdgeS001G036082F00AtanUp - q11EdgeS001G036082F00AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (((6435 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt45 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (((6435 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt47 : ((124651268234705107439929376453993903656897675821612702767665021205753730249364557966139329085883585705252178331240419487485021190568902713601152785820891607 : Int) * 1099511627776 + (1 : Int) * ((6435 * 2 ^ 507 : Nat) : Int)) * (((6435 * 2 ^ 507 : Nat) : Int) : Int) = (124651268237157311043601667714850907828494236512224547133881951058754056791746060302480294877567444320146413052238159514556096827572346039223249967943203287 : Int) * ((6435 * 2 ^ 507 : Nat) : Int) * 1099511627776 := rfl
  have hBridge48 : (((q11EdgeS001G036082F00AtanDown * q11EdgeS001G036082F00AtanH0) + ((q11EdgeS001G036082F00AtanDown * q11EdgeS001G036082F00AtanP6) / (13 : Rat))) + (q11EdgeS001G036082F00AtanUp - q11EdgeS001G036082F00AtanDown)) = N3.frac (124651268237157311043601667714850907828494236512224547133881951058754056791746060302480294877567444320146413052238159514556096827572346039223249967943203287) (((6435 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge38 hBridge43).trans (N3.add hInt44 hInt45 hInt46 hInt47)
  have hInt49 : (2 : Nat) * 6 + 1 = 13 := rfl
  have hBridge50 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt49
  have hBridge51 : q11EdgeS001G036082F00AtanSeries.lo = N3.frac (124651268234705105594523273382598743758281311789293112571183763412462079078154202919057078702429564509949060809314534606308145170762749823876807534622066217) (((6435 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_d145a3ed4f8cce15
  have hBridge52 : q11EdgeS001G036082F00AtanSeries.hi = N3.frac (124651268237157311043601667714850907828494236512224547133881951058754056791746060302480294877567444320146413052238159514556096827572346039223249967943203287) (((6435 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_5900e8308b64affc
  have hInt53 : (((6435 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt54 : (((6435 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt55 : (124651268234705105594523273382598743758281311789293112571183763412462079078154202919057078702429564509949060809314534606308145170762749823876807534622066217 : Int) * ((6435 * 2 ^ 507 : Nat) : Int) = (124651268234705105594523273382598743758281311789293112571183763412462079078154202919057078702429564509949060809314534606308145170762749823876807534622066217 : Int) * ((6435 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge56 : ((q11EdgeS001G036082F00AtanDown * q11EdgeS001G036082F00AtanH0) - ((q11EdgeS001G036082F00AtanDown * q11EdgeS001G036082F00AtanP6) / (13 : Rat))) = q11EdgeS001G036082F00AtanSeries.lo := by simpa only [hBridge33, hBridge51] using N3.eq hInt53 hInt54 hInt55
  have hInt57 : (((6435 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt58 : (((6435 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt59 : (124651268237157311043601667714850907828494236512224547133881951058754056791746060302480294877567444320146413052238159514556096827572346039223249967943203287 : Int) * ((6435 * 2 ^ 507 : Nat) : Int) = (124651268237157311043601667714850907828494236512224547133881951058754056791746060302480294877567444320146413052238159514556096827572346039223249967943203287 : Int) * ((6435 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge60 : (((q11EdgeS001G036082F00AtanDown * q11EdgeS001G036082F00AtanH0) + ((q11EdgeS001G036082F00AtanDown * q11EdgeS001G036082F00AtanP6) / (13 : Rat))) + (q11EdgeS001G036082F00AtanUp - q11EdgeS001G036082F00AtanDown)) = q11EdgeS001G036082F00AtanSeries.hi := by simpa only [hBridge48, hBridge52] using N3.eq hInt57 hInt58 hInt59
  simp only [q11QIFields082, q11AtserFinish082, abs_of_nonneg hBridge11, nAtan, hBridge50]
  exact ⟨hBridge56, hBridge60⟩
private theorem root158SharedFracBridge_e6d361bdfff4a1f4 : q11EdgeS001G036082F00AtanShifted.lo = N3.frac (124651268234705105594523273382598743758281311789293112571183763412462079078154202919057078702429564509949060809314534606308145170762749823876807534622066217) (((6435 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS001G036082F00AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_fdb411544b3f847a : q11EdgeS001G036082F00AtanShifted.hi = N3.frac (124651268237157311043601667714850907828494236512224547133881951058754056791746060302480294877567444320146413052238159514556096827572346039223249967943203287) (((6435 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS001G036082F00AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G036082F00AtanShifted_exact : atanS q11EdgeS001G036082F00AtanReduced = q11EdgeS001G036082F00AtanShifted := by
  refine q11AtanS082_exact q11EdgeS001G036082F00AtanReduced q11EdgeS001G036082F00AtanRatio q11EdgeS001G036082F00AtanIndex q11EdgeS001G036082F00AtanSeries q11EdgeS001G036082F00AtanShifted
    q11EdgeS001G036082F00AtanIndex_exact q11EdgeS001G036082F00AtanRatio_exact q11EdgeS001G036082F00AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G036082F00AtanSeries.lo = N3.frac (124651268234705105594523273382598743758281311789293112571183763412462079078154202919057078702429564509949060809314534606308145170762749823876807534622066217) (((6435 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_d145a3ed4f8cce15
  have hBridge5 : q11EdgeS001G036082F00AtanSeries.hi = N3.frac (124651268237157311043601667714850907828494236512224547133881951058754056791746060302480294877567444320146413052238159514556096827572346039223249967943203287) (((6435 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_5900e8308b64affc
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (((6435 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt8 : (((6435 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt9 : ((0 : Int) * ((6435 * 2 ^ 507 : Nat) : Int) + (124651268234705105594523273382598743758281311789293112571183763412462079078154202919057078702429564509949060809314534606308145170762749823876807534622066217 : Int) * 1) * (((6435 * 2 ^ 507 : Nat) : Int) : Int) = (124651268234705105594523273382598743758281311789293112571183763412462079078154202919057078702429564509949060809314534606308145170762749823876807534622066217 : Int) * 1 * ((6435 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge10 : ((0 : Rat) + q11EdgeS001G036082F00AtanSeries.lo) = N3.frac (124651268234705105594523273382598743758281311789293112571183763412462079078154202919057078702429564509949060809314534606308145170762749823876807534622066217) (((6435 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge4).trans (N3.add hInt6 hInt7 hInt8 hInt9)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((6435 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt13 : (((6435 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt14 : ((0 : Int) * ((6435 * 2 ^ 507 : Nat) : Int) + (124651268237157311043601667714850907828494236512224547133881951058754056791746060302480294877567444320146413052238159514556096827572346039223249967943203287 : Int) * 1) * (((6435 * 2 ^ 507 : Nat) : Int) : Int) = (124651268237157311043601667714850907828494236512224547133881951058754056791746060302480294877567444320146413052238159514556096827572346039223249967943203287 : Int) * 1 * ((6435 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge15 : ((0 : Rat) + q11EdgeS001G036082F00AtanSeries.hi) = N3.frac (124651268237157311043601667714850907828494236512224547133881951058754056791746060302480294877567444320146413052238159514556096827572346039223249967943203287) (((6435 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge5).trans (N3.add hInt11 hInt12 hInt13 hInt14)
  have hBridge16 : q11EdgeS001G036082F00AtanShifted.lo = N3.frac (124651268234705105594523273382598743758281311789293112571183763412462079078154202919057078702429564509949060809314534606308145170762749823876807534622066217) (((6435 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_e6d361bdfff4a1f4
  have hBridge17 : q11EdgeS001G036082F00AtanShifted.hi = N3.frac (124651268237157311043601667714850907828494236512224547133881951058754056791746060302480294877567444320146413052238159514556096827572346039223249967943203287) (((6435 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_fdb411544b3f847a
  have hInt18 : (((6435 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt19 : (((6435 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt20 : (124651268234705105594523273382598743758281311789293112571183763412462079078154202919057078702429564509949060809314534606308145170762749823876807534622066217 : Int) * ((6435 * 2 ^ 507 : Nat) : Int) = (124651268234705105594523273382598743758281311789293112571183763412462079078154202919057078702429564509949060809314534606308145170762749823876807534622066217 : Int) * ((6435 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge21 : ((0 : Rat) + q11EdgeS001G036082F00AtanSeries.lo) = q11EdgeS001G036082F00AtanShifted.lo := by simpa only [hBridge10, hBridge16] using N3.eq hInt18 hInt19 hInt20
  have hInt22 : (((6435 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt23 : (((6435 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt24 : (124651268237157311043601667714850907828494236512224547133881951058754056791746060302480294877567444320146413052238159514556096827572346039223249967943203287 : Int) * ((6435 * 2 ^ 507 : Nat) : Int) = (124651268237157311043601667714850907828494236512224547133881951058754056791746060302480294877567444320146413052238159514556096827572346039223249967943203287 : Int) * ((6435 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge25 : ((0 : Rat) + q11EdgeS001G036082F00AtanSeries.hi) = q11EdgeS001G036082F00AtanShifted.hi := by simpa only [hBridge15, hBridge17] using N3.eq hInt22 hInt23 hInt24
  simp only [q11QIFields082, q11EdgeS001G036082F00AtanIndex, atTab, add, pt]
  exact ⟨hBridge21, hBridge25⟩
private theorem root158SharedFracBridge_cbfebe7bbb6f2933 : q11EdgeS001G036082F00AtanPositive.lo = N3.frac (78402923951201670219040429713831639072064575048848000020052195196777538735019672102850923671485039028881403911894620743460520929596630259504400194323470811829323624902853) (((122737884521484375 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS001G036082F00AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_d33c1d3ec8165364 : q11EdgeS001G036082F00AtanPositive.hi = N3.frac (78402923951248442326404312278601605860312165021732106063127512698774832889045700632090393840595354189576071952955233013607046567732932055688764566246530494155656255213371) (((122737884521484375 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS001G036082F00AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G036082F00AtanPositive_exact : atanP q11EdgeS001G036082F00AtanMagnitude = q11EdgeS001G036082F00AtanPositive := by
  refine q11AtanP082_exact q11EdgeS001G036082F00AtanMagnitude q11EdgeS001G036082F00AtanReduced q11EdgeS001G036082F00AtanShifted q11EdgeS001G036082F00AtanPositive
    q11EdgeS001G036082F00AtanReduced_exact q11EdgeS001G036082F00AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G036082F00AtanMagnitude = N3.frac (56789199915299091981) (2627336321875000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (2627336321875000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2627336321874999999 rfl
  have hInt7 : (1 : Int) * 2627336321875000000 < (56789199915299091981 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 54161863593424091980 rfl
  have hBridge8 : (1 : Rat) < q11EdgeS001G036082F00AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS001G036082F00AtanShifted.lo = N3.frac (124651268234705105594523273382598743758281311789293112571183763412462079078154202919057078702429564509949060809314534606308145170762749823876807534622066217) (((6435 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_e6d361bdfff4a1f4
  have hBridge24 : q11EdgeS001G036082F00AtanShifted.hi = N3.frac (124651268237157311043601667714850907828494236512224547133881951058754056791746060302480294877567444320146413052238159514556096827572346039223249967943203287) (((6435 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_fdb411544b3f847a
  have hInt25 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (((6435 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt32 : (((122737884521484375 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 122737884521484375 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 122737884521484374)
  have hInt33 : ((157079632679489661923 : Int) * ((6435 * 2 ^ 507 : Nat) : Int) - (124651268237157311043601667714850907828494236512224547133881951058754056791746060302480294877567444320146413052238159514556096827572346039223249967943203287 : Int) * 100000000000000000000) * (((122737884521484375 * 2 ^ 507 : Nat) : Int) : Int) = (78402923951201670219040429713831639072064575048848000020052195196777538735019672102850923671485039028881403911894620743460520929596630259504400194323470811829323624902853 : Int) * 100000000000000000000 * ((6435 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS001G036082F00AtanShifted.hi) = N3.frac (78402923951201670219040429713831639072064575048848000020052195196777538735019672102850923671485039028881403911894620743460520929596630259504400194323470811829323624902853) (((122737884521484375 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (((6435 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt42 : (((122737884521484375 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 122737884521484375 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 122737884521484374)
  have hInt43 : ((314159265358979323847 : Int) * ((6435 * 2 ^ 507 : Nat) : Int) - (124651268234705105594523273382598743758281311789293112571183763412462079078154202919057078702429564509949060809314534606308145170762749823876807534622066217 : Int) * 200000000000000000000) * (((122737884521484375 * 2 ^ 507 : Nat) : Int) : Int) = (78402923951248442326404312278601605860312165021732106063127512698774832889045700632090393840595354189576071952955233013607046567732932055688764566246530494155656255213371 : Int) * 200000000000000000000 * ((6435 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS001G036082F00AtanShifted.lo) = N3.frac (78402923951248442326404312278601605860312165021732106063127512698774832889045700632090393840595354189576071952955233013607046567732932055688764566246530494155656255213371) (((122737884521484375 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS001G036082F00AtanPositive.lo = N3.frac (78402923951201670219040429713831639072064575048848000020052195196777538735019672102850923671485039028881403911894620743460520929596630259504400194323470811829323624902853) (((122737884521484375 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_cbfebe7bbb6f2933
  have hBridge46 : q11EdgeS001G036082F00AtanPositive.hi = N3.frac (78402923951248442326404312278601605860312165021732106063127512698774832889045700632090393840595354189576071952955233013607046567732932055688764566246530494155656255213371) (((122737884521484375 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_d33c1d3ec8165364
  have hInt47 : (((122737884521484375 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 122737884521484375 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 122737884521484374)
  have hInt48 : (((122737884521484375 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 122737884521484375 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 122737884521484374)
  have hInt49 : (78402923951201670219040429713831639072064575048848000020052195196777538735019672102850923671485039028881403911894620743460520929596630259504400194323470811829323624902853 : Int) * ((122737884521484375 * 2 ^ 507 : Nat) : Int) = (78402923951201670219040429713831639072064575048848000020052195196777538735019672102850923671485039028881403911894620743460520929596630259504400194323470811829323624902853 : Int) * ((122737884521484375 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS001G036082F00AtanShifted.hi) = q11EdgeS001G036082F00AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((122737884521484375 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 122737884521484375 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 122737884521484374)
  have hInt52 : (((122737884521484375 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 122737884521484375 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 122737884521484374)
  have hInt53 : (78402923951248442326404312278601605860312165021732106063127512698774832889045700632090393840595354189576071952955233013607046567732932055688764566246530494155656255213371 : Int) * ((122737884521484375 * 2 ^ 507 : Nat) : Int) = (78402923951248442326404312278601605860312165021732106063127512698774832889045700632090393840595354189576071952955233013607046567732932055688764566246530494155656255213371 : Int) * ((122737884521484375 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS001G036082F00AtanShifted.lo) = q11EdgeS001G036082F00AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS001G036082F00AtanValue_exact : atanI q11EdgeS001G036082F00AtanArgument = q11EdgeS001G036082F00AtanValue := by
  refine q11AtanI082_exact q11EdgeS001G036082F00AtanArgument q11EdgeS001G036082F00AtanMagnitude q11EdgeS001G036082F00AtanPositive q11EdgeS001G036082F00AtanValue
    q11EdgeS001G036082F00AtanMagnitude_exact q11EdgeS001G036082F00AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G036082F00AtanArgument = N3.frac (56789199915299091981) (2627336321875000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (2627336321875000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2627336321874999999 rfl
  have hInt7 : (0 : Int) * 2627336321875000000 ≤ (56789199915299091981 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 56789199915299091981 rfl
  have hBridge8 : (0 : Rat) ≤ q11EdgeS001G036082F00AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS001G036082F00AtanPositive.lo = N3.frac (78402923951201670219040429713831639072064575048848000020052195196777538735019672102850923671485039028881403911894620743460520929596630259504400194323470811829323624902853) (((122737884521484375 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_cbfebe7bbb6f2933
  have hBridge10 : q11EdgeS001G036082F00AtanPositive.hi = N3.frac (78402923951248442326404312278601605860312165021732106063127512698774832889045700632090393840595354189576071952955233013607046567732932055688764566246530494155656255213371) (((122737884521484375 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_d33c1d3ec8165364
  have hInt11 : 0 < ((122737884521484375 * 2 ^ 507) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 122737884521484375 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 122737884521484374)
  have hInt12 : (1676276477653 : Int) * ((122737884521484375 * 2 ^ 507 : Nat) : Int) ≤ (78402923951201670219040429713831639072064575048848000020052195196777538735019672102850923671485039028881403911894620743460520929596630259504400194323470811829323624902853 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 20562934282400238198614544946731159169944215998003018952680445346057311831257058419411684925112300367074441783783016521571638835336046149380330419383015106028751896444928 rfl
  have hInt13 : (78402923951201670219040429713831639072064575048848000020052195196777538735019672102850923671485039028881403911894620743460520929596630259504400194323470811829323624902853 : Int) * 1099511627776 < ((1676276477653 : Int)+1) * ((122737884521484375 * 2 ^ 507 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 30863502636085291424273335177989545284435890365002649798112962744027212045364232500202189694314440969024083148738587621358812936814277347441371423970584893971248103555071 rfl
  have hBridge14 : (rdn q11EdgeS001G036082F00AtanPositive.lo) = N3.frac (1676276477653) 1099511627776 := root129_rdn_cert (1676276477653 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((122737884521484375 * 2 ^ 507) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 122737884521484375 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 122737884521484374)
  have hInt16 : ((1676276477655 : Int)-1) * ((122737884521484375 * 2 ^ 507 : Nat) : Int) < (78402923951248442326404312278601605860312165021732106063127512698774832889045700632090393840595354189576071952955233013607046567732932055688764566246530494155656255213371 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 20562973266091063717258599165576812310383246455338069790954063696620280011340824446074426353451031781494919479266466796803517942648779025581851321052863887170034410192895 rfl
  have hInt17 : (78402923951248442326404312278601605860312165021732106063127512698774832889045700632090393840595354189576071952955233013607046567732932055688764566246530494155656255213371 : Int) * 1099511627776 ≤ (1676276477655 : Int) * ((122737884521484375 * 2 ^ 507 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 30863463652394465905629280959143892143996859907667598959839344393464243865280466473539448265975709554603605453255137346126933829501544471239850522300736112829965589807104 rfl
  have hBridge18 : (rup q11EdgeS001G036082F00AtanPositive.hi) = N3.frac (1676276477655) 1099511627776 := root129_rup_cert (1676276477655 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS001G036082F00AtanValue.lo = N3.frac (1676276477653) (1099511627776) := rfl
  have hBridge20 : q11EdgeS001G036082F00AtanValue.hi = N3.frac (1676276477655) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1676276477653 : Int) * 1099511627776 = (1676276477653 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn q11EdgeS001G036082F00AtanPositive.lo) = q11EdgeS001G036082F00AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1676276477655 : Int) * 1099511627776 = (1676276477655 : Int) * 1099511627776 := rfl
  have hBridge28 : (rup q11EdgeS001G036082F00AtanPositive.hi) = q11EdgeS001G036082F00AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS001G036082F00 : EV := ⟨⟨((431659612069 : Rat) / 1099511627776), ((215829806037 : Rat) / 549755813888)⟩, ⟨((1170930165221 : Rat) / 1099511627776), ((585465082611 : Rat) / 549755813888)⟩, ⟨((1676276477653 : Rat) / 1099511627776), ((1676276477655 : Rat) / 1099511627776)⟩⟩
theorem q11EdgeS001G036082F00AtU_exact : edge q11EdgeS001G036082F00U q11EdgeS001G036082Y = q11EdgeS001G036082F00 := by
  refine q11Edge082_exact q11EdgeS001G036082F00U q11EdgeS001G036082Y q11EdgeS001G036082F00LogArgument q11EdgeS001G036082F00AtanArgument q11EdgeS001G036082F00LogValue q11EdgeS001G036082F00AtanValue q11EdgeS001G036082F00
    q11EdgeS001G036082F00LogArgument_exact q11EdgeS001G036082F00AtanArgument_exact q11EdgeS001G036082F00LogValue_exact q11EdgeS001G036082F00AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G036082F00U = N3.frac (56789199915299091981) (19598645412518845000) := rfl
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
  have hInt18 : (0 : Int) * 19598645412518845000 ≤ (56789199915299091981 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 56789199915299091981 rfl
  have hBridge19 : (0 : Rat) ≤ q11EdgeS001G036082F00U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt21 : 0 < (3919729082503769 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 3919729082503768 rfl
  have hInt22 : (0 : Int) * 3919729082503769 ≤ (525467264375000 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 525467264375000 rfl
  have hBridge23 : (0 : Rat) ≤ q11EdgeS001G036082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS001G036082F00LogValue.lo = N3.frac (1170930165221) (549755813888) := rfl
  have hBridge25 : q11EdgeS001G036082F00LogValue.hi = N3.frac (585465082611) (274877906944) := rfl
  have hInt26 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) * (1170930165221 : Int) * (1099511627776 : Int) = (1170930165221 : Int) * 2 * 549755813888 := rfl
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS001G036082F00LogValue.lo) = N3.frac (1170930165221) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1 : Int) * (585465082611 : Int) * (549755813888 : Int) = (585465082611 : Int) * 2 * 274877906944 := rfl
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS001G036082F00LogValue.hi) = N3.frac (585465082611) (549755813888) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS001G036082F00AtanValue.lo = N3.frac (1676276477653) (1099511627776) := rfl
  have hBridge37 : q11EdgeS001G036082F00AtanValue.hi = N3.frac (1676276477655) (1099511627776) := rfl
  have hInt38 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : ((1170930165221 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (71418537445 : Int) * 1099511627776 * 1 := rfl
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G036082F00LogValue.lo) - (1 : Rat)) = N3.frac (71418537445) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (19598645412518845000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt44 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (4309787703944646054845087744000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (56789199915299091981 : Int) * (71418537445 : Int) * (4309787703944646054845087744000 : Int) = (811160320124475805803909545709 : Int) * 19598645412518845000 * 1099511627776 := rfl
  have hBridge47 : (q11EdgeS001G036082F00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G036082F00LogValue.lo) - (1 : Rat))) = N3.frac (811160320124475805803909545709) (4309787703944646054845087744000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (3919729082503769 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt50 : (538723462993080756855635968 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (525467264375000 : Int) * (1676276477653 : Int) * (538723462993080756855635968 : Int) = (110103551881060341313984375 : Int) * 3919729082503769 * 1099511627776 := rfl
  have hBridge52 : (q11EdgeS001G036082Y * q11EdgeS001G036082F00AtanValue.lo) = N3.frac (110103551881060341313984375) (538723462993080756855635968) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (4309787703944646054845087744000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (538723462993080756855635968 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt55 : (4309787703944646054845087744000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt56 : ((811160320124475805803909545709 : Int) * 538723462993080756855635968 + (110103551881060341313984375 : Int) * 4309787703944646054845087744000) * (4309787703944646054845087744000 : Int) = (1691988735172958536315784545709 : Int) * 4309787703944646054845087744000 * 538723462993080756855635968 := rfl
  have hBridge57 : ((q11EdgeS001G036082F00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G036082F00LogValue.lo) - (1 : Rat))) + (q11EdgeS001G036082Y * q11EdgeS001G036082F00AtanValue.lo)) = N3.frac (1691988735172958536315784545709) (4309787703944646054845087744000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt59 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt60 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt61 : ((585465082611 : Int) * 1 - (1 : Int) * 549755813888) * (549755813888 : Int) = (35709268723 : Int) * 549755813888 * 1 := rfl
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G036082F00LogValue.hi) - (1 : Rat)) = N3.frac (35709268723) (549755813888) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (19598645412518845000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt64 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt65 : (10774469259861615137112719360000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt66 : (56789199915299091981 : Int) * (35709268723 : Int) * (10774469259861615137112719360000 : Int) = (2027900800339584114467423410263 : Int) * 19598645412518845000 * 549755813888 := rfl
  have hBridge67 : (q11EdgeS001G036082F00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G036082F00LogValue.hi) - (1 : Rat))) = N3.frac (2027900800339584114467423410263) (10774469259861615137112719360000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (3919729082503769 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : (538723462993080756855635968 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt71 : (525467264375000 : Int) * (1676276477655 : Int) * (538723462993080756855635968 : Int) = (110103551881191708130078125 : Int) * 3919729082503769 * 1099511627776 := rfl
  have hBridge72 : (q11EdgeS001G036082Y * q11EdgeS001G036082F00AtanValue.hi) = N3.frac (110103551881191708130078125) (538723462993080756855635968) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (10774469259861615137112719360000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (538723462993080756855635968 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (10774469259861615137112719360000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : ((2027900800339584114467423410263 : Int) * 538723462993080756855635968 + (110103551881191708130078125 : Int) * 10774469259861615137112719360000) * (10774469259861615137112719360000 : Int) = (4229971837963418277068985910263 : Int) * 10774469259861615137112719360000 * 538723462993080756855635968 := rfl
  have hBridge77 : ((q11EdgeS001G036082F00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G036082F00LogValue.hi) - (1 : Rat))) + (q11EdgeS001G036082Y * q11EdgeS001G036082F00AtanValue.hi)) = N3.frac (4229971837963418277068985910263) (10774469259861615137112719360000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (4309787703944646054845087744000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt79 : (431659612069 : Int) * 4309787703944646054845087744000 ≤ (1691988735172958536315784545709 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 4182888078380802349700883677184 rfl
  have hInt80 : (1691988735172958536315784545709 : Int) * 1099511627776 < ((431659612069 : Int)+1) * 4309787703944646054845087744000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 126899625563843705144204066815 rfl
  have hBridge81 : (rdn ((q11EdgeS001G036082F00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G036082F00LogValue.lo) - (1 : Rat))) + (q11EdgeS001G036082Y * q11EdgeS001G036082F00AtanValue.lo))) = N3.frac (431659612069) 1099511627776 := root129_rdn_cert (431659612069 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (10774469259861615137112719360000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt83 : ((431659612074 : Int)-1) * 10774469259861615137112719360000 < (4229971837963418277068985910263 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1468322811968928227163360985087 rfl
  have hInt84 : (4229971837963418277068985910263 : Int) * 1099511627776 ≤ (431659612074 : Int) * 10774469259861615137112719360000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 9306146447892686909949358374912 rfl
  have hBridge85 : (rup ((q11EdgeS001G036082F00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G036082F00LogValue.hi) - (1 : Rat))) + (q11EdgeS001G036082Y * q11EdgeS001G036082F00AtanValue.hi))) = N3.frac (431659612074) 1099511627776 := root129_rup_cert (431659612074 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS001G036082F00.g.lo = N3.frac (431659612069) (1099511627776) := rfl
  have hInt87 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (431659612069 : Int) * 1099511627776 = (431659612069 : Int) * 1099511627776 := rfl
  have hBridge90 : (rdn ((q11EdgeS001G036082F00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G036082F00LogValue.lo) - (1 : Rat))) + (q11EdgeS001G036082Y * q11EdgeS001G036082F00AtanValue.lo))) = q11EdgeS001G036082F00.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS001G036082F00.g.hi = N3.frac (215829806037) (549755813888) := rfl
  have hInt92 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (431659612074 : Int) * 549755813888 = (215829806037 : Int) * 1099511627776 := rfl
  have hBridge95 : (rup ((q11EdgeS001G036082F00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G036082F00LogValue.hi) - (1 : Rat))) + (q11EdgeS001G036082Y * q11EdgeS001G036082F00AtanValue.hi))) = q11EdgeS001G036082F00.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS001G036082F00.l.lo = N3.frac (1170930165221) (1099511627776) := rfl
  have hInt97 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (1170930165221 : Int) * 1099511627776 = (1170930165221 : Int) * 1099511627776 := rfl
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS001G036082F00LogValue.lo) = q11EdgeS001G036082F00.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS001G036082F00.l.hi = N3.frac (585465082611) (549755813888) := rfl
  have hInt102 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (585465082611 : Int) * 549755813888 = (585465082611 : Int) * 549755813888 := rfl
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS001G036082F00LogValue.hi) = q11EdgeS001G036082F00.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS001G036082F00.a.lo = N3.frac (1676276477653) (1099511627776) := rfl
  have hInt107 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (1676276477653 : Int) * 1099511627776 = (1676276477653 : Int) * 1099511627776 := rfl
  have hBridge110 : q11EdgeS001G036082F00AtanValue.lo = q11EdgeS001G036082F00.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS001G036082F00.a.hi = N3.frac (1676276477655) (1099511627776) := rfl
  have hInt112 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt113 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt114 : (1676276477655 : Int) * 1099511627776 = (1676276477655 : Int) * 1099511627776 := rfl
  have hBridge115 : q11EdgeS001G036082F00AtanValue.hi = q11EdgeS001G036082F00.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS001G036082F00_exact : edge (q11EdgeS001G036082X + frequencyEdge 0) q11EdgeS001G036082Y = q11EdgeS001G036082F00 := by
  rw [q11EdgeS001G036082F00U_exact]
  exact q11EdgeS001G036082F00AtU_exact

end Li2Lean.P0.Q11Data
end
