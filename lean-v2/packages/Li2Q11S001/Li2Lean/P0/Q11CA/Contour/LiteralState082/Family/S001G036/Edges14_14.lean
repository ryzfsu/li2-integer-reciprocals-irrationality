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
def q11EdgeS001G036082E0U : Rat := ((46989877209039669481 : Rat) / 19598645412518845000)
def q11EdgeS001G036082E0LogArgument : Rat := ((2214951456268869411366786715725722809361 : Rat) / 384106902005645968101847480134025000000)
def q11EdgeS001G036082E0AtanArgument : Rat := ((46989877209039669481 : Rat) / 2627336321875000000)
theorem q11EdgeS001G036082E0U_exact : q11EdgeS001G036082X = q11EdgeS001G036082E0U := by
  have hBridge1 : q11EdgeS001G036082X = N3.frac (46989877209039669481) (19598645412518845000) := rfl
  have hBridge2 : q11EdgeS001G036082E0U = N3.frac (46989877209039669481) (19598645412518845000) := rfl
  have hInt3 : (19598645412518845000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (19598645412518845000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (46989877209039669481 : Int) * 19598645412518845000 = (46989877209039669481 : Int) * 19598645412518845000 := rfl
  have hBridge6 : q11EdgeS001G036082X = q11EdgeS001G036082E0U := by simpa only [hBridge1, hBridge2] using N3.eq hInt3 hInt4 hInt5
  exact hBridge6
theorem q11EdgeS001G036082E0LogArgument_exact : q11EdgeS001G036082E0U ^ 2 + q11EdgeS001G036082Y ^ 2 = q11EdgeS001G036082E0LogArgument := by
  have hBridge1 : q11EdgeS001G036082E0U = N3.frac (46989877209039669481) (19598645412518845000) := rfl
  have hInt2 : (19598645412518845000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (19598645412518845000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (384106902005645968101847480134025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (46989877209039669481 : Int) * (46989877209039669481 : Int) * (384106902005645968101847480134025000000 : Int) = (2208048560120625757763271090725722809361 : Int) * 19598645412518845000 * 19598645412518845000 := rfl
  have hBridge6 : (q11EdgeS001G036082E0U * q11EdgeS001G036082E0U) = N3.frac (2208048560120625757763271090725722809361) (384106902005645968101847480134025000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G036082E0U ^ 2) = (q11EdgeS001G036082E0U * q11EdgeS001G036082E0U) := pow_two q11EdgeS001G036082E0U
  have hBridge8 : (q11EdgeS001G036082E0U ^ 2) = N3.frac (2208048560120625757763271090725722809361) (384106902005645968101847480134025000000) := hBridge7.trans hBridge6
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
  have hInt20 : ((2208048560120625757763271090725722809361 : Int) * 15364276080225838724073899205361 + (276115845929746144140625000000 : Int) * 384106902005645968101847480134025000000) * (384106902005645968101847480134025000000 : Int) = (2214951456268869411366786715725722809361 : Int) * 384106902005645968101847480134025000000 * 15364276080225838724073899205361 := rfl
  have hBridge21 : ((q11EdgeS001G036082E0U ^ 2) + (q11EdgeS001G036082Y ^ 2)) = N3.frac (2214951456268869411366786715725722809361) (384106902005645968101847480134025000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS001G036082E0LogArgument = N3.frac (2214951456268869411366786715725722809361) (384106902005645968101847480134025000000) := rfl
  have hInt23 : (384106902005645968101847480134025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (384106902005645968101847480134025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (2214951456268869411366786715725722809361 : Int) * 384106902005645968101847480134025000000 = (2214951456268869411366786715725722809361 : Int) * 384106902005645968101847480134025000000 := rfl
  have hBridge26 : ((q11EdgeS001G036082E0U ^ 2) + (q11EdgeS001G036082Y ^ 2)) = q11EdgeS001G036082E0LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS001G036082E0AtanArgument_exact : q11EdgeS001G036082E0U / q11EdgeS001G036082Y = q11EdgeS001G036082E0AtanArgument := by
  have hBridge1 : q11EdgeS001G036082E0U = N3.frac (46989877209039669481) (19598645412518845000) := rfl
  have hBridge2 : q11EdgeS001G036082Y = N3.frac (525467264375000) (3919729082503769) := rfl
  have hInt3 : (19598645412518845000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3919729082503769 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2627336321875000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (525467264375000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (46989877209039669481 : Int) * 3919729082503769 * (2627336321875000000 : Int) = (46989877209039669481 : Int) * 19598645412518845000 * (525467264375000 : Int) := rfl
  have hBridge8 : (q11EdgeS001G036082E0U / q11EdgeS001G036082Y) = N3.frac (46989877209039669481) (2627336321875000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS001G036082E0AtanArgument = N3.frac (46989877209039669481) (2627336321875000000) := rfl
  have hInt10 : (2627336321875000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (2627336321875000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (46989877209039669481 : Int) * 2627336321875000000 = (46989877209039669481 : Int) * 2627336321875000000 := rfl
  have hBridge13 : (q11EdgeS001G036082E0U / q11EdgeS001G036082Y) = q11EdgeS001G036082E0AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS001G036082E0LogK : Int := 3
def q11EdgeS001G036082E0LogDown : Rat := ((198135342369 : Rat) / 274877906944)
def q11EdgeS001G036082E0LogUp : Rat := ((792541369477 : Rat) / 1099511627776)
def q11EdgeS001G036082E0LogY : Rat := ((-76742564575 : Rat) / 473013249313)
theorem q11EdgeS001G036082E0LogK_exact : logRed q11EdgeS001G036082E0LogArgument = q11EdgeS001G036082E0LogK := by
  have hBridge1 : q11EdgeS001G036082E0LogArgument = N3.frac (2214951456268869411366786715725722809361) (384106902005645968101847480134025000000) := rfl
  have hInt2 : (384106902005645968101847480134025000000 : Nat) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.natNe0 _ rfl
  have hInt3 : (63107643859093126234818429747535504241 : Int) * 2214951456268869411366786715725722809361 + (-363910064978058814552972277117786589210 : Int) * 384106902005645968101847480134025000000 = 1 := rfl
  have hBridge4 : q11EdgeS001G036082E0LogArgument.num = (2214951456268869411366786715725722809361 : Int) ∧ q11EdgeS001G036082E0LogArgument.den = (384106902005645968101847480134025000000 : Nat) := N3.canonical hInt2 (63107643859093126234818429747535504241) (-363910064978058814552972277117786589210) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 130 ≤ 2214951456268869411366786715725722809361 := Nat.le_of_ble_eq_true rfl
  have hInt6 : (2214951456268869411366786715725722809361 : Nat) < 2 ^ (130 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge7 : Nat.log2 2214951456268869411366786715725722809361 = 130 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 128 ≤ 384106902005645968101847480134025000000 := Nat.le_of_ble_eq_true rfl
  have hInt9 : (384106902005645968101847480134025000000 : Nat) < 2 ^ (128 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge10 : Nat.log2 384106902005645968101847480134025000000 = 128 := N3.log2 hInt8 hInt9
  have hBridge11 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt12 : 0 ≤ (2 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hInt13 : ((2 : Int) ^ 2) = 4 := rfl
  have hBridge14 : pow2z (2 : Int) = (4 : Rat) := by rw [root129_pow2z_nonneg _ hInt12]; exact_mod_cast hInt13
  have hBridge15 : pow2z (2 : Int) = (4 : Rat) := hBridge14
  have hBridge16 : pow2z (2 : Int) = N3.frac (4) (1) := hBridge15.trans hBridge11
  have hInt17 : (384106902005645968101847480134025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1536427608022583872407389920536100000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (2214951456268869411366786715725722809361 : Int) * 1 * (1536427608022583872407389920536100000000 : Int) = (2214951456268869411366786715725722809361 : Int) * 384106902005645968101847480134025000000 * (4 : Int) := rfl
  have hBridge22 : (q11EdgeS001G036082E0LogArgument / pow2z (2 : Int)) = N3.frac (2214951456268869411366786715725722809361) (1536427608022583872407389920536100000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt40 : 0 < (1536427608022583872407389920536100000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1536427608022583872407389920536099999999 rfl
  have hInt41 : (4 : Int) * 1536427608022583872407389920536100000000 < (2214951456268869411366786715725722809361 : Int) * 3 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 499143936716272744470800465032768428082 rfl
  have hBridge42 : ((4 : Rat) / (3 : Rat)) < (q11EdgeS001G036082E0LogArgument / pow2z (2 : Int)) := by simpa only [hBridge30, hBridge22] using N3.lt hInt39 hInt40 hInt41
  have hInt43 : (130 : Int) - 128 = 2 := rfl
  have he : (Nat.log2 q11EdgeS001G036082E0LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS001G036082E0LogArgument.den : Int) = 2 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 2214951456268869411366786715725722809361 : Int) - (Nat.log2 384106902005645968101847480134025000000 : Int)) = 2
    rw [hBridge7, hBridge10]
    exact hInt43
  exact root129_logRed_upper q11EdgeS001G036082E0LogArgument (2) he hBridge42
theorem q11EdgeS001G036082E0LogDown_exact : rdn (q11EdgeS001G036082E0LogArgument / pow2z q11EdgeS001G036082E0LogK) = q11EdgeS001G036082E0LogDown := by
  have hBridge1 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt2 : 0 ≤ (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3 rfl
  have hInt3 : ((2 : Int) ^ 3) = 8 := rfl
  have hBridge4 : pow2z (3 : Int) = (8 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (3 : Int) = (8 : Rat) := hBridge4
  have hBridge6 : pow2z (3 : Int) = N3.frac (8) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS001G036082E0LogK = pow2z (3 : Int) := by simp only [q11EdgeS001G036082E0LogK]
  have hBridge8 : pow2z q11EdgeS001G036082E0LogK = N3.frac (8) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G036082E0LogArgument = N3.frac (2214951456268869411366786715725722809361) (384106902005645968101847480134025000000) := rfl
  have hInt10 : (384106902005645968101847480134025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3072855216045167744814779841072200000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (2214951456268869411366786715725722809361 : Int) * 1 * (3072855216045167744814779841072200000000 : Int) = (2214951456268869411366786715725722809361 : Int) * 384106902005645968101847480134025000000 * (8 : Int) := rfl
  have hBridge15 : (q11EdgeS001G036082E0LogArgument / pow2z q11EdgeS001G036082E0LogK) = N3.frac (2214951456268869411366786715725722809361) (3072855216045167744814779841072200000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (3072855216045167744814779841072200000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : (792541369476 : Int) * 3072855216045167744814779841072200000000 ≤ (2214951456268869411366786715725722809361 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1099192859422505581403443082517640411136 rfl
  have hInt18 : (2214951456268869411366786715725722809361 : Int) * 1099511627776 < ((792541369476 : Int)+1) * 3072855216045167744814779841072200000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1973662356622662163411336758554559588863 rfl
  have hBridge19 : (rdn (q11EdgeS001G036082E0LogArgument / pow2z q11EdgeS001G036082E0LogK)) = N3.frac (792541369476) 1099511627776 := root129_rdn_cert (792541369476 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS001G036082E0LogDown = N3.frac (198135342369) (274877906944) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (792541369476 : Int) * 274877906944 = (198135342369 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn (q11EdgeS001G036082E0LogArgument / pow2z q11EdgeS001G036082E0LogK)) = q11EdgeS001G036082E0LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS001G036082E0LogUp_exact : rup (q11EdgeS001G036082E0LogArgument / pow2z q11EdgeS001G036082E0LogK) = q11EdgeS001G036082E0LogUp := by
  have hBridge1 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt2 : 0 ≤ (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3 rfl
  have hInt3 : ((2 : Int) ^ 3) = 8 := rfl
  have hBridge4 : pow2z (3 : Int) = (8 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (3 : Int) = (8 : Rat) := hBridge4
  have hBridge6 : pow2z (3 : Int) = N3.frac (8) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS001G036082E0LogK = pow2z (3 : Int) := by simp only [q11EdgeS001G036082E0LogK]
  have hBridge8 : pow2z q11EdgeS001G036082E0LogK = N3.frac (8) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G036082E0LogArgument = N3.frac (2214951456268869411366786715725722809361) (384106902005645968101847480134025000000) := rfl
  have hInt10 : (384106902005645968101847480134025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3072855216045167744814779841072200000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (2214951456268869411366786715725722809361 : Int) * 1 * (3072855216045167744814779841072200000000 : Int) = (2214951456268869411366786715725722809361 : Int) * 384106902005645968101847480134025000000 * (8 : Int) := rfl
  have hBridge15 : (q11EdgeS001G036082E0LogArgument / pow2z q11EdgeS001G036082E0LogK) = N3.frac (2214951456268869411366786715725722809361) (3072855216045167744814779841072200000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (3072855216045167744814779841072200000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : ((792541369477 : Int)-1) * 3072855216045167744814779841072200000000 < (2214951456268869411366786715725722809361 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099192859422505581403443082517640411135 rfl
  have hInt18 : (2214951456268869411366786715725722809361 : Int) * 1099511627776 ≤ (792541369477 : Int) * 3072855216045167744814779841072200000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1973662356622662163411336758554559588864 rfl
  have hBridge19 : (rup (q11EdgeS001G036082E0LogArgument / pow2z q11EdgeS001G036082E0LogK)) = N3.frac (792541369477) 1099511627776 := root129_rup_cert (792541369477 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS001G036082E0LogUp = N3.frac (792541369477) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (792541369477 : Int) * 1099511627776 = (792541369477 : Int) * 1099511627776 := rfl
  have hBridge24 : (rup (q11EdgeS001G036082E0LogArgument / pow2z q11EdgeS001G036082E0LogK)) = q11EdgeS001G036082E0LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS001G036082E0LogY_exact : logCoordinate q11EdgeS001G036082E0LogDown = q11EdgeS001G036082E0LogY := by
  have hBridge1 : q11EdgeS001G036082E0LogDown = N3.frac (198135342369) (274877906944) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((198135342369 : Int) * 1 - (1 : Int) * 274877906944) * (274877906944 : Int) = (-76742564575 : Int) * 274877906944 * 1 := rfl
  have hBridge7 : (q11EdgeS001G036082E0LogDown - (1 : Rat)) = N3.frac (-76742564575) (274877906944) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : ((198135342369 : Int) * 1 + (1 : Int) * 274877906944) * (274877906944 : Int) = (473013249313 : Int) * 274877906944 * 1 := rfl
  have hBridge13 : (q11EdgeS001G036082E0LogDown + (1 : Rat)) = N3.frac (473013249313) (274877906944) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (473013249313 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (473013249313 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (-76742564575 : Int) * 274877906944 * (473013249313 : Int) = (-76742564575 : Int) * 274877906944 * (473013249313 : Int) := rfl
  have hBridge19 : ((q11EdgeS001G036082E0LogDown - (1 : Rat)) / (q11EdgeS001G036082E0LogDown + (1 : Rat))) = N3.frac (-76742564575) (473013249313) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS001G036082E0LogDown = ((q11EdgeS001G036082E0LogDown - (1 : Rat)) / (q11EdgeS001G036082E0LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS001G036082E0LogDown = N3.frac (-76742564575) (473013249313) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS001G036082E0LogY = N3.frac (-76742564575) (473013249313) := rfl
  have hInt23 : (473013249313 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (473013249313 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (-76742564575 : Int) * 473013249313 = (-76742564575 : Int) * 473013249313 := rfl
  have hBridge26 : logCoordinate q11EdgeS001G036082E0LogDown = q11EdgeS001G036082E0LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS001G036082E0LogH0 : Rat := ((392031562131846636181046405958297574459250226794690708867556740207157265310800221690801323087456564770417321658558852732 : Rat) / 388567337494502035102627273950089383899945910151724803174184931632143716625473365317278825098107464547071352150407578357)
def q11EdgeS001G036082E0LogH1 : Rat := ((588211389435457798111019655622523210007082690745521140802373197256242575458022205666162472081351 : Rat) / 1736679509178521976418098881402040439057866231291924863392105872915632119545056556732677550256053)
def q11EdgeS001G036082E0LogH2 : Rat := ((7910980863042497661448041890314041264724811011369501220476319408848719712 : Rat) / 38809949094643436741425694191158428365646067209156266451230027720633114185)
def q11EdgeS001G036082E0LogH3 : Rat := ((5059615830155889803450218053269885294481238166639 : Rat) / 34691769915366320635915706262738776394337545713973)
def q11EdgeS001G036082E0LogH4 : Rat := ((2514161665239997649067284 : Rat) / 22150411868538587202224931)
def q11EdgeS001G036082E0LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS001G036082E0LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS001G036082E0LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS001G036082E0LogP1 : Rat := ((5889421217548044930625 : Rat) / 223741534025642294971969)
def q11EdgeS001G036082E0LogP2 : Rat := ((34685282277705095973884689387233761062890625 : Rat) / 50060274048147648825275189412321466658495736961)
def q11EdgeS001G036082E0LogP3 : Rat := ((204276237382959571417211198895845842749472718567760343840087890625 : Rat) / 11200562509276605120180575524143846570172025168587667085492071492246209)
def q11EdgeS001G036082E0LogP4 : Rat := ((1203068806684083210502630503621726723879837155785967056485827245193117504736480712890625 : Rat) / 2506031037775644987616304302167446521007021978776226354101162875780132928636445247810501515521)
def q11EdgeS001G036082E0LogP5 : Rat := ((7085378956255446836823949241732834115531191537422242578209686070457318143656724452020109956593418121337890625 : Rat) / 560703228707795144448235604545583526551148499497438388418737275082458465549023615176448521065090136431560392713430849)
def q11EdgeS001G036082E0LogP6 : Rat := ((41728781159339249491139354829457972043074821093416330028979067043367534907357776736513837425156328028625765068540632724761962890625 : Rat) / 125452600524212640958860497444047295062916396243302724675461535580674382842619620602823280029650870045920335265338217844142940924008274871681)
theorem q11EdgeS001G036082E0LogH6_exact : hsum (q11EdgeS001G036082E0LogY ^ 2) 6 0 = q11EdgeS001G036082E0LogH6 := by
  have hBridge1 : q11EdgeS001G036082E0LogY = N3.frac (-76742564575) (473013249313) := rfl
  have hInt2 : (473013249313 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (473013249313 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (223741534025642294971969 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-76742564575 : Int) * (-76742564575 : Int) * (223741534025642294971969 : Int) = (5889421217548044930625 : Int) * 473013249313 * 473013249313 := rfl
  have hBridge6 : (q11EdgeS001G036082E0LogY * q11EdgeS001G036082E0LogY) = N3.frac (5889421217548044930625) (223741534025642294971969) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G036082E0LogY ^ 2) = (q11EdgeS001G036082E0LogY * q11EdgeS001G036082E0LogY) := pow_two q11EdgeS001G036082E0LogY
  have hBridge8 : (q11EdgeS001G036082E0LogY ^ 2) = N3.frac (5889421217548044930625) (223741534025642294971969) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G036082E0LogH6 = N3.frac (0) (1) := rfl
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge14 : (0 : Rat) = q11EdgeS001G036082E0LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS001G036082E0LogH5_exact : hsum (q11EdgeS001G036082E0LogY ^ 2) 5 1 = q11EdgeS001G036082E0LogH5 := by
  have hBridge1 : q11EdgeS001G036082E0LogY = N3.frac (-76742564575) (473013249313) := rfl
  have hInt2 : (473013249313 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (473013249313 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (223741534025642294971969 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-76742564575 : Int) * (-76742564575 : Int) * (223741534025642294971969 : Int) = (5889421217548044930625 : Int) * 473013249313 * 473013249313 := rfl
  have hBridge6 : (q11EdgeS001G036082E0LogY * q11EdgeS001G036082E0LogY) = N3.frac (5889421217548044930625) (223741534025642294971969) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G036082E0LogY ^ 2) = (q11EdgeS001G036082E0LogY * q11EdgeS001G036082E0LogY) := pow_two q11EdgeS001G036082E0LogY
  have hBridge8 : (q11EdgeS001G036082E0LogY ^ 2) = N3.frac (5889421217548044930625) (223741534025642294971969) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G036082E0LogH5 = N3.frac (1) (11) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G036082E0LogH6 = N3.frac (0) (1) := rfl
  have hInt19 : (223741534025642294971969 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (5889421217548044930625 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 223741534025642294971969 * 1 := rfl
  have hBridge23 : ((q11EdgeS001G036082E0LogY ^ 2) * q11EdgeS001G036082E0LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS001G036082E0LogY ^ 2) * q11EdgeS001G036082E0LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS001G036082E0LogY ^ 2) * q11EdgeS001G036082E0LogH6)) = q11EdgeS001G036082E0LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G036082E0LogY ^ 2) 5 0 q11EdgeS001G036082E0LogH6 q11EdgeS001G036082E0LogH5 q11EdgeS001G036082E0LogH6_exact hBridge32
theorem q11EdgeS001G036082E0LogH4_exact : hsum (q11EdgeS001G036082E0LogY ^ 2) 4 2 = q11EdgeS001G036082E0LogH4 := by
  have hBridge1 : q11EdgeS001G036082E0LogY = N3.frac (-76742564575) (473013249313) := rfl
  have hInt2 : (473013249313 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (473013249313 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (223741534025642294971969 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-76742564575 : Int) * (-76742564575 : Int) * (223741534025642294971969 : Int) = (5889421217548044930625 : Int) * 473013249313 * 473013249313 := rfl
  have hBridge6 : (q11EdgeS001G036082E0LogY * q11EdgeS001G036082E0LogY) = N3.frac (5889421217548044930625) (223741534025642294971969) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G036082E0LogY ^ 2) = (q11EdgeS001G036082E0LogY * q11EdgeS001G036082E0LogY) := pow_two q11EdgeS001G036082E0LogY
  have hBridge8 : (q11EdgeS001G036082E0LogY ^ 2) = N3.frac (5889421217548044930625) (223741534025642294971969) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G036082E0LogH4 = N3.frac (2514161665239997649067284) (22150411868538587202224931) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G036082E0LogH5 = N3.frac (1) (11) := rfl
  have hInt19 : (223741534025642294971969 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (2461156874282065244691659 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (5889421217548044930625 : Int) * (1 : Int) * (2461156874282065244691659 : Int) = (5889421217548044930625 : Int) * 223741534025642294971969 * 11 := rfl
  have hBridge23 : ((q11EdgeS001G036082E0LogY ^ 2) * q11EdgeS001G036082E0LogH5) = N3.frac (5889421217548044930625) (2461156874282065244691659) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (2461156874282065244691659 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (22150411868538587202224931 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 2461156874282065244691659 + (5889421217548044930625 : Int) * 9) * (22150411868538587202224931 : Int) = (2514161665239997649067284 : Int) * 9 * 2461156874282065244691659 := rfl
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS001G036082E0LogY ^ 2) * q11EdgeS001G036082E0LogH5)) = N3.frac (2514161665239997649067284) (22150411868538587202224931) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (22150411868538587202224931 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (22150411868538587202224931 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (2514161665239997649067284 : Int) * 22150411868538587202224931 = (2514161665239997649067284 : Int) * 22150411868538587202224931 := rfl
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS001G036082E0LogY ^ 2) * q11EdgeS001G036082E0LogH5)) = q11EdgeS001G036082E0LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G036082E0LogY ^ 2) 4 1 q11EdgeS001G036082E0LogH5 q11EdgeS001G036082E0LogH4 q11EdgeS001G036082E0LogH5_exact hBridge32
theorem q11EdgeS001G036082E0LogH3_exact : hsum (q11EdgeS001G036082E0LogY ^ 2) 3 3 = q11EdgeS001G036082E0LogH3 := by
  have hBridge1 : q11EdgeS001G036082E0LogY = N3.frac (-76742564575) (473013249313) := rfl
  have hInt2 : (473013249313 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (473013249313 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (223741534025642294971969 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-76742564575 : Int) * (-76742564575 : Int) * (223741534025642294971969 : Int) = (5889421217548044930625 : Int) * 473013249313 * 473013249313 := rfl
  have hBridge6 : (q11EdgeS001G036082E0LogY * q11EdgeS001G036082E0LogY) = N3.frac (5889421217548044930625) (223741534025642294971969) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G036082E0LogY ^ 2) = (q11EdgeS001G036082E0LogY * q11EdgeS001G036082E0LogY) := pow_two q11EdgeS001G036082E0LogY
  have hBridge8 : (q11EdgeS001G036082E0LogY ^ 2) = N3.frac (5889421217548044930625) (223741534025642294971969) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G036082E0LogH3 = N3.frac (5059615830155889803450218053269885294481238166639) (34691769915366320635915706262738776394337545713973) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G036082E0LogH4 = N3.frac (2514161665239997649067284) (22150411868538587202224931) := rfl
  have hInt19 : (223741534025642294971969 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (22150411868538587202224931 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (4955967130766617233702243751819825199191077959139 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (5889421217548044930625 : Int) * (2514161665239997649067284 : Int) * (4955967130766617233702243751819825199191077959139 : Int) = (14806957055610367106853471635722870755737172500 : Int) * 223741534025642294971969 * 22150411868538587202224931 := rfl
  have hBridge23 : ((q11EdgeS001G036082E0LogY ^ 2) * q11EdgeS001G036082E0LogH4) = N3.frac (14806957055610367106853471635722870755737172500) (4955967130766617233702243751819825199191077959139) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (4955967130766617233702243751819825199191077959139 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (34691769915366320635915706262738776394337545713973 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 4955967130766617233702243751819825199191077959139 + (14806957055610367106853471635722870755737172500 : Int) * 7) * (34691769915366320635915706262738776394337545713973 : Int) = (5059615830155889803450218053269885294481238166639 : Int) * 7 * 4955967130766617233702243751819825199191077959139 := rfl
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS001G036082E0LogY ^ 2) * q11EdgeS001G036082E0LogH4)) = N3.frac (5059615830155889803450218053269885294481238166639) (34691769915366320635915706262738776394337545713973) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (34691769915366320635915706262738776394337545713973 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (34691769915366320635915706262738776394337545713973 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (5059615830155889803450218053269885294481238166639 : Int) * 34691769915366320635915706262738776394337545713973 = (5059615830155889803450218053269885294481238166639 : Int) * 34691769915366320635915706262738776394337545713973 := rfl
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS001G036082E0LogY ^ 2) * q11EdgeS001G036082E0LogH4)) = q11EdgeS001G036082E0LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G036082E0LogY ^ 2) 3 2 q11EdgeS001G036082E0LogH4 q11EdgeS001G036082E0LogH3 q11EdgeS001G036082E0LogH4_exact hBridge32
theorem q11EdgeS001G036082E0LogH2_exact : hsum (q11EdgeS001G036082E0LogY ^ 2) 2 4 = q11EdgeS001G036082E0LogH2 := by
  have hBridge1 : q11EdgeS001G036082E0LogY = N3.frac (-76742564575) (473013249313) := rfl
  have hInt2 : (473013249313 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (473013249313 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (223741534025642294971969 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-76742564575 : Int) * (-76742564575 : Int) * (223741534025642294971969 : Int) = (5889421217548044930625 : Int) * 473013249313 * 473013249313 := rfl
  have hBridge6 : (q11EdgeS001G036082E0LogY * q11EdgeS001G036082E0LogY) = N3.frac (5889421217548044930625) (223741534025642294971969) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G036082E0LogY ^ 2) = (q11EdgeS001G036082E0LogY * q11EdgeS001G036082E0LogY) := pow_two q11EdgeS001G036082E0LogY
  have hBridge8 : (q11EdgeS001G036082E0LogY ^ 2) = N3.frac (5889421217548044930625) (223741534025642294971969) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G036082E0LogH2 = N3.frac (7910980863042497661448041890314041264724811011369501220476319408848719712) (38809949094643436741425694191158428365646067209156266451230027720633114185) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G036082E0LogH3 = N3.frac (5059615830155889803450218053269885294481238166639) (34691769915366320635915706262738776394337545713973) := rfl
  have hInt19 : (223741534025642294971969 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (34691769915366320635915706262738776394337545713973 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (7761989818928687348285138838231685673129213441831253290246005544126622837 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (5889421217548044930625 : Int) * (5059615830155889803450218053269885294481238166639 : Int) * (7761989818928687348285138838231685673129213441831253290246005544126622837 : Int) = (29798208822762062632580610416471118319119513907649586046062772944419375 : Int) * 223741534025642294971969 * 34691769915366320635915706262738776394337545713973 := rfl
  have hBridge23 : ((q11EdgeS001G036082E0LogY ^ 2) * q11EdgeS001G036082E0LogH3) = N3.frac (29798208822762062632580610416471118319119513907649586046062772944419375) (7761989818928687348285138838231685673129213441831253290246005544126622837) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (7761989818928687348285138838231685673129213441831253290246005544126622837 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (38809949094643436741425694191158428365646067209156266451230027720633114185 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 7761989818928687348285138838231685673129213441831253290246005544126622837 + (29798208822762062632580610416471118319119513907649586046062772944419375 : Int) * 5) * (38809949094643436741425694191158428365646067209156266451230027720633114185 : Int) = (7910980863042497661448041890314041264724811011369501220476319408848719712 : Int) * 5 * 7761989818928687348285138838231685673129213441831253290246005544126622837 := rfl
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS001G036082E0LogY ^ 2) * q11EdgeS001G036082E0LogH3)) = N3.frac (7910980863042497661448041890314041264724811011369501220476319408848719712) (38809949094643436741425694191158428365646067209156266451230027720633114185) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (38809949094643436741425694191158428365646067209156266451230027720633114185 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (38809949094643436741425694191158428365646067209156266451230027720633114185 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (7910980863042497661448041890314041264724811011369501220476319408848719712 : Int) * 38809949094643436741425694191158428365646067209156266451230027720633114185 = (7910980863042497661448041890314041264724811011369501220476319408848719712 : Int) * 38809949094643436741425694191158428365646067209156266451230027720633114185 := rfl
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS001G036082E0LogY ^ 2) * q11EdgeS001G036082E0LogH3)) = q11EdgeS001G036082E0LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G036082E0LogY ^ 2) 2 3 q11EdgeS001G036082E0LogH3 q11EdgeS001G036082E0LogH2 q11EdgeS001G036082E0LogH3_exact hBridge32
theorem q11EdgeS001G036082E0LogH1_exact : hsum (q11EdgeS001G036082E0LogY ^ 2) 1 5 = q11EdgeS001G036082E0LogH1 := by
  have hBridge1 : q11EdgeS001G036082E0LogY = N3.frac (-76742564575) (473013249313) := rfl
  have hInt2 : (473013249313 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (473013249313 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (223741534025642294971969 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-76742564575 : Int) * (-76742564575 : Int) * (223741534025642294971969 : Int) = (5889421217548044930625 : Int) * 473013249313 * 473013249313 := rfl
  have hBridge6 : (q11EdgeS001G036082E0LogY * q11EdgeS001G036082E0LogY) = N3.frac (5889421217548044930625) (223741534025642294971969) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G036082E0LogY ^ 2) = (q11EdgeS001G036082E0LogY * q11EdgeS001G036082E0LogY) := pow_two q11EdgeS001G036082E0LogY
  have hBridge8 : (q11EdgeS001G036082E0LogY ^ 2) = N3.frac (5889421217548044930625) (223741534025642294971969) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G036082E0LogH1 = N3.frac (588211389435457798111019655622523210007082690745521140802373197256242575458022205666162472081351) (1736679509178521976418098881402040439057866231291924863392105872915632119545056556732677550256053) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G036082E0LogH2 = N3.frac (7910980863042497661448041890314041264724811011369501220476319408848719712) (38809949094643436741425694191158428365646067209156266451230027720633114185) := rfl
  have hInt19 : (223741534025642294971969 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (38809949094643436741425694191158428365646067209156266451230027720633114185 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1736679509178521976418098881402040439057866231291924863392105872915632119545056556732677550256053 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (5889421217548044930625 : Int) * (7910980863042497661448041890314041264724811011369501220476319408848719712 : Int) * (1736679509178521976418098881402040439057866231291924863392105872915632119545056556732677550256053 : Int) = (9318219709283805971653361821843063654460613648212853005004572951031868943003353421936621996000 : Int) * 223741534025642294971969 * 38809949094643436741425694191158428365646067209156266451230027720633114185 := rfl
  have hBridge23 : ((q11EdgeS001G036082E0LogY ^ 2) * q11EdgeS001G036082E0LogH2) = N3.frac (9318219709283805971653361821843063654460613648212853005004572951031868943003353421936621996000) (1736679509178521976418098881402040439057866231291924863392105872915632119545056556732677550256053) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1736679509178521976418098881402040439057866231291924863392105872915632119545056556732677550256053 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1736679509178521976418098881402040439057866231291924863392105872915632119545056556732677550256053 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1736679509178521976418098881402040439057866231291924863392105872915632119545056556732677550256053 + (9318219709283805971653361821843063654460613648212853005004572951031868943003353421936621996000 : Int) * 3) * (1736679509178521976418098881402040439057866231291924863392105872915632119545056556732677550256053 : Int) = (588211389435457798111019655622523210007082690745521140802373197256242575458022205666162472081351 : Int) * 3 * 1736679509178521976418098881402040439057866231291924863392105872915632119545056556732677550256053 := rfl
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS001G036082E0LogY ^ 2) * q11EdgeS001G036082E0LogH2)) = N3.frac (588211389435457798111019655622523210007082690745521140802373197256242575458022205666162472081351) (1736679509178521976418098881402040439057866231291924863392105872915632119545056556732677550256053) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (1736679509178521976418098881402040439057866231291924863392105872915632119545056556732677550256053 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (1736679509178521976418098881402040439057866231291924863392105872915632119545056556732677550256053 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (588211389435457798111019655622523210007082690745521140802373197256242575458022205666162472081351 : Int) * 1736679509178521976418098881402040439057866231291924863392105872915632119545056556732677550256053 = (588211389435457798111019655622523210007082690745521140802373197256242575458022205666162472081351 : Int) * 1736679509178521976418098881402040439057866231291924863392105872915632119545056556732677550256053 := rfl
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS001G036082E0LogY ^ 2) * q11EdgeS001G036082E0LogH2)) = q11EdgeS001G036082E0LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G036082E0LogY ^ 2) 1 4 q11EdgeS001G036082E0LogH2 q11EdgeS001G036082E0LogH1 q11EdgeS001G036082E0LogH2_exact hBridge32
theorem q11EdgeS001G036082E0LogH0_exact : hsum (q11EdgeS001G036082E0LogY ^ 2) 0 6 = q11EdgeS001G036082E0LogH0 := by
  have hBridge1 : q11EdgeS001G036082E0LogY = N3.frac (-76742564575) (473013249313) := rfl
  have hInt2 : (473013249313 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (473013249313 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (223741534025642294971969 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-76742564575 : Int) * (-76742564575 : Int) * (223741534025642294971969 : Int) = (5889421217548044930625 : Int) * 473013249313 * 473013249313 := rfl
  have hBridge6 : (q11EdgeS001G036082E0LogY * q11EdgeS001G036082E0LogY) = N3.frac (5889421217548044930625) (223741534025642294971969) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G036082E0LogY ^ 2) = (q11EdgeS001G036082E0LogY * q11EdgeS001G036082E0LogY) := pow_two q11EdgeS001G036082E0LogY
  have hBridge8 : (q11EdgeS001G036082E0LogY ^ 2) = N3.frac (5889421217548044930625) (223741534025642294971969) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G036082E0LogH0 = N3.frac (392031562131846636181046405958297574459250226794690708867556740207157265310800221690801323087456564770417321658558852732) (388567337494502035102627273950089383899945910151724803174184931632143716625473365317278825098107464547071352150407578357) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G036082E0LogH1 = N3.frac (588211389435457798111019655622523210007082690745521140802373197256242575458022205666162472081351) (1736679509178521976418098881402040439057866231291924863392105872915632119545056556732677550256053) := rfl
  have hInt19 : (223741534025642294971969 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1736679509178521976418098881402040439057866231291924863392105872915632119545056556732677550256053 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (388567337494502035102627273950089383899945910151724803174184931632143716625473365317278825098107464547071352150407578357 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (5889421217548044930625 : Int) * (588211389435457798111019655622523210007082690745521140802373197256242575458022205666162472081351 : Int) * (388567337494502035102627273950089383899945910151724803174184931632143716625473365317278825098107464547071352150407578357 : Int) = (3464224637344601078419132008208190559304316642965905693371808575013548685326856373522497989349100223345969508151274375 : Int) * 223741534025642294971969 * 1736679509178521976418098881402040439057866231291924863392105872915632119545056556732677550256053 := rfl
  have hBridge23 : ((q11EdgeS001G036082E0LogY ^ 2) * q11EdgeS001G036082E0LogH1) = N3.frac (3464224637344601078419132008208190559304316642965905693371808575013548685326856373522497989349100223345969508151274375) (388567337494502035102627273950089383899945910151724803174184931632143716625473365317278825098107464547071352150407578357) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (388567337494502035102627273950089383899945910151724803174184931632143716625473365317278825098107464547071352150407578357 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (388567337494502035102627273950089383899945910151724803174184931632143716625473365317278825098107464547071352150407578357 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 388567337494502035102627273950089383899945910151724803174184931632143716625473365317278825098107464547071352150407578357 + (3464224637344601078419132008208190559304316642965905693371808575013548685326856373522497989349100223345969508151274375 : Int) * 1) * (388567337494502035102627273950089383899945910151724803174184931632143716625473365317278825098107464547071352150407578357 : Int) = (392031562131846636181046405958297574459250226794690708867556740207157265310800221690801323087456564770417321658558852732 : Int) * 1 * 388567337494502035102627273950089383899945910151724803174184931632143716625473365317278825098107464547071352150407578357 := rfl
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS001G036082E0LogY ^ 2) * q11EdgeS001G036082E0LogH1)) = N3.frac (392031562131846636181046405958297574459250226794690708867556740207157265310800221690801323087456564770417321658558852732) (388567337494502035102627273950089383899945910151724803174184931632143716625473365317278825098107464547071352150407578357) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (388567337494502035102627273950089383899945910151724803174184931632143716625473365317278825098107464547071352150407578357 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (388567337494502035102627273950089383899945910151724803174184931632143716625473365317278825098107464547071352150407578357 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (392031562131846636181046405958297574459250226794690708867556740207157265310800221690801323087456564770417321658558852732 : Int) * 388567337494502035102627273950089383899945910151724803174184931632143716625473365317278825098107464547071352150407578357 = (392031562131846636181046405958297574459250226794690708867556740207157265310800221690801323087456564770417321658558852732 : Int) * 388567337494502035102627273950089383899945910151724803174184931632143716625473365317278825098107464547071352150407578357 := rfl
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS001G036082E0LogY ^ 2) * q11EdgeS001G036082E0LogH1)) = q11EdgeS001G036082E0LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G036082E0LogY ^ 2) 0 5 q11EdgeS001G036082E0LogH1 q11EdgeS001G036082E0LogH0 q11EdgeS001G036082E0LogH1_exact hBridge32
theorem q11EdgeS001G036082E0LogP0_exact : (q11EdgeS001G036082E0LogY ^ 2) ^ (0 : Nat) = q11EdgeS001G036082E0LogP0 := by
  have hBridge1 : q11EdgeS001G036082E0LogP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS001G036082E0LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS001G036082E0LogP1_exact : (q11EdgeS001G036082E0LogY ^ 2) ^ (1 : Nat) = q11EdgeS001G036082E0LogP1 := by
  have hBridge1 : q11EdgeS001G036082E0LogP1 = N3.frac (5889421217548044930625) (223741534025642294971969) := rfl
  have hBridge2 : q11EdgeS001G036082E0LogP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS001G036082E0LogY = N3.frac (-76742564575) (473013249313) := rfl
  have hInt4 : (473013249313 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (473013249313 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (223741534025642294971969 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-76742564575 : Int) * (-76742564575 : Int) * (223741534025642294971969 : Int) = (5889421217548044930625 : Int) * 473013249313 * 473013249313 := rfl
  have hBridge8 : (q11EdgeS001G036082E0LogY * q11EdgeS001G036082E0LogY) = N3.frac (5889421217548044930625) (223741534025642294971969) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G036082E0LogY ^ 2) = (q11EdgeS001G036082E0LogY * q11EdgeS001G036082E0LogY) := pow_two q11EdgeS001G036082E0LogY
  have hBridge10 : (q11EdgeS001G036082E0LogY ^ 2) = N3.frac (5889421217548044930625) (223741534025642294971969) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (223741534025642294971969 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (223741534025642294971969 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) * (5889421217548044930625 : Int) * (223741534025642294971969 : Int) = (5889421217548044930625 : Int) * 1 * 223741534025642294971969 := rfl
  have hBridge15 : (q11EdgeS001G036082E0LogP0 * (q11EdgeS001G036082E0LogY ^ 2)) = N3.frac (5889421217548044930625) (223741534025642294971969) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (223741534025642294971969 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (223741534025642294971969 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (5889421217548044930625 : Int) * 223741534025642294971969 = (5889421217548044930625 : Int) * 223741534025642294971969 := rfl
  have hBridge19 : (q11EdgeS001G036082E0LogP0 * (q11EdgeS001G036082E0LogY ^ 2)) = q11EdgeS001G036082E0LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G036082E0LogY ^ 2) 0 q11EdgeS001G036082E0LogP0 q11EdgeS001G036082E0LogP1 q11EdgeS001G036082E0LogP0_exact hBridge19
theorem q11EdgeS001G036082E0LogP2_exact : (q11EdgeS001G036082E0LogY ^ 2) ^ (2 : Nat) = q11EdgeS001G036082E0LogP2 := by
  have hBridge1 : q11EdgeS001G036082E0LogP2 = N3.frac (34685282277705095973884689387233761062890625) (50060274048147648825275189412321466658495736961) := rfl
  have hBridge2 : q11EdgeS001G036082E0LogP1 = N3.frac (5889421217548044930625) (223741534025642294971969) := rfl
  have hBridge3 : q11EdgeS001G036082E0LogY = N3.frac (-76742564575) (473013249313) := rfl
  have hInt4 : (473013249313 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (473013249313 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (223741534025642294971969 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-76742564575 : Int) * (-76742564575 : Int) * (223741534025642294971969 : Int) = (5889421217548044930625 : Int) * 473013249313 * 473013249313 := rfl
  have hBridge8 : (q11EdgeS001G036082E0LogY * q11EdgeS001G036082E0LogY) = N3.frac (5889421217548044930625) (223741534025642294971969) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G036082E0LogY ^ 2) = (q11EdgeS001G036082E0LogY * q11EdgeS001G036082E0LogY) := pow_two q11EdgeS001G036082E0LogY
  have hBridge10 : (q11EdgeS001G036082E0LogY ^ 2) = N3.frac (5889421217548044930625) (223741534025642294971969) := hBridge9.trans hBridge8
  have hInt11 : (223741534025642294971969 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (223741534025642294971969 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (50060274048147648825275189412321466658495736961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5889421217548044930625 : Int) * (5889421217548044930625 : Int) * (50060274048147648825275189412321466658495736961 : Int) = (34685282277705095973884689387233761062890625 : Int) * 223741534025642294971969 * 223741534025642294971969 := rfl
  have hBridge15 : (q11EdgeS001G036082E0LogP1 * (q11EdgeS001G036082E0LogY ^ 2)) = N3.frac (34685282277705095973884689387233761062890625) (50060274048147648825275189412321466658495736961) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (50060274048147648825275189412321466658495736961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (50060274048147648825275189412321466658495736961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (34685282277705095973884689387233761062890625 : Int) * 50060274048147648825275189412321466658495736961 = (34685282277705095973884689387233761062890625 : Int) * 50060274048147648825275189412321466658495736961 := rfl
  have hBridge19 : (q11EdgeS001G036082E0LogP1 * (q11EdgeS001G036082E0LogY ^ 2)) = q11EdgeS001G036082E0LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G036082E0LogY ^ 2) 1 q11EdgeS001G036082E0LogP1 q11EdgeS001G036082E0LogP2 q11EdgeS001G036082E0LogP1_exact hBridge19
theorem q11EdgeS001G036082E0LogP3_exact : (q11EdgeS001G036082E0LogY ^ 2) ^ (3 : Nat) = q11EdgeS001G036082E0LogP3 := by
  have hBridge1 : q11EdgeS001G036082E0LogP3 = N3.frac (204276237382959571417211198895845842749472718567760343840087890625) (11200562509276605120180575524143846570172025168587667085492071492246209) := rfl
  have hBridge2 : q11EdgeS001G036082E0LogP2 = N3.frac (34685282277705095973884689387233761062890625) (50060274048147648825275189412321466658495736961) := rfl
  have hBridge3 : q11EdgeS001G036082E0LogY = N3.frac (-76742564575) (473013249313) := rfl
  have hInt4 : (473013249313 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (473013249313 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (223741534025642294971969 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-76742564575 : Int) * (-76742564575 : Int) * (223741534025642294971969 : Int) = (5889421217548044930625 : Int) * 473013249313 * 473013249313 := rfl
  have hBridge8 : (q11EdgeS001G036082E0LogY * q11EdgeS001G036082E0LogY) = N3.frac (5889421217548044930625) (223741534025642294971969) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G036082E0LogY ^ 2) = (q11EdgeS001G036082E0LogY * q11EdgeS001G036082E0LogY) := pow_two q11EdgeS001G036082E0LogY
  have hBridge10 : (q11EdgeS001G036082E0LogY ^ 2) = N3.frac (5889421217548044930625) (223741534025642294971969) := hBridge9.trans hBridge8
  have hInt11 : (50060274048147648825275189412321466658495736961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (223741534025642294971969 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (11200562509276605120180575524143846570172025168587667085492071492246209 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (34685282277705095973884689387233761062890625 : Int) * (5889421217548044930625 : Int) * (11200562509276605120180575524143846570172025168587667085492071492246209 : Int) = (204276237382959571417211198895845842749472718567760343840087890625 : Int) * 50060274048147648825275189412321466658495736961 * 223741534025642294971969 := rfl
  have hBridge15 : (q11EdgeS001G036082E0LogP2 * (q11EdgeS001G036082E0LogY ^ 2)) = N3.frac (204276237382959571417211198895845842749472718567760343840087890625) (11200562509276605120180575524143846570172025168587667085492071492246209) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (11200562509276605120180575524143846570172025168587667085492071492246209 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (11200562509276605120180575524143846570172025168587667085492071492246209 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (204276237382959571417211198895845842749472718567760343840087890625 : Int) * 11200562509276605120180575524143846570172025168587667085492071492246209 = (204276237382959571417211198895845842749472718567760343840087890625 : Int) * 11200562509276605120180575524143846570172025168587667085492071492246209 := rfl
  have hBridge19 : (q11EdgeS001G036082E0LogP2 * (q11EdgeS001G036082E0LogY ^ 2)) = q11EdgeS001G036082E0LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G036082E0LogY ^ 2) 2 q11EdgeS001G036082E0LogP2 q11EdgeS001G036082E0LogP3 q11EdgeS001G036082E0LogP2_exact hBridge19
theorem q11EdgeS001G036082E0LogP4_exact : (q11EdgeS001G036082E0LogY ^ 2) ^ (4 : Nat) = q11EdgeS001G036082E0LogP4 := by
  have hBridge1 : q11EdgeS001G036082E0LogP4 = N3.frac (1203068806684083210502630503621726723879837155785967056485827245193117504736480712890625) (2506031037775644987616304302167446521007021978776226354101162875780132928636445247810501515521) := rfl
  have hBridge2 : q11EdgeS001G036082E0LogP3 = N3.frac (204276237382959571417211198895845842749472718567760343840087890625) (11200562509276605120180575524143846570172025168587667085492071492246209) := rfl
  have hBridge3 : q11EdgeS001G036082E0LogY = N3.frac (-76742564575) (473013249313) := rfl
  have hInt4 : (473013249313 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (473013249313 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (223741534025642294971969 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-76742564575 : Int) * (-76742564575 : Int) * (223741534025642294971969 : Int) = (5889421217548044930625 : Int) * 473013249313 * 473013249313 := rfl
  have hBridge8 : (q11EdgeS001G036082E0LogY * q11EdgeS001G036082E0LogY) = N3.frac (5889421217548044930625) (223741534025642294971969) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G036082E0LogY ^ 2) = (q11EdgeS001G036082E0LogY * q11EdgeS001G036082E0LogY) := pow_two q11EdgeS001G036082E0LogY
  have hBridge10 : (q11EdgeS001G036082E0LogY ^ 2) = N3.frac (5889421217548044930625) (223741534025642294971969) := hBridge9.trans hBridge8
  have hInt11 : (11200562509276605120180575524143846570172025168587667085492071492246209 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (223741534025642294971969 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2506031037775644987616304302167446521007021978776226354101162875780132928636445247810501515521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (204276237382959571417211198895845842749472718567760343840087890625 : Int) * (5889421217548044930625 : Int) * (2506031037775644987616304302167446521007021978776226354101162875780132928636445247810501515521 : Int) = (1203068806684083210502630503621726723879837155785967056485827245193117504736480712890625 : Int) * 11200562509276605120180575524143846570172025168587667085492071492246209 * 223741534025642294971969 := rfl
  have hBridge15 : (q11EdgeS001G036082E0LogP3 * (q11EdgeS001G036082E0LogY ^ 2)) = N3.frac (1203068806684083210502630503621726723879837155785967056485827245193117504736480712890625) (2506031037775644987616304302167446521007021978776226354101162875780132928636445247810501515521) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (2506031037775644987616304302167446521007021978776226354101162875780132928636445247810501515521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (2506031037775644987616304302167446521007021978776226354101162875780132928636445247810501515521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1203068806684083210502630503621726723879837155785967056485827245193117504736480712890625 : Int) * 2506031037775644987616304302167446521007021978776226354101162875780132928636445247810501515521 = (1203068806684083210502630503621726723879837155785967056485827245193117504736480712890625 : Int) * 2506031037775644987616304302167446521007021978776226354101162875780132928636445247810501515521 := rfl
  have hBridge19 : (q11EdgeS001G036082E0LogP3 * (q11EdgeS001G036082E0LogY ^ 2)) = q11EdgeS001G036082E0LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G036082E0LogY ^ 2) 3 q11EdgeS001G036082E0LogP3 q11EdgeS001G036082E0LogP4 q11EdgeS001G036082E0LogP3_exact hBridge19
theorem q11EdgeS001G036082E0LogP5_exact : (q11EdgeS001G036082E0LogY ^ 2) ^ (5 : Nat) = q11EdgeS001G036082E0LogP5 := by
  have hBridge1 : q11EdgeS001G036082E0LogP5 = N3.frac (7085378956255446836823949241732834115531191537422242578209686070457318143656724452020109956593418121337890625) (560703228707795144448235604545583526551148499497438388418737275082458465549023615176448521065090136431560392713430849) := rfl
  have hBridge2 : q11EdgeS001G036082E0LogP4 = N3.frac (1203068806684083210502630503621726723879837155785967056485827245193117504736480712890625) (2506031037775644987616304302167446521007021978776226354101162875780132928636445247810501515521) := rfl
  have hBridge3 : q11EdgeS001G036082E0LogY = N3.frac (-76742564575) (473013249313) := rfl
  have hInt4 : (473013249313 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (473013249313 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (223741534025642294971969 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-76742564575 : Int) * (-76742564575 : Int) * (223741534025642294971969 : Int) = (5889421217548044930625 : Int) * 473013249313 * 473013249313 := rfl
  have hBridge8 : (q11EdgeS001G036082E0LogY * q11EdgeS001G036082E0LogY) = N3.frac (5889421217548044930625) (223741534025642294971969) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G036082E0LogY ^ 2) = (q11EdgeS001G036082E0LogY * q11EdgeS001G036082E0LogY) := pow_two q11EdgeS001G036082E0LogY
  have hBridge10 : (q11EdgeS001G036082E0LogY ^ 2) = N3.frac (5889421217548044930625) (223741534025642294971969) := hBridge9.trans hBridge8
  have hInt11 : (2506031037775644987616304302167446521007021978776226354101162875780132928636445247810501515521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (223741534025642294971969 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (560703228707795144448235604545583526551148499497438388418737275082458465549023615176448521065090136431560392713430849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1203068806684083210502630503621726723879837155785967056485827245193117504736480712890625 : Int) * (5889421217548044930625 : Int) * (560703228707795144448235604545583526551148499497438388418737275082458465549023615176448521065090136431560392713430849 : Int) = (7085378956255446836823949241732834115531191537422242578209686070457318143656724452020109956593418121337890625 : Int) * 2506031037775644987616304302167446521007021978776226354101162875780132928636445247810501515521 * 223741534025642294971969 := rfl
  have hBridge15 : (q11EdgeS001G036082E0LogP4 * (q11EdgeS001G036082E0LogY ^ 2)) = N3.frac (7085378956255446836823949241732834115531191537422242578209686070457318143656724452020109956593418121337890625) (560703228707795144448235604545583526551148499497438388418737275082458465549023615176448521065090136431560392713430849) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (560703228707795144448235604545583526551148499497438388418737275082458465549023615176448521065090136431560392713430849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (560703228707795144448235604545583526551148499497438388418737275082458465549023615176448521065090136431560392713430849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (7085378956255446836823949241732834115531191537422242578209686070457318143656724452020109956593418121337890625 : Int) * 560703228707795144448235604545583526551148499497438388418737275082458465549023615176448521065090136431560392713430849 = (7085378956255446836823949241732834115531191537422242578209686070457318143656724452020109956593418121337890625 : Int) * 560703228707795144448235604545583526551148499497438388418737275082458465549023615176448521065090136431560392713430849 := rfl
  have hBridge19 : (q11EdgeS001G036082E0LogP4 * (q11EdgeS001G036082E0LogY ^ 2)) = q11EdgeS001G036082E0LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G036082E0LogY ^ 2) 4 q11EdgeS001G036082E0LogP4 q11EdgeS001G036082E0LogP5 q11EdgeS001G036082E0LogP4_exact hBridge19
theorem q11EdgeS001G036082E0LogP6_exact : (q11EdgeS001G036082E0LogY ^ 2) ^ (6 : Nat) = q11EdgeS001G036082E0LogP6 := by
  have hBridge1 : q11EdgeS001G036082E0LogP6 = N3.frac (41728781159339249491139354829457972043074821093416330028979067043367534907357776736513837425156328028625765068540632724761962890625) (125452600524212640958860497444047295062916396243302724675461535580674382842619620602823280029650870045920335265338217844142940924008274871681) := rfl
  have hBridge2 : q11EdgeS001G036082E0LogP5 = N3.frac (7085378956255446836823949241732834115531191537422242578209686070457318143656724452020109956593418121337890625) (560703228707795144448235604545583526551148499497438388418737275082458465549023615176448521065090136431560392713430849) := rfl
  have hBridge3 : q11EdgeS001G036082E0LogY = N3.frac (-76742564575) (473013249313) := rfl
  have hInt4 : (473013249313 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (473013249313 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (223741534025642294971969 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-76742564575 : Int) * (-76742564575 : Int) * (223741534025642294971969 : Int) = (5889421217548044930625 : Int) * 473013249313 * 473013249313 := rfl
  have hBridge8 : (q11EdgeS001G036082E0LogY * q11EdgeS001G036082E0LogY) = N3.frac (5889421217548044930625) (223741534025642294971969) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G036082E0LogY ^ 2) = (q11EdgeS001G036082E0LogY * q11EdgeS001G036082E0LogY) := pow_two q11EdgeS001G036082E0LogY
  have hBridge10 : (q11EdgeS001G036082E0LogY ^ 2) = N3.frac (5889421217548044930625) (223741534025642294971969) := hBridge9.trans hBridge8
  have hInt11 : (560703228707795144448235604545583526551148499497438388418737275082458465549023615176448521065090136431560392713430849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (223741534025642294971969 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (125452600524212640958860497444047295062916396243302724675461535580674382842619620602823280029650870045920335265338217844142940924008274871681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7085378956255446836823949241732834115531191537422242578209686070457318143656724452020109956593418121337890625 : Int) * (5889421217548044930625 : Int) * (125452600524212640958860497444047295062916396243302724675461535580674382842619620602823280029650870045920335265338217844142940924008274871681 : Int) = (41728781159339249491139354829457972043074821093416330028979067043367534907357776736513837425156328028625765068540632724761962890625 : Int) * 560703228707795144448235604545583526551148499497438388418737275082458465549023615176448521065090136431560392713430849 * 223741534025642294971969 := rfl
  have hBridge15 : (q11EdgeS001G036082E0LogP5 * (q11EdgeS001G036082E0LogY ^ 2)) = N3.frac (41728781159339249491139354829457972043074821093416330028979067043367534907357776736513837425156328028625765068540632724761962890625) (125452600524212640958860497444047295062916396243302724675461535580674382842619620602823280029650870045920335265338217844142940924008274871681) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (125452600524212640958860497444047295062916396243302724675461535580674382842619620602823280029650870045920335265338217844142940924008274871681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (125452600524212640958860497444047295062916396243302724675461535580674382842619620602823280029650870045920335265338217844142940924008274871681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (41728781159339249491139354829457972043074821093416330028979067043367534907357776736513837425156328028625765068540632724761962890625 : Int) * 125452600524212640958860497444047295062916396243302724675461535580674382842619620602823280029650870045920335265338217844142940924008274871681 = (41728781159339249491139354829457972043074821093416330028979067043367534907357776736513837425156328028625765068540632724761962890625 : Int) * 125452600524212640958860497444047295062916396243302724675461535580674382842619620602823280029650870045920335265338217844142940924008274871681 := rfl
  have hBridge19 : (q11EdgeS001G036082E0LogP5 * (q11EdgeS001G036082E0LogY ^ 2)) = q11EdgeS001G036082E0LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G036082E0LogY ^ 2) 5 q11EdgeS001G036082E0LogP5 q11EdgeS001G036082E0LogP6 q11EdgeS001G036082E0LogP5_exact hBridge19
def q11EdgeS001G036082E0LogPositive : QI := ⟨((481603922027 : Rat) / 274877906944), ((963207844177 : Rat) / 549755813888)⟩
theorem q11EdgeS001G036082E0LogPositive_exact : logPos q11EdgeS001G036082E0LogArgument q11EdgeS001G036082E0LogK = q11EdgeS001G036082E0LogPositive := by
  refine q11LogPos082_exact q11EdgeS001G036082E0LogArgument q11EdgeS001G036082E0LogK q11EdgeS001G036082E0LogDown q11EdgeS001G036082E0LogUp q11EdgeS001G036082E0LogY q11EdgeS001G036082E0LogH0 q11EdgeS001G036082E0LogP6 q11EdgeS001G036082E0LogPositive
    q11EdgeS001G036082E0LogDown_exact q11EdgeS001G036082E0LogUp_exact q11EdgeS001G036082E0LogY_exact q11EdgeS001G036082E0LogH0_exact q11EdgeS001G036082E0LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G036082E0LogDown = N3.frac (198135342369) (274877906944) := rfl
  have hBridge5 : q11EdgeS001G036082E0LogUp = N3.frac (792541369477) (1099511627776) := rfl
  have hBridge6 : q11EdgeS001G036082E0LogY = N3.frac (-76742564575) (473013249313) := rfl
  have hBridge7 : q11EdgeS001G036082E0LogH0 = N3.frac (392031562131846636181046405958297574459250226794690708867556740207157265310800221690801323087456564770417321658558852732) (388567337494502035102627273950089383899945910151724803174184931632143716625473365317278825098107464547071352150407578357) := rfl
  have hBridge8 : q11EdgeS001G036082E0LogP6 = N3.frac (41728781159339249491139354829457972043074821093416330028979067043367534907357776736513837425156328028625765068540632724761962890625) (125452600524212640958860497444047295062916396243302724675461535580674382842619620602823280029650870045920335265338217844142940924008274871681) := rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : 0 < (274877906944 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 274877906943 rfl
  have hInt11 : (0 : Int) * 274877906944 < (198135342369 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 198135342368 rfl
  have hBridge12 : (0 : Rat) < q11EdgeS001G036082E0LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (473013249313 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 473013249312 rfl
  have hInt14 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt15 : (-76742564575 : Int) * 1 < (0 : Int) * 473013249313 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 76742564574 rfl
  have hBridge16 : q11EdgeS001G036082E0LogY < (0 : Rat) := by simpa only [hBridge6, hBridge1] using N3.lt hInt13 hInt14 hInt15
  have hBridge17 : (-q11EdgeS001G036082E0LogY) = N3.frac (76742564575) (473013249313) := (congrArg (fun a : Rat => -a) hBridge6).trans (N3.neg (-76742564575) (473013249313))
  have hInt18 : (473013249313 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (388567337494502035102627273950089383899945910151724803174184931632143716625473365317278825098107464547071352150407578357 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (183797498885175503896784912274267180065299683045812501980796590831683055836811455995463136242866827812270170118720758535944223918741 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (-76742564575 : Int) * (392031562131846636181046405958297574459250226794690708867556740207157265310800221690801323087456564770417321658558852732 : Int) * (183797498885175503896784912274267180065299683045812501980796590831683055836811455995463136242866827812270170118720758535944223918741 : Int) = (-30085507472341365141120485200326316365004881235874946992420998257824265310294493458030636220534573794401421357080498857223425168900 : Int) * 473013249313 * 388567337494502035102627273950089383899945910151724803174184931632143716625473365317278825098107464547071352150407578357 := rfl
  have hBridge22 : (q11EdgeS001G036082E0LogY * q11EdgeS001G036082E0LogH0) = N3.frac (-30085507472341365141120485200326316365004881235874946992420998257824265310294493458030636220534573794401421357080498857223425168900) (183797498885175503896784912274267180065299683045812501980796590831683055836811455995463136242866827812270170118720758535944223918741) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (183797498885175503896784912274267180065299683045812501980796590831683055836811455995463136242866827812270170118720758535944223918741 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (183797498885175503896784912274267180065299683045812501980796590831683055836811455995463136242866827812270170118720758535944223918741 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (2 : Int) * (-30085507472341365141120485200326316365004881235874946992420998257824265310294493458030636220534573794401421357080498857223425168900 : Int) * (183797498885175503896784912274267180065299683045812501980796590831683055836811455995463136242866827812270170118720758535944223918741 : Int) = (-60171014944682730282240970400652632730009762471749893984841996515648530620588986916061272441069147588802842714160997714446850337800 : Int) * 1 * 183797498885175503896784912274267180065299683045812501980796590831683055836811455995463136242866827812270170118720758535944223918741 := rfl
  have hBridge27 : ((2 : Rat) * (q11EdgeS001G036082E0LogY * q11EdgeS001G036082E0LogH0)) = N3.frac (-60171014944682730282240970400652632730009762471749893984841996515648530620588986916061272441069147588802842714160997714446850337800) (183797498885175503896784912274267180065299683045812501980796590831683055836811455995463136242866827812270170118720758535944223918741) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge22).trans (N3.mul hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (473013249313 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (125452600524212640958860497444047295062916396243302724675461535580674382842619620602823280029650870045920335265338217844142940924008274871681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (59340742208723588430899635853888342447358547357108848313446284342963352076208444242228719508345661025378279303399972444378690292096956709153477936405153 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (76742564575 : Int) * (41728781159339249491139354829457972043074821093416330028979067043367534907357776736513837425156328028625765068540632724761962890625 : Int) * (59340742208723588430899635853888342447358547357108848313446284342963352076208444242228719508345661025378279303399972444378690292096956709153477936405153 : Int) = (3202373682756635718405797828323516531764214139318074814608437673898887373086470823830345928981111233206695224281258807891403138637542724609375 : Int) * 473013249313 * 125452600524212640958860497444047295062916396243302724675461535580674382842619620602823280029650870045920335265338217844142940924008274871681 := rfl
  have hBridge32 : ((-q11EdgeS001G036082E0LogY) * q11EdgeS001G036082E0LogP6) = N3.frac (3202373682756635718405797828323516531764214139318074814608437673898887373086470823830345928981111233206695224281258807891403138637542724609375) (59340742208723588430899635853888342447358547357108848313446284342963352076208444242228719508345661025378279303399972444378690292096956709153477936405153) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge8).trans (N3.mul hInt28 hInt29 hInt30 hInt31)
  have hInt33 : (473013249313 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (473013249313 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (223741534025642294971969 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (-76742564575 : Int) * (-76742564575 : Int) * (223741534025642294971969 : Int) = (5889421217548044930625 : Int) * 473013249313 * 473013249313 := rfl
  have hBridge37 : (q11EdgeS001G036082E0LogY * q11EdgeS001G036082E0LogY) = N3.frac (5889421217548044930625) (223741534025642294971969) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt33 hInt34 hInt35 hInt36)
  have hBridge38 : (q11EdgeS001G036082E0LogY ^ 2) = (q11EdgeS001G036082E0LogY * q11EdgeS001G036082E0LogY) := pow_two q11EdgeS001G036082E0LogY
  have hBridge39 : (q11EdgeS001G036082E0LogY ^ 2) = N3.frac (5889421217548044930625) (223741534025642294971969) := hBridge38.trans hBridge37
  have hInt40 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (223741534025642294971969 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : (223741534025642294971969 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt43 : ((1 : Int) * 223741534025642294971969 - (5889421217548044930625 : Int) * 1) * (223741534025642294971969 : Int) = (217852112808094250041344 : Int) * 1 * 223741534025642294971969 := rfl
  have hBridge44 : ((1 : Rat) - (q11EdgeS001G036082E0LogY ^ 2)) = N3.frac (217852112808094250041344) (223741534025642294971969) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge39).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (59340742208723588430899635853888342447358547357108848313446284342963352076208444242228719508345661025378279303399972444378690292096956709153477936405153 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (223741534025642294971969 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (57778749582942036126507188863545462565957056929309447332300202423843286841620710721368090668443293932391213637263056325870183747217864273231092832534528 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt48 : (217852112808094250041344 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (3202373682756635718405797828323516531764214139318074814608437673898887373086470823830345928981111233206695224281258807891403138637542724609375 : Int) * 223741534025642294971969 * (57778749582942036126507188863545462565957056929309447332300202423843286841620710721368090668443293932391213637263056325870183747217864273231092832534528 : Int) = (3202373682756635718405797828323516531764214139318074814608437673898887373086470823830345928981111233206695224281258807891403138637542724609375 : Int) * 59340742208723588430899635853888342447358547357108848313446284342963352076208444242228719508345661025378279303399972444378690292096956709153477936405153 * (217852112808094250041344 : Int) := rfl
  have hBridge50 : (((-q11EdgeS001G036082E0LogY) * q11EdgeS001G036082E0LogP6) / ((1 : Rat) - (q11EdgeS001G036082E0LogY ^ 2))) = N3.frac (3202373682756635718405797828323516531764214139318074814608437673898887373086470823830345928981111233206695224281258807891403138637542724609375) (57778749582942036126507188863545462565957056929309447332300202423843286841620710721368090668443293932391213637263056325870183747217864273231092832534528) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge32 hBridge44).trans (N3.div hInt45 hInt48 hInt46 hInt47 hInt49)
  have hInt51 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt52 : (57778749582942036126507188863545462565957056929309447332300202423843286841620710721368090668443293932391213637263056325870183747217864273231092832534528 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt53 : (28889374791471018063253594431772731282978528464654723666150101211921643420810355360684045334221646966195606818631528162935091873608932136615546416267264 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (2 : Int) * (3202373682756635718405797828323516531764214139318074814608437673898887373086470823830345928981111233206695224281258807891403138637542724609375 : Int) * (28889374791471018063253594431772731282978528464654723666150101211921643420810355360684045334221646966195606818631528162935091873608932136615546416267264 : Int) = (3202373682756635718405797828323516531764214139318074814608437673898887373086470823830345928981111233206695224281258807891403138637542724609375 : Int) * 1 * 57778749582942036126507188863545462565957056929309447332300202423843286841620710721368090668443293932391213637263056325870183747217864273231092832534528 := rfl
  have hBridge55 : ((2 : Rat) * (((-q11EdgeS001G036082E0LogY) * q11EdgeS001G036082E0LogP6) / ((1 : Rat) - (q11EdgeS001G036082E0LogY ^ 2)))) = N3.frac (3202373682756635718405797828323516531764214139318074814608437673898887373086470823830345928981111233206695224281258807891403138637542724609375) (28889374791471018063253594431772731282978528464654723666150101211921643420810355360684045334221646966195606818631528162935091873608932136615546416267264) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge50).trans (N3.mul hInt51 hInt52 hInt53 hInt54)
  have hInt56 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge57 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt56
  have hBridge58 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge60 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hBridge61 : (q11EdgeS001G036082E0LogK : Rat) = (3 : Rat) := by simp only [q11EdgeS001G036082E0LogK, Int.cast_ofNat]
  have hBridge62 : (q11EdgeS001G036082E0LogK : Rat) = N3.frac (3) (1) := hBridge61.trans hBridge60
  have hInt63 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt64 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt65 : (0 : Int) * 1 ≤ (3 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3 rfl
  have hBridge66 : (0 : Rat) ≤ (q11EdgeS001G036082E0LogK : Rat) := by simpa only [hBridge1, hBridge62] using N3.le hInt63 hInt64 hInt65
  have hInt67 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt68 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : ((792541369477 : Int) * 274877906944 - (198135342369 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 274877906944 := rfl
  have hBridge71 : (q11EdgeS001G036082E0LogUp - q11EdgeS001G036082E0LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt67 hInt68 hInt69 hInt70)
  have hInt72 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt73 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (792541369476 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (198135342369 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : (1 : Int) * 274877906944 * (792541369476 : Int) = (1 : Int) * 1099511627776 * (198135342369 : Int) := rfl
  have hBridge77 : ((q11EdgeS001G036082E0LogUp - q11EdgeS001G036082E0LogDown) / q11EdgeS001G036082E0LogDown) = N3.frac (1) (792541369476) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge71 hBridge4).trans (N3.div hInt72 hInt75 hInt73 hInt74 hInt76)
  have hInt78 : (183797498885175503896784912274267180065299683045812501980796590831683055836811455995463136242866827812270170118720758535944223918741 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt79 : (28889374791471018063253594431772731282978528464654723666150101211921643420810355360684045334221646966195606818631528162935091873608932136615546416267264 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt80 : (741493952981089463623508923748833436263115563926137907431185931105988847800799120924223830245022272132353908344875889515334024755962591506465691350859776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt81 : ((-60171014944682730282240970400652632730009762471749893984841996515648530620588986916061272441069147588802842714160997714446850337800 : Int) * 28889374791471018063253594431772731282978528464654723666150101211921643420810355360684045334221646966195606818631528162935091873608932136615546416267264 - (3202373682756635718405797828323516531764214139318074814608437673898887373086470823830345928981111233206695224281258807891403138637542724609375 : Int) * 183797498885175503896784912274267180065299683045812501980796590831683055836811455995463136242866827812270170118720758535944223918741) * (741493952981089463623508923748833436263115563926137907431185931105988847800799120924223830245022272132353908344875889515334024755962591506465691350859776 : Int) = (-242747828517500686706724841808793816752331590460028323747132907540192596687791842631333856938799014448098264311569808515788972630685965960082637901381425 : Int) * 183797498885175503896784912274267180065299683045812501980796590831683055836811455995463136242866827812270170118720758535944223918741 * 28889374791471018063253594431772731282978528464654723666150101211921643420810355360684045334221646966195606818631528162935091873608932136615546416267264 := rfl
  have hBridge82 : (((2 : Rat) * (q11EdgeS001G036082E0LogY * q11EdgeS001G036082E0LogH0)) - ((2 : Rat) * (((-q11EdgeS001G036082E0LogY) * q11EdgeS001G036082E0LogP6) / ((1 : Rat) - (q11EdgeS001G036082E0LogY ^ 2))))) = N3.frac (-242747828517500686706724841808793816752331590460028323747132907540192596687791842631333856938799014448098264311569808515788972630685965960082637901381425) (741493952981089463623508923748833436263115563926137907431185931105988847800799120924223830245022272132353908344875889515334024755962591506465691350859776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge27 hBridge55).trans (N3.sub hInt78 hInt79 hInt80 hInt81)
  have hInt83 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt84 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt85 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt86 : (3 : Int) * (693147180559945309417 : Int) * (1000000000000000000000 : Int) = (2079441541679835928251 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge87 : ((q11EdgeS001G036082E0LogK : Rat) * L2.lo) = N3.frac (2079441541679835928251) (1000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge58).trans (N3.mul hInt83 hInt84 hInt85 hInt86)
  have hInt88 : (741493952981089463623508923748833436263115563926137907431185931105988847800799120924223830245022272132353908344875889515334024755962591506465691350859776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt90 : (353571869364304286777262174486557691699559957469052270618050542405123161220931587659942546007643829408814386532247490651766788843137069466812940288000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt91 : ((-242747828517500686706724841808793816752331590460028323747132907540192596687791842631333856938799014448098264311569808515788972630685965960082637901381425 : Int) * 1000000000000000000000 + (2079441541679835928251 : Int) * 741493952981089463623508923748833436263115563926137907431185931105988847800799120924223830245022272132353908344875889515334024755962591506465691350859776) * (353571869364304286777262174486557691699559957469052270618050542405123161220931587659942546007643829408814386532247490651766788843137069466812940288000000000000000000000 : Int) = (619480848415265923121838713917968639405029715143177562110471253774778216214717867767662868102997308426115259152288255234245982325378160228142515625338759912562863323163 : Int) * 741493952981089463623508923748833436263115563926137907431185931105988847800799120924223830245022272132353908344875889515334024755962591506465691350859776 * 1000000000000000000000 := rfl
  have hBridge92 : ((((2 : Rat) * (q11EdgeS001G036082E0LogY * q11EdgeS001G036082E0LogH0)) - ((2 : Rat) * (((-q11EdgeS001G036082E0LogY) * q11EdgeS001G036082E0LogP6) / ((1 : Rat) - (q11EdgeS001G036082E0LogY ^ 2))))) + ((q11EdgeS001G036082E0LogK : Rat) * L2.lo)) = N3.frac (619480848415265923121838713917968639405029715143177562110471253774778216214717867767662868102997308426115259152288255234245982325378160228142515625338759912562863323163) (353571869364304286777262174486557691699559957469052270618050542405123161220931587659942546007643829408814386532247490651766788843137069466812940288000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge82 hBridge87).trans (N3.add hInt88 hInt89 hInt90 hInt91)
  have hInt93 : (183797498885175503896784912274267180065299683045812501980796590831683055836811455995463136242866827812270170118720758535944223918741 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (28889374791471018063253594431772731282978528464654723666150101211921643420810355360684045334221646966195606818631528162935091873608932136615546416267264 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt95 : (2224481858943268390870526771246500308789346691778413722293557793317966543402397362772671490735066816397061725034627668546002074267887774519397074052579328 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt96 : ((-60171014944682730282240970400652632730009762471749893984841996515648530620588986916061272441069147588802842714160997714446850337800 : Int) * 28889374791471018063253594431772731282978528464654723666150101211921643420810355360684045334221646966195606818631528162935091873608932136615546416267264 + (3202373682756635718405797828323516531764214139318074814608437673898887373086470823830345928981111233206695224281258807891403138637542724609375 : Int) * 183797498885175503896784912274267180065299683045812501980796590831683055836811455995463136242866827812270170118720758535944223918741) * (2224481858943268390870526771246500308789346691778413722293557793317966543402397362772671490735066816397061725034627668546002074267887774519397074052579328 : Int) = (-728243485059336512975652624791888584695173225488395993786415201170878388282946872438685063946523770281203663020878361008053061476781814530066334114300525 : Int) * 183797498885175503896784912274267180065299683045812501980796590831683055836811455995463136242866827812270170118720758535944223918741 * 28889374791471018063253594431772731282978528464654723666150101211921643420810355360684045334221646966195606818631528162935091873608932136615546416267264 := rfl
  have hBridge97 : (((2 : Rat) * (q11EdgeS001G036082E0LogY * q11EdgeS001G036082E0LogH0)) + ((2 : Rat) * (((-q11EdgeS001G036082E0LogY) * q11EdgeS001G036082E0LogP6) / ((1 : Rat) - (q11EdgeS001G036082E0LogY ^ 2))))) = N3.frac (-728243485059336512975652624791888584695173225488395993786415201170878388282946872438685063946523770281203663020878361008053061476781814530066334114300525) (2224481858943268390870526771246500308789346691778413722293557793317966543402397362772671490735066816397061725034627668546002074267887774519397074052579328) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge27 hBridge55).trans (N3.add hInt93 hInt94 hInt95 hInt96)
  have hInt98 : (2224481858943268390870526771246500308789346691778413722293557793317966543402397362772671490735066816397061725034627668546002074267887774519397074052579328 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (792541369476 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt100 : (2224481858943268390870526771246500308789346691778413722293557793317966543402397362772671490735066816397061725034627668546002074267887774519397074052579328 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt101 : ((-728243485059336512975652624791888584695173225488395993786415201170878388282946872438685063946523770281203663020878361008053061476781814530066334114300525 : Int) * 792541369476 + (1 : Int) * 2224481858943268390870526771246500308789346691778413722293557793317966543402397362772671490735066816397061725034627668546002074267887774519397074052579328) * (2224481858943268390870526771246500308789346691778413722293557793317966543402397362772671490735066816397061725034627668546002074267887774519397074052579328 : Int) = (-728243485056529742320369335019596987334233824525741397224207448759303431562412215850395474199257433233962044038702490401204129582494905082204668135653997 : Int) * 2224481858943268390870526771246500308789346691778413722293557793317966543402397362772671490735066816397061725034627668546002074267887774519397074052579328 * 792541369476 := rfl
  have hBridge102 : ((((2 : Rat) * (q11EdgeS001G036082E0LogY * q11EdgeS001G036082E0LogH0)) + ((2 : Rat) * (((-q11EdgeS001G036082E0LogY) * q11EdgeS001G036082E0LogP6) / ((1 : Rat) - (q11EdgeS001G036082E0LogY ^ 2))))) + ((q11EdgeS001G036082E0LogUp - q11EdgeS001G036082E0LogDown) / q11EdgeS001G036082E0LogDown)) = N3.frac (-728243485056529742320369335019596987334233824525741397224207448759303431562412215850395474199257433233962044038702490401204129582494905082204668135653997) (2224481858943268390870526771246500308789346691778413722293557793317966543402397362772671490735066816397061725034627668546002074267887774519397074052579328) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge97 hBridge77).trans (N3.add hInt98 hInt99 hInt100 hInt101)
  have hInt103 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt105 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt106 : (3 : Int) * (693147180559945309418 : Int) * (500000000000000000000 : Int) = (1039720770839917964127 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge107 : ((q11EdgeS001G036082E0LogK : Rat) * L2.hi) = N3.frac (1039720770839917964127) (500000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge59).trans (N3.mul hInt103 hInt104 hInt105 hInt106)
  have hInt108 : (2224481858943268390870526771246500308789346691778413722293557793317966543402397362772671490735066816397061725034627668546002074267887774519397074052579328 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt110 : (1060715608092912860331786523459673075098679872407156811854151627215369483662794762979827638022931488226443159596742471955300366529411208400438820864000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt111 : ((-728243485056529742320369335019596987334233824525741397224207448759303431562412215850395474199257433233962044038702490401204129582494905082204668135653997 : Int) * 500000000000000000000 + (1039720770839917964127 : Int) * 2224481858943268390870526771246500308789346691778413722293557793317966543402397362772671490735066816397061725034627668546002074267887774519397074052579328) * (1060715608092912860331786523459673075098679872407156811854151627215369483662794762979827638022931488226443159596742471955300366529411208400438820864000000000000000000000 : Int) = (1858442545482295799935774585578490053316108302442511752676418469584207847948659898232283188701228063716880878092494484290305263739376666183466840065682046131139418150831 : Int) * 2224481858943268390870526771246500308789346691778413722293557793317966543402397362772671490735066816397061725034627668546002074267887774519397074052579328 * 500000000000000000000 := rfl
  have hBridge112 : (((((2 : Rat) * (q11EdgeS001G036082E0LogY * q11EdgeS001G036082E0LogH0)) + ((2 : Rat) * (((-q11EdgeS001G036082E0LogY) * q11EdgeS001G036082E0LogP6) / ((1 : Rat) - (q11EdgeS001G036082E0LogY ^ 2))))) + ((q11EdgeS001G036082E0LogUp - q11EdgeS001G036082E0LogDown) / q11EdgeS001G036082E0LogDown)) + ((q11EdgeS001G036082E0LogK : Rat) * L2.hi)) = N3.frac (1858442545482295799935774585578490053316108302442511752676418469584207847948659898232283188701228063716880878092494484290305263739376666183466840065682046131139418150831) (1060715608092912860331786523459673075098679872407156811854151627215369483662794762979827638022931488226443159596742471955300366529411208400438820864000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge102 hBridge107).trans (N3.add hInt108 hInt109 hInt110 hInt111)
  have hInt113 : 0 < (353571869364304286777262174486557691699559957469052270618050542405123161220931587659942546007643829408814386532247490651766788843137069466812940288000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt114 : (1926415688108 : Int) * 353571869364304286777262174486557691699559957469052270618050542405123161220931587659942546007643829408814386532247490651766788843137069466812940288000000000000000000000 ≤ (619480848415265923121838713917968639405029715143177562110471253774778216214717867767662868102997308426115259152288255234245982325378160228142515625338759912562863323163 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 58417994882482322237687995896282790177214199791924079474013075720974063093782208058723953783375946755103752093136271371231676932073845501498767783249284378358854975488 rfl
  have hInt115 : (619480848415265923121838713917968639405029715143177562110471253774778216214717867767662868102997308426115259152288255234245982325378160228142515625338759912562863323163 : Int) * 1099511627776 < ((1926415688108 : Int)+1) * 353571869364304286777262174486557691699559957469052270618050542405123161220931587659942546007643829408814386532247490651766788843137069466812940288000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 295153874481821964539574178590274901522345757677128191144037466684149098127149379601218592224267882653710634439111219280535111911063223965314172504750715621641145024511 rfl
  have hBridge116 : (rdn ((((2 : Rat) * (q11EdgeS001G036082E0LogY * q11EdgeS001G036082E0LogH0)) - ((2 : Rat) * (((-q11EdgeS001G036082E0LogY) * q11EdgeS001G036082E0LogP6) / ((1 : Rat) - (q11EdgeS001G036082E0LogY ^ 2))))) + ((q11EdgeS001G036082E0LogK : Rat) * L2.lo))) = N3.frac (1926415688108) 1099511627776 := root129_rdn_cert (1926415688108 : Int) hInt113 hBridge92 hInt114 hInt115
  have hInt117 : 0 < (1060715608092912860331786523459673075098679872407156811854151627215369483662794762979827638022931488226443159596742471955300366529411208400438820864000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt118 : ((1926415688354 : Int)-1) * 1060715608092912860331786523459673075098679872407156811854151627215369483662794762979827638022931488226443159596742471955300366529411208400438820864000000000000000000000 < (1858442545482295799935774585578490053316108302442511752676418469584207847948659898232283188701228063716880878092494484290305263739376666183466840065682046131139418150831 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 332264560006867288002523131255616495255013055631178919352064350051986121644053006647360776858124649579941302094447235394132212450911617550903100315424812617712697081855 rfl
  have hInt119 : (1858442545482295799935774585578490053316108302442511752676418469584207847948659898232283188701228063716880878092494484290305263739376666183466840065682046131139418150831 : Int) * 1099511627776 ≤ (1926415688354 : Int) * 1060715608092912860331786523459673075098679872407156811854151627215369483662794762979827638022931488226443159596742471955300366529411208400438820864000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 728451048086045572329263392204056579843666816775977892502087277163383362018741756332466861164806838646501857502295236561168154078499590849535720548575187382287302918144 rfl
  have hBridge120 : (rup (((((2 : Rat) * (q11EdgeS001G036082E0LogY * q11EdgeS001G036082E0LogH0)) + ((2 : Rat) * (((-q11EdgeS001G036082E0LogY) * q11EdgeS001G036082E0LogP6) / ((1 : Rat) - (q11EdgeS001G036082E0LogY ^ 2))))) + ((q11EdgeS001G036082E0LogUp - q11EdgeS001G036082E0LogDown) / q11EdgeS001G036082E0LogDown)) + ((q11EdgeS001G036082E0LogK : Rat) * L2.hi))) = N3.frac (1926415688354) 1099511627776 := root129_rup_cert (1926415688354 : Int) hInt117 hBridge112 hInt118 hInt119
  have hBridge121 : q11EdgeS001G036082E0LogPositive.lo = N3.frac (481603922027) (274877906944) := rfl
  have hBridge122 : q11EdgeS001G036082E0LogPositive.hi = N3.frac (963207844177) (549755813888) := rfl
  have hInt123 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt124 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt125 : (1926415688108 : Int) * 274877906944 = (481603922027 : Int) * 1099511627776 := rfl
  have hBridge126 : (rdn ((((2 : Rat) * (q11EdgeS001G036082E0LogY * q11EdgeS001G036082E0LogH0)) - ((2 : Rat) * (((-q11EdgeS001G036082E0LogY) * q11EdgeS001G036082E0LogP6) / ((1 : Rat) - (q11EdgeS001G036082E0LogY ^ 2))))) + ((q11EdgeS001G036082E0LogK : Rat) * L2.lo))) = q11EdgeS001G036082E0LogPositive.lo := by simpa only [hBridge116, hBridge121] using N3.eq hInt123 hInt124 hInt125
  have hInt127 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt128 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt129 : (1926415688354 : Int) * 549755813888 = (963207844177 : Int) * 1099511627776 := rfl
  have hBridge130 : (rup (((((2 : Rat) * (q11EdgeS001G036082E0LogY * q11EdgeS001G036082E0LogH0)) + ((2 : Rat) * (((-q11EdgeS001G036082E0LogY) * q11EdgeS001G036082E0LogP6) / ((1 : Rat) - (q11EdgeS001G036082E0LogY ^ 2))))) + ((q11EdgeS001G036082E0LogUp - q11EdgeS001G036082E0LogDown) / q11EdgeS001G036082E0LogDown)) + ((q11EdgeS001G036082E0LogK : Rat) * L2.hi))) = q11EdgeS001G036082E0LogPositive.hi := by simpa only [hBridge120, hBridge122] using N3.eq hInt127 hInt128 hInt129
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge66, abs_of_neg hBridge16]
  exact ⟨hBridge126, hBridge130⟩
def q11EdgeS001G036082E0LogValue : QI := ⟨((481603922027 : Rat) / 274877906944), ((963207844177 : Rat) / 549755813888)⟩
theorem q11EdgeS001G036082E0LogValue_exact : logI q11EdgeS001G036082E0LogArgument = q11EdgeS001G036082E0LogValue := by
  refine q11LogI082_exact q11EdgeS001G036082E0LogArgument q11EdgeS001G036082E0LogK q11EdgeS001G036082E0LogPositive q11EdgeS001G036082E0LogValue q11EdgeS001G036082E0LogK_exact q11EdgeS001G036082E0LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G036082E0LogArgument = N3.frac (2214951456268869411366786715725722809361) (384106902005645968101847480134025000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (384106902005645968101847480134025000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 384106902005645968101847480134024999999 rfl
  have hInt7 : (0 : Int) * 384106902005645968101847480134025000000 < (2214951456268869411366786715725722809361 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2214951456268869411366786715725722809360 rfl
  have hBridge8 : (0 : Rat) < q11EdgeS001G036082E0LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS001G036082E0LogPositive.lo = N3.frac (481603922027) (274877906944) := rfl
  have hBridge10 : q11EdgeS001G036082E0LogPositive.hi = N3.frac (963207844177) (549755813888) := rfl
  have hBridge11 : q11EdgeS001G036082E0LogValue.lo = N3.frac (481603922027) (274877906944) := rfl
  have hBridge12 : q11EdgeS001G036082E0LogValue.hi = N3.frac (963207844177) (549755813888) := rfl
  have hInt13 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (481603922027 : Int) * 274877906944 = (481603922027 : Int) * 274877906944 := rfl
  have hBridge16 : q11EdgeS001G036082E0LogPositive.lo = q11EdgeS001G036082E0LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (963207844177 : Int) * 549755813888 = (963207844177 : Int) * 549755813888 := rfl
  have hBridge20 : q11EdgeS001G036082E0LogPositive.hi = q11EdgeS001G036082E0LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS001G036082E0AtanMagnitude : Rat := ((46989877209039669481 : Rat) / 2627336321875000000)
def q11EdgeS001G036082E0AtanReduced : Rat := ((2627336321875000000 : Rat) / 46989877209039669481)
def q11EdgeS001G036082E0AtanRatio : Rat := ((2627336321875000000 : Rat) / 46989877209039669481)
def q11EdgeS001G036082E0AtanDown : Rat := ((30738395241 : Rat) / 549755813888)
def q11EdgeS001G036082E0AtanUp : Rat := ((61476790483 : Rat) / 1099511627776)
def q11EdgeS001G036082E0AtanIndex : Nat := 0
theorem q11EdgeS001G036082E0AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS001G036082E0AtanArgument = q11EdgeS001G036082E0AtanMagnitude := by
  have hBridge1 : q11EdgeS001G036082E0AtanArgument = N3.frac (46989877209039669481) (2627336321875000000) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (2627336321875000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2627336321874999999 rfl
  have hInt5 : (0 : Int) * 2627336321875000000 ≤ (46989877209039669481 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 46989877209039669481 rfl
  have hBridge6 : (0 : Rat) ≤ q11EdgeS001G036082E0AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS001G036082E0AtanMagnitude = N3.frac (46989877209039669481) (2627336321875000000) := rfl
  have hInt8 : (2627336321875000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (2627336321875000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (46989877209039669481 : Int) * 2627336321875000000 = (46989877209039669481 : Int) * 2627336321875000000 := rfl
  have hBridge11 : q11EdgeS001G036082E0AtanArgument = q11EdgeS001G036082E0AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS001G036082E0AtanReduced_exact : q11AtanPArg082 q11EdgeS001G036082E0AtanMagnitude = q11EdgeS001G036082E0AtanReduced := by
  have hBridge1 : q11EdgeS001G036082E0AtanMagnitude = N3.frac (46989877209039669481) (2627336321875000000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (2627336321875000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2627336321874999999 rfl
  have hInt5 : (1 : Int) * 2627336321875000000 < (46989877209039669481 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 44362540887164669480 rfl
  have hBridge6 : (1 : Rat) < q11EdgeS001G036082E0AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (2627336321875000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (46989877209039669481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (46989877209039669481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) * 2627336321875000000 * (46989877209039669481 : Int) = (2627336321875000000 : Int) * 1 * (46989877209039669481 : Int) := rfl
  have hBridge12 : ((1 : Rat) / q11EdgeS001G036082E0AtanMagnitude) = N3.frac (2627336321875000000) (46989877209039669481) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS001G036082E0AtanReduced = N3.frac (2627336321875000000) (46989877209039669481) := rfl
  have hInt14 : (46989877209039669481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (46989877209039669481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (2627336321875000000 : Int) * 46989877209039669481 = (2627336321875000000 : Int) * 46989877209039669481 := rfl
  have hBridge17 : ((1 : Rat) / q11EdgeS001G036082E0AtanMagnitude) = q11EdgeS001G036082E0AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS001G036082E0AtanIndex_exact : atIdx q11EdgeS001G036082E0AtanReduced = q11EdgeS001G036082E0AtanIndex := by
  have hBridge1 : q11EdgeS001G036082E0AtanReduced = N3.frac (2627336321875000000) (46989877209039669481) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (46989877209039669481 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 46989877209039669480 rfl
  have hInt11 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt12 : (2627336321875000000 : Int) * 8 < (1 : Int) * 46989877209039669481 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 25971186634039669480 rfl
  have hBridge13 : q11EdgeS001G036082E0AtanReduced < ((1 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge9] using N3.lt hInt10 hInt11 hInt12
  simp only [atIdx, if_pos hBridge13, q11EdgeS001G036082E0AtanIndex]
theorem q11EdgeS001G036082E0AtanRatio_exact : (q11EdgeS001G036082E0AtanReduced - (q11EdgeS001G036082E0AtanIndex : Rat) / 4) / (1 + q11EdgeS001G036082E0AtanReduced * ((q11EdgeS001G036082E0AtanIndex : Rat) / 4)) = q11EdgeS001G036082E0AtanRatio := by
  have hBridge1 : q11EdgeS001G036082E0AtanReduced = N3.frac (2627336321875000000) (46989877209039669481) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge3 : (q11EdgeS001G036082E0AtanIndex : Rat) = (0 : Rat) := by simp only [q11EdgeS001G036082E0AtanIndex, Nat.cast_zero]
  have hBridge4 : (q11EdgeS001G036082E0AtanIndex : Rat) = N3.frac (0) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (0 : Int) * 1 * (1 : Int) = (0 : Int) * 1 * (4 : Int) := rfl
  have hBridge11 : ((q11EdgeS001G036082E0AtanIndex : Rat) / (4 : Rat)) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (46989877209039669481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (46989877209039669481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : ((2627336321875000000 : Int) * 1 - (0 : Int) * 46989877209039669481) * (46989877209039669481 : Int) = (2627336321875000000 : Int) * 46989877209039669481 * 1 := rfl
  have hBridge16 : (q11EdgeS001G036082E0AtanReduced - ((q11EdgeS001G036082E0AtanIndex : Rat) / (4 : Rat))) = N3.frac (2627336321875000000) (46989877209039669481) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (46989877209039669481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (2627336321875000000 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 46989877209039669481 * 1 := rfl
  have hBridge22 : (q11EdgeS001G036082E0AtanReduced * ((q11EdgeS001G036082E0AtanIndex : Rat) / (4 : Rat))) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : ((1 : Int) * 1 + (0 : Int) * 1) * (1 : Int) = (1 : Int) * 1 * 1 := rfl
  have hBridge27 : ((1 : Rat) + (q11EdgeS001G036082E0AtanReduced * ((q11EdgeS001G036082E0AtanIndex : Rat) / (4 : Rat)))) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (46989877209039669481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (46989877209039669481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (2627336321875000000 : Int) * 1 * (46989877209039669481 : Int) = (2627336321875000000 : Int) * 46989877209039669481 * (1 : Int) := rfl
  have hBridge33 : ((q11EdgeS001G036082E0AtanReduced - ((q11EdgeS001G036082E0AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS001G036082E0AtanReduced * ((q11EdgeS001G036082E0AtanIndex : Rat) / (4 : Rat))))) = N3.frac (2627336321875000000) (46989877209039669481) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS001G036082E0AtanRatio = N3.frac (2627336321875000000) (46989877209039669481) := rfl
  have hInt35 : (46989877209039669481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (46989877209039669481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (2627336321875000000 : Int) * 46989877209039669481 = (2627336321875000000 : Int) * 46989877209039669481 := rfl
  have hBridge38 : ((q11EdgeS001G036082E0AtanReduced - ((q11EdgeS001G036082E0AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS001G036082E0AtanReduced * ((q11EdgeS001G036082E0AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS001G036082E0AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS001G036082E0AtanDown_exact : rdn q11EdgeS001G036082E0AtanRatio = q11EdgeS001G036082E0AtanDown := by
  have hBridge1 : q11EdgeS001G036082E0AtanRatio = N3.frac (2627336321875000000) (46989877209039669481) := rfl
  have hInt2 : 0 < (46989877209039669481 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : (61476790482 : Int) * 46989877209039669481 ≤ (2627336321875000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 24751249290033320158 rfl
  have hInt4 : (2627336321875000000 : Int) * 1099511627776 < ((61476790482 : Int)+1) * 46989877209039669481 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 22238627919006349322 rfl
  have hBridge5 : (rdn q11EdgeS001G036082E0AtanRatio) = N3.frac (61476790482) 1099511627776 := root129_rdn_cert (61476790482 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS001G036082E0AtanDown = N3.frac (30738395241) (549755813888) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (61476790482 : Int) * 549755813888 = (30738395241 : Int) * 1099511627776 := rfl
  have hBridge10 : (rdn q11EdgeS001G036082E0AtanRatio) = q11EdgeS001G036082E0AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS001G036082E0AtanUp_exact : rup q11EdgeS001G036082E0AtanRatio = q11EdgeS001G036082E0AtanUp := by
  have hBridge1 : q11EdgeS001G036082E0AtanRatio = N3.frac (2627336321875000000) (46989877209039669481) := rfl
  have hInt2 : 0 < (46989877209039669481 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : ((61476790483 : Int)-1) * 46989877209039669481 < (2627336321875000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 24751249290033320157 rfl
  have hInt4 : (2627336321875000000 : Int) * 1099511627776 ≤ (61476790483 : Int) * 46989877209039669481 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 22238627919006349323 rfl
  have hBridge5 : (rup q11EdgeS001G036082E0AtanRatio) = N3.frac (61476790483) 1099511627776 := root129_rup_cert (61476790483 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS001G036082E0AtanUp = N3.frac (61476790483) (1099511627776) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (61476790483 : Int) * 1099511627776 = (61476790483 : Int) * 1099511627776 := rfl
  have hBridge10 : (rup q11EdgeS001G036082E0AtanRatio) = q11EdgeS001G036082E0AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS001G036082E0AtanH0 : Rat := ((969855605791294938325802790767709580339710492733337757954735780556207614775662143826521655149578028716967824999631647213 : Rat) / (385 * 2 ^ 390))
def q11EdgeS001G036082E0AtanH1 : Rat := ((3206312172195837300824490610462651792184675572604074825565327039316242079075445024578954171129001 : Rat) / (1155 * 2 ^ 312))
def q11EdgeS001G036082E0AtanH2 : Rat := ((2121002549507791421107610688076133872630675769435445431415229402878049613 : Rat) / (385 * 2 ^ 234))
def q11EdgeS001G036082E0AtanH3 : Rat := ((1002345474128215260209924304627951008431260320231 : Rat) / (77 * 2 ^ 156))
def q11EdgeS001G036082E0AtanH4 : Rat := ((3316042363462302847409255 : Rat) / (99 * 2 ^ 78))
def q11EdgeS001G036082E0AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS001G036082E0AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS001G036082E0AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS001G036082E0AtanP1 : Rat := ((944848941991931448081 : Rat) / (1 * 2 ^ 78))
def q11EdgeS001G036082E0AtanP2 : Rat := ((892739523183272238511786662134069598582561 : Rat) / (1 * 2 ^ 156))
def q11EdgeS001G036082E0AtanP3 : Rat := ((843503993954096131462885746038343420398217008605539117763515441 : Rat) / (1 * 2 ^ 234))
def q11EdgeS001G036082E0AtanP4 : Rat := ((796983856253496270609898022671784129132441136815113473169508308466853042500333318721 : Rat) / (1 * 2 ^ 312))
def q11EdgeS001G036082E0AtanP5 : Rat := ((753029353365765529463921673964638411671955656654771912994551186552971148001354299776928590225094036824401 : Rat) / (1 * 2 ^ 390))
def q11EdgeS001G036082E0AtanP6 : Rat := ((711498987816511843099893544244697372417074677666539631432232975340319929132799322360023854233667604095457677500967022645424481 : Rat) / (1 * 2 ^ 468))
theorem q11EdgeS001G036082E0AtanH6_exact : hsum (-q11EdgeS001G036082E0AtanDown ^ 2) 6 0 = q11EdgeS001G036082E0AtanH6 := by
  have hBridge1 : q11EdgeS001G036082E0AtanDown = N3.frac (30738395241) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (30738395241 : Int) * (30738395241 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (944848941991931448081 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS001G036082E0AtanDown * q11EdgeS001G036082E0AtanDown) = N3.frac (944848941991931448081) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G036082E0AtanDown ^ 2) = (q11EdgeS001G036082E0AtanDown * q11EdgeS001G036082E0AtanDown) := pow_two q11EdgeS001G036082E0AtanDown
  have hBridge8 : (q11EdgeS001G036082E0AtanDown ^ 2) = N3.frac (944848941991931448081) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G036082E0AtanDown ^ 2)) = N3.frac (-944848941991931448081) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (944848941991931448081) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G036082E0AtanH6 = N3.frac (0) (1) := rfl
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge15 : (0 : Rat) = q11EdgeS001G036082E0AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS001G036082E0AtanH5_exact : hsum (-q11EdgeS001G036082E0AtanDown ^ 2) 5 1 = q11EdgeS001G036082E0AtanH5 := by
  have hBridge1 : q11EdgeS001G036082E0AtanDown = N3.frac (30738395241) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (30738395241 : Int) * (30738395241 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (944848941991931448081 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS001G036082E0AtanDown * q11EdgeS001G036082E0AtanDown) = N3.frac (944848941991931448081) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G036082E0AtanDown ^ 2) = (q11EdgeS001G036082E0AtanDown * q11EdgeS001G036082E0AtanDown) := pow_two q11EdgeS001G036082E0AtanDown
  have hBridge8 : (q11EdgeS001G036082E0AtanDown ^ 2) = N3.frac (944848941991931448081) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G036082E0AtanDown ^ 2)) = N3.frac (-944848941991931448081) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (944848941991931448081) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G036082E0AtanH5 = N3.frac (1) (11) := rfl
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G036082E0AtanH6 = N3.frac (0) (1) := rfl
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (-944848941991931448081 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS001G036082E0AtanDown ^ 2)) * q11EdgeS001G036082E0AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS001G036082E0AtanDown ^ 2)) * q11EdgeS001G036082E0AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS001G036082E0AtanDown ^ 2)) * q11EdgeS001G036082E0AtanH6)) = q11EdgeS001G036082E0AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G036082E0AtanDown ^ 2) 5 0 q11EdgeS001G036082E0AtanH6 q11EdgeS001G036082E0AtanH5 q11EdgeS001G036082E0AtanH6_exact hBridge33
private theorem root158SharedFracBridge_845aba24f0297223 : q11EdgeS001G036082E0AtanH4 = N3.frac (3316042363462302847409255) (((99 * 2 ^ 78 : Nat) : Int)) := by simp only [q11EdgeS001G036082E0AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G036082E0AtanH4_exact : hsum (-q11EdgeS001G036082E0AtanDown ^ 2) 4 2 = q11EdgeS001G036082E0AtanH4 := by
  have hBridge1 : q11EdgeS001G036082E0AtanDown = N3.frac (30738395241) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (30738395241 : Int) * (30738395241 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (944848941991931448081 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS001G036082E0AtanDown * q11EdgeS001G036082E0AtanDown) = N3.frac (944848941991931448081) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G036082E0AtanDown ^ 2) = (q11EdgeS001G036082E0AtanDown * q11EdgeS001G036082E0AtanDown) := pow_two q11EdgeS001G036082E0AtanDown
  have hBridge8 : (q11EdgeS001G036082E0AtanDown ^ 2) = N3.frac (944848941991931448081) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G036082E0AtanDown ^ 2)) = N3.frac (-944848941991931448081) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (944848941991931448081) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G036082E0AtanH4 = N3.frac (3316042363462302847409255) (((99 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_845aba24f0297223
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G036082E0AtanH5 = N3.frac (1) (11) := rfl
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (((11 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-944848941991931448081 : Int) * (1 : Int) * (((11 * 2 ^ 78 : Nat) : Int) : Int) = (-944848941991931448081 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS001G036082E0AtanDown ^ 2)) * q11EdgeS001G036082E0AtanH5) = N3.frac (-944848941991931448081) (((11 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 78 : Nat) : Int) + (-944848941991931448081 : Int) * 9) * (((99 * 2 ^ 78 : Nat) : Int) : Int) = (3316042363462302847409255 : Int) * 9 * ((11 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS001G036082E0AtanDown ^ 2)) * q11EdgeS001G036082E0AtanH5)) = N3.frac (3316042363462302847409255) (((99 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (3316042363462302847409255 : Int) * ((99 * 2 ^ 78 : Nat) : Int) = (3316042363462302847409255 : Int) * ((99 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS001G036082E0AtanDown ^ 2)) * q11EdgeS001G036082E0AtanH5)) = q11EdgeS001G036082E0AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G036082E0AtanDown ^ 2) 4 1 q11EdgeS001G036082E0AtanH5 q11EdgeS001G036082E0AtanH4 q11EdgeS001G036082E0AtanH5_exact hBridge33
private theorem root158SharedFracBridge_056a593ce035dbdc : q11EdgeS001G036082E0AtanH3 = N3.frac (1002345474128215260209924304627951008431260320231) (((77 * 2 ^ 156 : Nat) : Int)) := by simp only [q11EdgeS001G036082E0AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G036082E0AtanH3_exact : hsum (-q11EdgeS001G036082E0AtanDown ^ 2) 3 3 = q11EdgeS001G036082E0AtanH3 := by
  have hBridge1 : q11EdgeS001G036082E0AtanDown = N3.frac (30738395241) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (30738395241 : Int) * (30738395241 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (944848941991931448081 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS001G036082E0AtanDown * q11EdgeS001G036082E0AtanDown) = N3.frac (944848941991931448081) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G036082E0AtanDown ^ 2) = (q11EdgeS001G036082E0AtanDown * q11EdgeS001G036082E0AtanDown) := pow_two q11EdgeS001G036082E0AtanDown
  have hBridge8 : (q11EdgeS001G036082E0AtanDown ^ 2) = N3.frac (944848941991931448081) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G036082E0AtanDown ^ 2)) = N3.frac (-944848941991931448081) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (944848941991931448081) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G036082E0AtanH3 = N3.frac (1002345474128215260209924304627951008431260320231) (((77 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_056a593ce035dbdc
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G036082E0AtanH4 = N3.frac (3316042363462302847409255) (((99 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_845aba24f0297223
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((11 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-944848941991931448081 : Int) * (3316042363462302847409255 : Int) * (((11 * 2 ^ 156 : Nat) : Int) : Int) = (-348128790968642293587002552070509654599043295 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((99 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS001G036082E0AtanDown ^ 2)) * q11EdgeS001G036082E0AtanH4) = N3.frac (-348128790968642293587002552070509654599043295) (((11 * 2 ^ 156 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((77 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 156 : Nat) : Int) + (-348128790968642293587002552070509654599043295 : Int) * 7) * (((77 * 2 ^ 156 : Nat) : Int) : Int) = (1002345474128215260209924304627951008431260320231 : Int) * 7 * ((11 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS001G036082E0AtanDown ^ 2)) * q11EdgeS001G036082E0AtanH4)) = N3.frac (1002345474128215260209924304627951008431260320231) (((77 * 2 ^ 156 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((77 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt31 : (((77 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt32 : (1002345474128215260209924304627951008431260320231 : Int) * ((77 * 2 ^ 156 : Nat) : Int) = (1002345474128215260209924304627951008431260320231 : Int) * ((77 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS001G036082E0AtanDown ^ 2)) * q11EdgeS001G036082E0AtanH4)) = q11EdgeS001G036082E0AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G036082E0AtanDown ^ 2) 3 2 q11EdgeS001G036082E0AtanH4 q11EdgeS001G036082E0AtanH3 q11EdgeS001G036082E0AtanH4_exact hBridge33
private theorem root158SharedFracBridge_92394470ae84524a : q11EdgeS001G036082E0AtanH2 = N3.frac (2121002549507791421107610688076133872630675769435445431415229402878049613) (((385 * 2 ^ 234 : Nat) : Int)) := by simp only [q11EdgeS001G036082E0AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G036082E0AtanH2_exact : hsum (-q11EdgeS001G036082E0AtanDown ^ 2) 2 4 = q11EdgeS001G036082E0AtanH2 := by
  have hBridge1 : q11EdgeS001G036082E0AtanDown = N3.frac (30738395241) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (30738395241 : Int) * (30738395241 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (944848941991931448081 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS001G036082E0AtanDown * q11EdgeS001G036082E0AtanDown) = N3.frac (944848941991931448081) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G036082E0AtanDown ^ 2) = (q11EdgeS001G036082E0AtanDown * q11EdgeS001G036082E0AtanDown) := pow_two q11EdgeS001G036082E0AtanDown
  have hBridge8 : (q11EdgeS001G036082E0AtanDown ^ 2) = N3.frac (944848941991931448081) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G036082E0AtanDown ^ 2)) = N3.frac (-944848941991931448081) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (944848941991931448081) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G036082E0AtanH2 = N3.frac (2121002549507791421107610688076133872630675769435445431415229402878049613) (((385 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_92394470ae84524a
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G036082E0AtanH3 = N3.frac (1002345474128215260209924304627951008431260320231) (((77 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_056a593ce035dbdc
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((77 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt22 : (((77 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt23 : (-944848941991931448081 : Int) * (1002345474128215260209924304627951008431260320231 : Int) * (((77 * 2 ^ 234 : Nat) : Int) : Int) = (-947065060740445084458823501037993344853158798606725514965611610426711 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((77 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS001G036082E0AtanDown ^ 2)) * q11EdgeS001G036082E0AtanH3) = N3.frac (-947065060740445084458823501037993344853158798606725514965611610426711) (((77 * 2 ^ 234 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((77 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt27 : (((385 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt28 : ((1 : Int) * ((77 * 2 ^ 234 : Nat) : Int) + (-947065060740445084458823501037993344853158798606725514965611610426711 : Int) * 5) * (((385 * 2 ^ 234 : Nat) : Int) : Int) = (2121002549507791421107610688076133872630675769435445431415229402878049613 : Int) * 5 * ((77 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS001G036082E0AtanDown ^ 2)) * q11EdgeS001G036082E0AtanH3)) = N3.frac (2121002549507791421107610688076133872630675769435445431415229402878049613) (((385 * 2 ^ 234 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((385 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt31 : (((385 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt32 : (2121002549507791421107610688076133872630675769435445431415229402878049613 : Int) * ((385 * 2 ^ 234 : Nat) : Int) = (2121002549507791421107610688076133872630675769435445431415229402878049613 : Int) * ((385 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS001G036082E0AtanDown ^ 2)) * q11EdgeS001G036082E0AtanH3)) = q11EdgeS001G036082E0AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G036082E0AtanDown ^ 2) 2 3 q11EdgeS001G036082E0AtanH3 q11EdgeS001G036082E0AtanH2 q11EdgeS001G036082E0AtanH3_exact hBridge33
private theorem root158SharedFracBridge_e785aeb3f25cc3c0 : q11EdgeS001G036082E0AtanH1 = N3.frac (3206312172195837300824490610462651792184675572604074825565327039316242079075445024578954171129001) (((1155 * 2 ^ 312 : Nat) : Int)) := by simp only [q11EdgeS001G036082E0AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G036082E0AtanH1_exact : hsum (-q11EdgeS001G036082E0AtanDown ^ 2) 1 5 = q11EdgeS001G036082E0AtanH1 := by
  have hBridge1 : q11EdgeS001G036082E0AtanDown = N3.frac (30738395241) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (30738395241 : Int) * (30738395241 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (944848941991931448081 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS001G036082E0AtanDown * q11EdgeS001G036082E0AtanDown) = N3.frac (944848941991931448081) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G036082E0AtanDown ^ 2) = (q11EdgeS001G036082E0AtanDown * q11EdgeS001G036082E0AtanDown) := pow_two q11EdgeS001G036082E0AtanDown
  have hBridge8 : (q11EdgeS001G036082E0AtanDown ^ 2) = N3.frac (944848941991931448081) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G036082E0AtanDown ^ 2)) = N3.frac (-944848941991931448081) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (944848941991931448081) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G036082E0AtanH1 = N3.frac (3206312172195837300824490610462651792184675572604074825565327039316242079075445024578954171129001) (((1155 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_e785aeb3f25cc3c0
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G036082E0AtanH2 = N3.frac (2121002549507791421107610688076133872630675769435445431415229402878049613) (((385 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_92394470ae84524a
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((385 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt22 : (((385 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt23 : (-944848941991931448081 : Int) * (2121002549507791421107610688076133872630675769435445431415229402878049613 : Int) * (((385 * 2 ^ 312 : Nat) : Int) : Int) = (-2004027014864625925799167443800397555682675157120001412613667899214351799782142534672051642653 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((385 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS001G036082E0AtanDown ^ 2)) * q11EdgeS001G036082E0AtanH2) = N3.frac (-2004027014864625925799167443800397555682675157120001412613667899214351799782142534672051642653) (((385 * 2 ^ 312 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((385 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt27 : (((1155 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt28 : ((1 : Int) * ((385 * 2 ^ 312 : Nat) : Int) + (-2004027014864625925799167443800397555682675157120001412613667899214351799782142534672051642653 : Int) * 3) * (((1155 * 2 ^ 312 : Nat) : Int) : Int) = (3206312172195837300824490610462651792184675572604074825565327039316242079075445024578954171129001 : Int) * 3 * ((385 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS001G036082E0AtanDown ^ 2)) * q11EdgeS001G036082E0AtanH2)) = N3.frac (3206312172195837300824490610462651792184675572604074825565327039316242079075445024578954171129001) (((1155 * 2 ^ 312 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((1155 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt31 : (((1155 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt32 : (3206312172195837300824490610462651792184675572604074825565327039316242079075445024578954171129001 : Int) * ((1155 * 2 ^ 312 : Nat) : Int) = (3206312172195837300824490610462651792184675572604074825565327039316242079075445024578954171129001 : Int) * ((1155 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS001G036082E0AtanDown ^ 2)) * q11EdgeS001G036082E0AtanH2)) = q11EdgeS001G036082E0AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G036082E0AtanDown ^ 2) 1 4 q11EdgeS001G036082E0AtanH2 q11EdgeS001G036082E0AtanH1 q11EdgeS001G036082E0AtanH2_exact hBridge33
private theorem root158SharedFracBridge_76bed06beec6b7d6 : q11EdgeS001G036082E0AtanH0 = N3.frac (969855605791294938325802790767709580339710492733337757954735780556207614775662143826521655149578028716967824999631647213) (((385 * 2 ^ 390 : Nat) : Int)) := by simp only [q11EdgeS001G036082E0AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G036082E0AtanH0_exact : hsum (-q11EdgeS001G036082E0AtanDown ^ 2) 0 6 = q11EdgeS001G036082E0AtanH0 := by
  have hBridge1 : q11EdgeS001G036082E0AtanDown = N3.frac (30738395241) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (30738395241 : Int) * (30738395241 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (944848941991931448081 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS001G036082E0AtanDown * q11EdgeS001G036082E0AtanDown) = N3.frac (944848941991931448081) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G036082E0AtanDown ^ 2) = (q11EdgeS001G036082E0AtanDown * q11EdgeS001G036082E0AtanDown) := pow_two q11EdgeS001G036082E0AtanDown
  have hBridge8 : (q11EdgeS001G036082E0AtanDown ^ 2) = N3.frac (944848941991931448081) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G036082E0AtanDown ^ 2)) = N3.frac (-944848941991931448081) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (944848941991931448081) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G036082E0AtanH0 = N3.frac (969855605791294938325802790767709580339710492733337757954735780556207614775662143826521655149578028716967824999631647213) (((385 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_76bed06beec6b7d6
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G036082E0AtanH1 = N3.frac (3206312172195837300824490610462651792184675572604074825565327039316242079075445024578954171129001) (((1155 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_e785aeb3f25cc3c0
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((1155 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt22 : (((385 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt23 : (-944848941991931448081 : Int) * (3206312172195837300824490610462651792184675572604074825565327039316242079075445024578954171129001 : Int) * (((385 * 2 ^ 390 : Nat) : Int) : Int) = (-1009826887865029464752757299829063817454282890930847943510168924406969674029125638725865370786292672507488681528299027 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((1155 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS001G036082E0AtanDown ^ 2)) * q11EdgeS001G036082E0AtanH1) = N3.frac (-1009826887865029464752757299829063817454282890930847943510168924406969674029125638725865370786292672507488681528299027) (((385 * 2 ^ 390 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((385 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt27 : (((385 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt28 : ((1 : Int) * ((385 * 2 ^ 390 : Nat) : Int) + (-1009826887865029464752757299829063817454282890930847943510168924406969674029125638725865370786292672507488681528299027 : Int) * 1) * (((385 * 2 ^ 390 : Nat) : Int) : Int) = (969855605791294938325802790767709580339710492733337757954735780556207614775662143826521655149578028716967824999631647213 : Int) * 1 * ((385 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS001G036082E0AtanDown ^ 2)) * q11EdgeS001G036082E0AtanH1)) = N3.frac (969855605791294938325802790767709580339710492733337757954735780556207614775662143826521655149578028716967824999631647213) (((385 * 2 ^ 390 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((385 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt31 : (((385 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt32 : (969855605791294938325802790767709580339710492733337757954735780556207614775662143826521655149578028716967824999631647213 : Int) * ((385 * 2 ^ 390 : Nat) : Int) = (969855605791294938325802790767709580339710492733337757954735780556207614775662143826521655149578028716967824999631647213 : Int) * ((385 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS001G036082E0AtanDown ^ 2)) * q11EdgeS001G036082E0AtanH1)) = q11EdgeS001G036082E0AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G036082E0AtanDown ^ 2) 0 5 q11EdgeS001G036082E0AtanH1 q11EdgeS001G036082E0AtanH0 q11EdgeS001G036082E0AtanH1_exact hBridge33
theorem q11EdgeS001G036082E0AtanP0_exact : (q11EdgeS001G036082E0AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS001G036082E0AtanP0 := by
  have hBridge1 : q11EdgeS001G036082E0AtanP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS001G036082E0AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_50c219498c9e6139 : q11EdgeS001G036082E0AtanP1 = N3.frac (944848941991931448081) (((1 * 2 ^ 78 : Nat) : Int)) := by simp only [q11EdgeS001G036082E0AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G036082E0AtanP1_exact : (q11EdgeS001G036082E0AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS001G036082E0AtanP1 := by
  have hBridge1 : q11EdgeS001G036082E0AtanP1 = N3.frac (944848941991931448081) (((1 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_50c219498c9e6139
  have hBridge2 : q11EdgeS001G036082E0AtanP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS001G036082E0AtanDown = N3.frac (30738395241) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (30738395241 : Int) * (30738395241 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (944848941991931448081 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS001G036082E0AtanDown * q11EdgeS001G036082E0AtanDown) = N3.frac (944848941991931448081) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G036082E0AtanDown ^ 2) = (q11EdgeS001G036082E0AtanDown * q11EdgeS001G036082E0AtanDown) := pow_two q11EdgeS001G036082E0AtanDown
  have hBridge10 : (q11EdgeS001G036082E0AtanDown ^ 2) = N3.frac (944848941991931448081) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (944848941991931448081 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (944848941991931448081 : Int) * 1 * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G036082E0AtanP0 * (q11EdgeS001G036082E0AtanDown ^ 2)) = N3.frac (944848941991931448081) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (944848941991931448081 : Int) * ((1 * 2 ^ 78 : Nat) : Int) = (944848941991931448081 : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G036082E0AtanP0 * (q11EdgeS001G036082E0AtanDown ^ 2)) = q11EdgeS001G036082E0AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G036082E0AtanDown ^ 2) 0 q11EdgeS001G036082E0AtanP0 q11EdgeS001G036082E0AtanP1 q11EdgeS001G036082E0AtanP0_exact hBridge19
private theorem root158SharedFracBridge_d5dc7ebe55b54d30 : q11EdgeS001G036082E0AtanP2 = N3.frac (892739523183272238511786662134069598582561) (((1 * 2 ^ 156 : Nat) : Int)) := by simp only [q11EdgeS001G036082E0AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G036082E0AtanP2_exact : (q11EdgeS001G036082E0AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS001G036082E0AtanP2 := by
  have hBridge1 : q11EdgeS001G036082E0AtanP2 = N3.frac (892739523183272238511786662134069598582561) (((1 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_d5dc7ebe55b54d30
  have hBridge2 : q11EdgeS001G036082E0AtanP1 = N3.frac (944848941991931448081) (((1 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_50c219498c9e6139
  have hBridge3 : q11EdgeS001G036082E0AtanDown = N3.frac (30738395241) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (30738395241 : Int) * (30738395241 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (944848941991931448081 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS001G036082E0AtanDown * q11EdgeS001G036082E0AtanDown) = N3.frac (944848941991931448081) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G036082E0AtanDown ^ 2) = (q11EdgeS001G036082E0AtanDown * q11EdgeS001G036082E0AtanDown) := pow_two q11EdgeS001G036082E0AtanDown
  have hBridge10 : (q11EdgeS001G036082E0AtanDown ^ 2) = N3.frac (944848941991931448081) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (944848941991931448081 : Int) * (944848941991931448081 : Int) * (((1 * 2 ^ 156 : Nat) : Int) : Int) = (892739523183272238511786662134069598582561 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G036082E0AtanP1 * (q11EdgeS001G036082E0AtanDown ^ 2)) = N3.frac (892739523183272238511786662134069598582561) (((1 * 2 ^ 156 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (892739523183272238511786662134069598582561 : Int) * ((1 * 2 ^ 156 : Nat) : Int) = (892739523183272238511786662134069598582561 : Int) * ((1 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G036082E0AtanP1 * (q11EdgeS001G036082E0AtanDown ^ 2)) = q11EdgeS001G036082E0AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G036082E0AtanDown ^ 2) 1 q11EdgeS001G036082E0AtanP1 q11EdgeS001G036082E0AtanP2 q11EdgeS001G036082E0AtanP1_exact hBridge19
private theorem root158SharedFracBridge_3455a21441b7d4dc : q11EdgeS001G036082E0AtanP3 = N3.frac (843503993954096131462885746038343420398217008605539117763515441) (((1 * 2 ^ 234 : Nat) : Int)) := by simp only [q11EdgeS001G036082E0AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G036082E0AtanP3_exact : (q11EdgeS001G036082E0AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS001G036082E0AtanP3 := by
  have hBridge1 : q11EdgeS001G036082E0AtanP3 = N3.frac (843503993954096131462885746038343420398217008605539117763515441) (((1 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_3455a21441b7d4dc
  have hBridge2 : q11EdgeS001G036082E0AtanP2 = N3.frac (892739523183272238511786662134069598582561) (((1 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_d5dc7ebe55b54d30
  have hBridge3 : q11EdgeS001G036082E0AtanDown = N3.frac (30738395241) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (30738395241 : Int) * (30738395241 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (944848941991931448081 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS001G036082E0AtanDown * q11EdgeS001G036082E0AtanDown) = N3.frac (944848941991931448081) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G036082E0AtanDown ^ 2) = (q11EdgeS001G036082E0AtanDown * q11EdgeS001G036082E0AtanDown) := pow_two q11EdgeS001G036082E0AtanDown
  have hBridge10 : (q11EdgeS001G036082E0AtanDown ^ 2) = N3.frac (944848941991931448081) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (892739523183272238511786662134069598582561 : Int) * (944848941991931448081 : Int) * (((1 * 2 ^ 234 : Nat) : Int) : Int) = (843503993954096131462885746038343420398217008605539117763515441 : Int) * ((1 * 2 ^ 156 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G036082E0AtanP2 * (q11EdgeS001G036082E0AtanDown ^ 2)) = N3.frac (843503993954096131462885746038343420398217008605539117763515441) (((1 * 2 ^ 234 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (843503993954096131462885746038343420398217008605539117763515441 : Int) * ((1 * 2 ^ 234 : Nat) : Int) = (843503993954096131462885746038343420398217008605539117763515441 : Int) * ((1 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G036082E0AtanP2 * (q11EdgeS001G036082E0AtanDown ^ 2)) = q11EdgeS001G036082E0AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G036082E0AtanDown ^ 2) 2 q11EdgeS001G036082E0AtanP2 q11EdgeS001G036082E0AtanP3 q11EdgeS001G036082E0AtanP2_exact hBridge19
private theorem root158SharedFracBridge_e8353643cb12512c : q11EdgeS001G036082E0AtanP4 = N3.frac (796983856253496270609898022671784129132441136815113473169508308466853042500333318721) (((1 * 2 ^ 312 : Nat) : Int)) := by simp only [q11EdgeS001G036082E0AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G036082E0AtanP4_exact : (q11EdgeS001G036082E0AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS001G036082E0AtanP4 := by
  have hBridge1 : q11EdgeS001G036082E0AtanP4 = N3.frac (796983856253496270609898022671784129132441136815113473169508308466853042500333318721) (((1 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_e8353643cb12512c
  have hBridge2 : q11EdgeS001G036082E0AtanP3 = N3.frac (843503993954096131462885746038343420398217008605539117763515441) (((1 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_3455a21441b7d4dc
  have hBridge3 : q11EdgeS001G036082E0AtanDown = N3.frac (30738395241) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (30738395241 : Int) * (30738395241 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (944848941991931448081 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS001G036082E0AtanDown * q11EdgeS001G036082E0AtanDown) = N3.frac (944848941991931448081) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G036082E0AtanDown ^ 2) = (q11EdgeS001G036082E0AtanDown * q11EdgeS001G036082E0AtanDown) := pow_two q11EdgeS001G036082E0AtanDown
  have hBridge10 : (q11EdgeS001G036082E0AtanDown ^ 2) = N3.frac (944848941991931448081) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (843503993954096131462885746038343420398217008605539117763515441 : Int) * (944848941991931448081 : Int) * (((1 * 2 ^ 312 : Nat) : Int) : Int) = (796983856253496270609898022671784129132441136815113473169508308466853042500333318721 : Int) * ((1 * 2 ^ 234 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G036082E0AtanP3 * (q11EdgeS001G036082E0AtanDown ^ 2)) = N3.frac (796983856253496270609898022671784129132441136815113473169508308466853042500333318721) (((1 * 2 ^ 312 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (796983856253496270609898022671784129132441136815113473169508308466853042500333318721 : Int) * ((1 * 2 ^ 312 : Nat) : Int) = (796983856253496270609898022671784129132441136815113473169508308466853042500333318721 : Int) * ((1 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G036082E0AtanP3 * (q11EdgeS001G036082E0AtanDown ^ 2)) = q11EdgeS001G036082E0AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G036082E0AtanDown ^ 2) 3 q11EdgeS001G036082E0AtanP3 q11EdgeS001G036082E0AtanP4 q11EdgeS001G036082E0AtanP3_exact hBridge19
private theorem root158SharedFracBridge_d49bba7925b7655b : q11EdgeS001G036082E0AtanP5 = N3.frac (753029353365765529463921673964638411671955656654771912994551186552971148001354299776928590225094036824401) (((1 * 2 ^ 390 : Nat) : Int)) := by simp only [q11EdgeS001G036082E0AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G036082E0AtanP5_exact : (q11EdgeS001G036082E0AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS001G036082E0AtanP5 := by
  have hBridge1 : q11EdgeS001G036082E0AtanP5 = N3.frac (753029353365765529463921673964638411671955656654771912994551186552971148001354299776928590225094036824401) (((1 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_d49bba7925b7655b
  have hBridge2 : q11EdgeS001G036082E0AtanP4 = N3.frac (796983856253496270609898022671784129132441136815113473169508308466853042500333318721) (((1 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_e8353643cb12512c
  have hBridge3 : q11EdgeS001G036082E0AtanDown = N3.frac (30738395241) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (30738395241 : Int) * (30738395241 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (944848941991931448081 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS001G036082E0AtanDown * q11EdgeS001G036082E0AtanDown) = N3.frac (944848941991931448081) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G036082E0AtanDown ^ 2) = (q11EdgeS001G036082E0AtanDown * q11EdgeS001G036082E0AtanDown) := pow_two q11EdgeS001G036082E0AtanDown
  have hBridge10 : (q11EdgeS001G036082E0AtanDown ^ 2) = N3.frac (944848941991931448081) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (796983856253496270609898022671784129132441136815113473169508308466853042500333318721 : Int) * (944848941991931448081 : Int) * (((1 * 2 ^ 390 : Nat) : Int) : Int) = (753029353365765529463921673964638411671955656654771912994551186552971148001354299776928590225094036824401 : Int) * ((1 * 2 ^ 312 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G036082E0AtanP4 * (q11EdgeS001G036082E0AtanDown ^ 2)) = N3.frac (753029353365765529463921673964638411671955656654771912994551186552971148001354299776928590225094036824401) (((1 * 2 ^ 390 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (753029353365765529463921673964638411671955656654771912994551186552971148001354299776928590225094036824401 : Int) * ((1 * 2 ^ 390 : Nat) : Int) = (753029353365765529463921673964638411671955656654771912994551186552971148001354299776928590225094036824401 : Int) * ((1 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G036082E0AtanP4 * (q11EdgeS001G036082E0AtanDown ^ 2)) = q11EdgeS001G036082E0AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G036082E0AtanDown ^ 2) 4 q11EdgeS001G036082E0AtanP4 q11EdgeS001G036082E0AtanP5 q11EdgeS001G036082E0AtanP4_exact hBridge19
private theorem root158SharedFracBridge_b0ba5ca03576d5ee : q11EdgeS001G036082E0AtanP6 = N3.frac (711498987816511843099893544244697372417074677666539631432232975340319929132799322360023854233667604095457677500967022645424481) (((1 * 2 ^ 468 : Nat) : Int)) := by simp only [q11EdgeS001G036082E0AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G036082E0AtanP6_exact : (q11EdgeS001G036082E0AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS001G036082E0AtanP6 := by
  have hBridge1 : q11EdgeS001G036082E0AtanP6 = N3.frac (711498987816511843099893544244697372417074677666539631432232975340319929132799322360023854233667604095457677500967022645424481) (((1 * 2 ^ 468 : Nat) : Int)) := root158SharedFracBridge_b0ba5ca03576d5ee
  have hBridge2 : q11EdgeS001G036082E0AtanP5 = N3.frac (753029353365765529463921673964638411671955656654771912994551186552971148001354299776928590225094036824401) (((1 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_d49bba7925b7655b
  have hBridge3 : q11EdgeS001G036082E0AtanDown = N3.frac (30738395241) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (30738395241 : Int) * (30738395241 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (944848941991931448081 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS001G036082E0AtanDown * q11EdgeS001G036082E0AtanDown) = N3.frac (944848941991931448081) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G036082E0AtanDown ^ 2) = (q11EdgeS001G036082E0AtanDown * q11EdgeS001G036082E0AtanDown) := pow_two q11EdgeS001G036082E0AtanDown
  have hBridge10 : (q11EdgeS001G036082E0AtanDown ^ 2) = N3.frac (944848941991931448081) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (753029353365765529463921673964638411671955656654771912994551186552971148001354299776928590225094036824401 : Int) * (944848941991931448081 : Int) * (((1 * 2 ^ 468 : Nat) : Int) : Int) = (711498987816511843099893544244697372417074677666539631432232975340319929132799322360023854233667604095457677500967022645424481 : Int) * ((1 * 2 ^ 390 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G036082E0AtanP5 * (q11EdgeS001G036082E0AtanDown ^ 2)) = N3.frac (711498987816511843099893544244697372417074677666539631432232975340319929132799322360023854233667604095457677500967022645424481) (((1 * 2 ^ 468 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (711498987816511843099893544244697372417074677666539631432232975340319929132799322360023854233667604095457677500967022645424481 : Int) * ((1 * 2 ^ 468 : Nat) : Int) = (711498987816511843099893544244697372417074677666539631432232975340319929132799322360023854233667604095457677500967022645424481 : Int) * ((1 * 2 ^ 468 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G036082E0AtanP5 * (q11EdgeS001G036082E0AtanDown ^ 2)) = q11EdgeS001G036082E0AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G036082E0AtanDown ^ 2) 5 q11EdgeS001G036082E0AtanP5 q11EdgeS001G036082E0AtanP6 q11EdgeS001G036082E0AtanP5_exact hBridge19
def q11EdgeS001G036082E0AtanSeries : QI := ⟨((117130847334388935224786483931459113556549120685560880256111331391582781129979161267927449944197716464689243379693113819952589713730918637734409110020350391 : Rat) / (5005 * 2 ^ 507)), ((117130847336296221534468944962394051333569935396431487752744017738196544758308955885618425888457930471264554638795430181736815189353362040956242869825904201 : Rat) / (5005 * 2 ^ 507))⟩
def q11EdgeS001G036082E0AtanShifted : QI := ⟨((117130847334388935224786483931459113556549120685560880256111331391582781129979161267927449944197716464689243379693113819952589713730918637734409110020350391 : Rat) / (5005 * 2 ^ 507)), ((117130847336296221534468944962394051333569935396431487752744017738196544758308955885618425888457930471264554638795430181736815189353362040956242869825904201 : Rat) / (5005 * 2 ^ 507))⟩
def q11EdgeS001G036082E0AtanPositive : QI := ⟨((60595151660501204758867008079965726137940183392132616264177248676082147078051328685269779163063334222712125450829597238348774505369984994999539358995636814318043808952219 : Rat) / (95462799072265625 * 2 ^ 507)), ((60595151660537583358418548184376810492627818126243425077291663542500964765314868448300337019068119141321313569169911198576167573725923788614471580903697534781384986693733 : Rat) / (95462799072265625 * 2 ^ 507))⟩
def q11EdgeS001G036082E0AtanValue : QI := ⟨((1665695979589 : Rat) / 1099511627776), ((1665695979591 : Rat) / 1099511627776)⟩
private theorem root158SharedFracBridge_3ade033a3c5e0418 : q11EdgeS001G036082E0AtanSeries.lo = N3.frac (117130847334388935224786483931459113556549120685560880256111331391582781129979161267927449944197716464689243379693113819952589713730918637734409110020350391) (((5005 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS001G036082E0AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_5000a9a8c401bda5 : q11EdgeS001G036082E0AtanSeries.hi = N3.frac (117130847336296221534468944962394051333569935396431487752744017738196544758308955885618425888457930471264554638795430181736815189353362040956242869825904201) (((5005 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS001G036082E0AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G036082E0AtanSeries_exact : atser q11EdgeS001G036082E0AtanRatio = q11EdgeS001G036082E0AtanSeries := by
  refine q11Atser082_exact q11EdgeS001G036082E0AtanRatio q11EdgeS001G036082E0AtanDown q11EdgeS001G036082E0AtanUp q11EdgeS001G036082E0AtanH0 q11EdgeS001G036082E0AtanP6 q11EdgeS001G036082E0AtanSeries
    q11EdgeS001G036082E0AtanDown_exact q11EdgeS001G036082E0AtanUp_exact q11EdgeS001G036082E0AtanH0_exact q11EdgeS001G036082E0AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G036082E0AtanDown = N3.frac (30738395241) (549755813888) := rfl
  have hBridge5 : q11EdgeS001G036082E0AtanUp = N3.frac (61476790483) (1099511627776) := rfl
  have hBridge6 : q11EdgeS001G036082E0AtanH0 = N3.frac (969855605791294938325802790767709580339710492733337757954735780556207614775662143826521655149578028716967824999631647213) (((385 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_76bed06beec6b7d6
  have hBridge7 : q11EdgeS001G036082E0AtanP6 = N3.frac (711498987816511843099893544244697372417074677666539631432232975340319929132799322360023854233667604095457677500967022645424481) (((1 * 2 ^ 468 : Nat) : Int)) := root158SharedFracBridge_b0ba5ca03576d5ee
  have hInt8 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt9 : 0 < (549755813888 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 549755813887 rfl
  have hInt10 : (0 : Int) * 549755813888 ≤ (30738395241 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 30738395241 rfl
  have hBridge11 : (0 : Rat) ≤ q11EdgeS001G036082E0AtanDown := by simpa only [hBridge1, hBridge4] using N3.le hInt8 hInt9 hInt10
  have hInt12 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((385 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt14 : (((385 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt15 : (30738395241 : Int) * (969855605791294938325802790767709580339710492733337757954735780556207614775662143826521655149578028716967824999631647213 : Int) * (((385 * 2 ^ 429 : Nat) : Int) : Int) = (29811804937512312371461245011238682900784264173152194421161460210461352479028174524421010774233232421071805127918798251445070113333 : Int) * 549755813888 * ((385 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS001G036082E0AtanDown * q11EdgeS001G036082E0AtanH0) = N3.frac (29811804937512312371461245011238682900784264173152194421161460210461352479028174524421010774233232421071805127918798251445070113333) (((385 * 2 ^ 429 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hInt17 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt19 : (((1 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (30738395241 : Int) * (711498987816511843099893544244697372417074677666539631432232975340319929132799322360023854233667604095457677500967022645424481 : Int) * (((1 * 2 ^ 507 : Nat) : Int) : Int) = (21870337101075384619161906408017828651790212939126770791754444103204160465073095947439382129622645983703688383812637501782055097195294921 : Int) * 549755813888 * ((1 * 2 ^ 468 : Nat) : Int) := rfl
  have hBridge21 : (q11EdgeS001G036082E0AtanDown * q11EdgeS001G036082E0AtanP6) = N3.frac (21870337101075384619161906408017828651790212939126770791754444103204160465073095947439382129622645983703688383812637501782055097195294921) (((1 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt23 : (((1 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (((13 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt26 : (13 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (21870337101075384619161906408017828651790212939126770791754444103204160465073095947439382129622645983703688383812637501782055097195294921 : Int) * 1 * (((13 * 2 ^ 507 : Nat) : Int) : Int) = (21870337101075384619161906408017828651790212939126770791754444103204160465073095947439382129622645983703688383812637501782055097195294921 : Int) * ((1 * 2 ^ 507 : Nat) : Int) * (13 : Int) := rfl
  have hBridge28 : ((q11EdgeS001G036082E0AtanDown * q11EdgeS001G036082E0AtanP6) / (13 : Rat)) = N3.frac (21870337101075384619161906408017828651790212939126770791754444103204160465073095947439382129622645983703688383812637501782055097195294921) (((13 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge21 hBridge22).trans (N3.div hInt23 hInt26 hInt24 hInt25 hInt27)
  have hInt29 : (((385 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt30 : (((13 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt31 : (((5005 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt32 : ((29811804937512312371461245011238682900784264173152194421161460210461352479028174524421010774233232421071805127918798251445070113333 : Int) * ((13 * 2 ^ 507 : Nat) : Int) - (21870337101075384619161906408017828651790212939126770791754444103204160465073095947439382129622645983703688383812637501782055097195294921 : Int) * ((385 * 2 ^ 429 : Nat) : Int)) * (((5005 * 2 ^ 507 : Nat) : Int) : Int) = (117130847334388935224786483931459113556549120685560880256111331391582781129979161267927449944197716464689243379693113819952589713730918637734409110020350391 : Int) * ((385 * 2 ^ 429 : Nat) : Int) * ((13 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge33 : ((q11EdgeS001G036082E0AtanDown * q11EdgeS001G036082E0AtanH0) - ((q11EdgeS001G036082E0AtanDown * q11EdgeS001G036082E0AtanP6) / (13 : Rat))) = N3.frac (117130847334388935224786483931459113556549120685560880256111331391582781129979161267927449944197716464689243379693113819952589713730918637734409110020350391) (((5005 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge28).trans (N3.sub hInt29 hInt30 hInt31 hInt32)
  have hInt34 : (((385 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt35 : (((13 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt36 : (((5005 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt37 : ((29811804937512312371461245011238682900784264173152194421161460210461352479028174524421010774233232421071805127918798251445070113333 : Int) * ((13 * 2 ^ 507 : Nat) : Int) + (21870337101075384619161906408017828651790212939126770791754444103204160465073095947439382129622645983703688383812637501782055097195294921 : Int) * ((385 * 2 ^ 429 : Nat) : Int)) * (((5005 * 2 ^ 507 : Nat) : Int) : Int) = (117130847334388952064946051759505270311217054859288942134575294519196290780901120735131008050481595993013483189130521271792645249461795009916833950397439561 : Int) * ((385 * 2 ^ 429 : Nat) : Int) * ((13 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge38 : ((q11EdgeS001G036082E0AtanDown * q11EdgeS001G036082E0AtanH0) + ((q11EdgeS001G036082E0AtanDown * q11EdgeS001G036082E0AtanP6) / (13 : Rat))) = N3.frac (117130847334388952064946051759505270311217054859288942134575294519196290780901120735131008050481595993013483189130521271792645249461795009916833950397439561) (((5005 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge28).trans (N3.add hInt34 hInt35 hInt36 hInt37)
  have hInt39 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((61476790483 : Int) * 549755813888 - (30738395241 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 549755813888 := rfl
  have hBridge43 : (q11EdgeS001G036082E0AtanUp - q11EdgeS001G036082E0AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (((5005 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt45 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (((5005 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt47 : ((117130847334388952064946051759505270311217054859288942134575294519196290780901120735131008050481595993013483189130521271792645249461795009916833950397439561 : Int) * 1099511627776 + (1 : Int) * ((5005 * 2 ^ 507 : Nat) : Int)) * (((5005 * 2 ^ 507 : Nat) : Int) : Int) = (117130847336296221534468944962394051333569935396431487752744017738196544758308955885618425888457930471264554638795430181736815189353362040956242869825904201 : Int) * ((5005 * 2 ^ 507 : Nat) : Int) * 1099511627776 := rfl
  have hBridge48 : (((q11EdgeS001G036082E0AtanDown * q11EdgeS001G036082E0AtanH0) + ((q11EdgeS001G036082E0AtanDown * q11EdgeS001G036082E0AtanP6) / (13 : Rat))) + (q11EdgeS001G036082E0AtanUp - q11EdgeS001G036082E0AtanDown)) = N3.frac (117130847336296221534468944962394051333569935396431487752744017738196544758308955885618425888457930471264554638795430181736815189353362040956242869825904201) (((5005 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge38 hBridge43).trans (N3.add hInt44 hInt45 hInt46 hInt47)
  have hInt49 : (2 : Nat) * 6 + 1 = 13 := rfl
  have hBridge50 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt49
  have hBridge51 : q11EdgeS001G036082E0AtanSeries.lo = N3.frac (117130847334388935224786483931459113556549120685560880256111331391582781129979161267927449944197716464689243379693113819952589713730918637734409110020350391) (((5005 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_3ade033a3c5e0418
  have hBridge52 : q11EdgeS001G036082E0AtanSeries.hi = N3.frac (117130847336296221534468944962394051333569935396431487752744017738196544758308955885618425888457930471264554638795430181736815189353362040956242869825904201) (((5005 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_5000a9a8c401bda5
  have hInt53 : (((5005 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt54 : (((5005 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt55 : (117130847334388935224786483931459113556549120685560880256111331391582781129979161267927449944197716464689243379693113819952589713730918637734409110020350391 : Int) * ((5005 * 2 ^ 507 : Nat) : Int) = (117130847334388935224786483931459113556549120685560880256111331391582781129979161267927449944197716464689243379693113819952589713730918637734409110020350391 : Int) * ((5005 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge56 : ((q11EdgeS001G036082E0AtanDown * q11EdgeS001G036082E0AtanH0) - ((q11EdgeS001G036082E0AtanDown * q11EdgeS001G036082E0AtanP6) / (13 : Rat))) = q11EdgeS001G036082E0AtanSeries.lo := by simpa only [hBridge33, hBridge51] using N3.eq hInt53 hInt54 hInt55
  have hInt57 : (((5005 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt58 : (((5005 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt59 : (117130847336296221534468944962394051333569935396431487752744017738196544758308955885618425888457930471264554638795430181736815189353362040956242869825904201 : Int) * ((5005 * 2 ^ 507 : Nat) : Int) = (117130847336296221534468944962394051333569935396431487752744017738196544758308955885618425888457930471264554638795430181736815189353362040956242869825904201 : Int) * ((5005 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge60 : (((q11EdgeS001G036082E0AtanDown * q11EdgeS001G036082E0AtanH0) + ((q11EdgeS001G036082E0AtanDown * q11EdgeS001G036082E0AtanP6) / (13 : Rat))) + (q11EdgeS001G036082E0AtanUp - q11EdgeS001G036082E0AtanDown)) = q11EdgeS001G036082E0AtanSeries.hi := by simpa only [hBridge48, hBridge52] using N3.eq hInt57 hInt58 hInt59
  simp only [q11QIFields082, q11AtserFinish082, abs_of_nonneg hBridge11, nAtan, hBridge50]
  exact ⟨hBridge56, hBridge60⟩
private theorem root158SharedFracBridge_f1e32bfcfc0721e1 : q11EdgeS001G036082E0AtanShifted.lo = N3.frac (117130847334388935224786483931459113556549120685560880256111331391582781129979161267927449944197716464689243379693113819952589713730918637734409110020350391) (((5005 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS001G036082E0AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_97b2cd66e5be32e7 : q11EdgeS001G036082E0AtanShifted.hi = N3.frac (117130847336296221534468944962394051333569935396431487752744017738196544758308955885618425888457930471264554638795430181736815189353362040956242869825904201) (((5005 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS001G036082E0AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G036082E0AtanShifted_exact : atanS q11EdgeS001G036082E0AtanReduced = q11EdgeS001G036082E0AtanShifted := by
  refine q11AtanS082_exact q11EdgeS001G036082E0AtanReduced q11EdgeS001G036082E0AtanRatio q11EdgeS001G036082E0AtanIndex q11EdgeS001G036082E0AtanSeries q11EdgeS001G036082E0AtanShifted
    q11EdgeS001G036082E0AtanIndex_exact q11EdgeS001G036082E0AtanRatio_exact q11EdgeS001G036082E0AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G036082E0AtanSeries.lo = N3.frac (117130847334388935224786483931459113556549120685560880256111331391582781129979161267927449944197716464689243379693113819952589713730918637734409110020350391) (((5005 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_3ade033a3c5e0418
  have hBridge5 : q11EdgeS001G036082E0AtanSeries.hi = N3.frac (117130847336296221534468944962394051333569935396431487752744017738196544758308955885618425888457930471264554638795430181736815189353362040956242869825904201) (((5005 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_5000a9a8c401bda5
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (((5005 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt8 : (((5005 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt9 : ((0 : Int) * ((5005 * 2 ^ 507 : Nat) : Int) + (117130847334388935224786483931459113556549120685560880256111331391582781129979161267927449944197716464689243379693113819952589713730918637734409110020350391 : Int) * 1) * (((5005 * 2 ^ 507 : Nat) : Int) : Int) = (117130847334388935224786483931459113556549120685560880256111331391582781129979161267927449944197716464689243379693113819952589713730918637734409110020350391 : Int) * 1 * ((5005 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge10 : ((0 : Rat) + q11EdgeS001G036082E0AtanSeries.lo) = N3.frac (117130847334388935224786483931459113556549120685560880256111331391582781129979161267927449944197716464689243379693113819952589713730918637734409110020350391) (((5005 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge4).trans (N3.add hInt6 hInt7 hInt8 hInt9)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((5005 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt13 : (((5005 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt14 : ((0 : Int) * ((5005 * 2 ^ 507 : Nat) : Int) + (117130847336296221534468944962394051333569935396431487752744017738196544758308955885618425888457930471264554638795430181736815189353362040956242869825904201 : Int) * 1) * (((5005 * 2 ^ 507 : Nat) : Int) : Int) = (117130847336296221534468944962394051333569935396431487752744017738196544758308955885618425888457930471264554638795430181736815189353362040956242869825904201 : Int) * 1 * ((5005 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge15 : ((0 : Rat) + q11EdgeS001G036082E0AtanSeries.hi) = N3.frac (117130847336296221534468944962394051333569935396431487752744017738196544758308955885618425888457930471264554638795430181736815189353362040956242869825904201) (((5005 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge5).trans (N3.add hInt11 hInt12 hInt13 hInt14)
  have hBridge16 : q11EdgeS001G036082E0AtanShifted.lo = N3.frac (117130847334388935224786483931459113556549120685560880256111331391582781129979161267927449944197716464689243379693113819952589713730918637734409110020350391) (((5005 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_f1e32bfcfc0721e1
  have hBridge17 : q11EdgeS001G036082E0AtanShifted.hi = N3.frac (117130847336296221534468944962394051333569935396431487752744017738196544758308955885618425888457930471264554638795430181736815189353362040956242869825904201) (((5005 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_97b2cd66e5be32e7
  have hInt18 : (((5005 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt19 : (((5005 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt20 : (117130847334388935224786483931459113556549120685560880256111331391582781129979161267927449944197716464689243379693113819952589713730918637734409110020350391 : Int) * ((5005 * 2 ^ 507 : Nat) : Int) = (117130847334388935224786483931459113556549120685560880256111331391582781129979161267927449944197716464689243379693113819952589713730918637734409110020350391 : Int) * ((5005 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge21 : ((0 : Rat) + q11EdgeS001G036082E0AtanSeries.lo) = q11EdgeS001G036082E0AtanShifted.lo := by simpa only [hBridge10, hBridge16] using N3.eq hInt18 hInt19 hInt20
  have hInt22 : (((5005 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt23 : (((5005 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt24 : (117130847336296221534468944962394051333569935396431487752744017738196544758308955885618425888457930471264554638795430181736815189353362040956242869825904201 : Int) * ((5005 * 2 ^ 507 : Nat) : Int) = (117130847336296221534468944962394051333569935396431487752744017738196544758308955885618425888457930471264554638795430181736815189353362040956242869825904201 : Int) * ((5005 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge25 : ((0 : Rat) + q11EdgeS001G036082E0AtanSeries.hi) = q11EdgeS001G036082E0AtanShifted.hi := by simpa only [hBridge15, hBridge17] using N3.eq hInt22 hInt23 hInt24
  simp only [q11QIFields082, q11EdgeS001G036082E0AtanIndex, atTab, add, pt]
  exact ⟨hBridge21, hBridge25⟩
private theorem root158SharedFracBridge_1ad9fb8bbc6cd91e : q11EdgeS001G036082E0AtanPositive.lo = N3.frac (60595151660501204758867008079965726137940183392132616264177248676082147078051328685269779163063334222712125450829597238348774505369984994999539358995636814318043808952219) (((95462799072265625 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS001G036082E0AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_5d977d3ef9495c0c : q11EdgeS001G036082E0AtanPositive.hi = N3.frac (60595151660537583358418548184376810492627818126243425077291663542500964765314868448300337019068119141321313569169911198576167573725923788614471580903697534781384986693733) (((95462799072265625 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS001G036082E0AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G036082E0AtanPositive_exact : atanP q11EdgeS001G036082E0AtanMagnitude = q11EdgeS001G036082E0AtanPositive := by
  refine q11AtanP082_exact q11EdgeS001G036082E0AtanMagnitude q11EdgeS001G036082E0AtanReduced q11EdgeS001G036082E0AtanShifted q11EdgeS001G036082E0AtanPositive
    q11EdgeS001G036082E0AtanReduced_exact q11EdgeS001G036082E0AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G036082E0AtanMagnitude = N3.frac (46989877209039669481) (2627336321875000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (2627336321875000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2627336321874999999 rfl
  have hInt7 : (1 : Int) * 2627336321875000000 < (46989877209039669481 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 44362540887164669480 rfl
  have hBridge8 : (1 : Rat) < q11EdgeS001G036082E0AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS001G036082E0AtanShifted.lo = N3.frac (117130847334388935224786483931459113556549120685560880256111331391582781129979161267927449944197716464689243379693113819952589713730918637734409110020350391) (((5005 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_f1e32bfcfc0721e1
  have hBridge24 : q11EdgeS001G036082E0AtanShifted.hi = N3.frac (117130847336296221534468944962394051333569935396431487752744017738196544758308955885618425888457930471264554638795430181736815189353362040956242869825904201) (((5005 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_97b2cd66e5be32e7
  have hInt25 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (((5005 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt32 : (((95462799072265625 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt33 : ((157079632679489661923 : Int) * ((5005 * 2 ^ 507 : Nat) : Int) - (117130847336296221534468944962394051333569935396431487752744017738196544758308955885618425888457930471264554638795430181736815189353362040956242869825904201 : Int) * 100000000000000000000) * (((95462799072265625 * 2 ^ 507 : Nat) : Int) : Int) = (60595151660501204758867008079965726137940183392132616264177248676082147078051328685269779163063334222712125450829597238348774505369984994999539358995636814318043808952219 : Int) * 100000000000000000000 * ((5005 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS001G036082E0AtanShifted.hi) = N3.frac (60595151660501204758867008079965726137940183392132616264177248676082147078051328685269779163063334222712125450829597238348774505369984994999539358995636814318043808952219) (((95462799072265625 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (((5005 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt42 : (((95462799072265625 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt43 : ((314159265358979323847 : Int) * ((5005 * 2 ^ 507 : Nat) : Int) - (117130847334388935224786483931459113556549120685560880256111331391582781129979161267927449944197716464689243379693113819952589713730918637734409110020350391 : Int) * 200000000000000000000) * (((95462799072265625 * 2 ^ 507 : Nat) : Int) : Int) = (60595151660537583358418548184376810492627818126243425077291663542500964765314868448300337019068119141321313569169911198576167573725923788614471580903697534781384986693733 : Int) * 200000000000000000000 * ((5005 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS001G036082E0AtanShifted.lo) = N3.frac (60595151660537583358418548184376810492627818126243425077291663542500964765314868448300337019068119141321313569169911198576167573725923788614471580903697534781384986693733) (((95462799072265625 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS001G036082E0AtanPositive.lo = N3.frac (60595151660501204758867008079965726137940183392132616264177248676082147078051328685269779163063334222712125450829597238348774505369984994999539358995636814318043808952219) (((95462799072265625 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_1ad9fb8bbc6cd91e
  have hBridge46 : q11EdgeS001G036082E0AtanPositive.hi = N3.frac (60595151660537583358418548184376810492627818126243425077291663542500964765314868448300337019068119141321313569169911198576167573725923788614471580903697534781384986693733) (((95462799072265625 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_5d977d3ef9495c0c
  have hInt47 : (((95462799072265625 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt48 : (((95462799072265625 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt49 : (60595151660501204758867008079965726137940183392132616264177248676082147078051328685269779163063334222712125450829597238348774505369984994999539358995636814318043808952219 : Int) * ((95462799072265625 * 2 ^ 507 : Nat) : Int) = (60595151660501204758867008079965726137940183392132616264177248676082147078051328685269779163063334222712125450829597238348774505369984994999539358995636814318043808952219 : Int) * ((95462799072265625 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS001G036082E0AtanShifted.hi) = q11EdgeS001G036082E0AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((95462799072265625 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt52 : (((95462799072265625 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt53 : (60595151660537583358418548184376810492627818126243425077291663542500964765314868448300337019068119141321313569169911198576167573725923788614471580903697534781384986693733 : Int) * ((95462799072265625 * 2 ^ 507 : Nat) : Int) = (60595151660537583358418548184376810492627818126243425077291663542500964765314868448300337019068119141321313569169911198576167573725923788614471580903697534781384986693733 : Int) * ((95462799072265625 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS001G036082E0AtanShifted.lo) = q11EdgeS001G036082E0AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS001G036082E0AtanValue_exact : atanI q11EdgeS001G036082E0AtanArgument = q11EdgeS001G036082E0AtanValue := by
  refine q11AtanI082_exact q11EdgeS001G036082E0AtanArgument q11EdgeS001G036082E0AtanMagnitude q11EdgeS001G036082E0AtanPositive q11EdgeS001G036082E0AtanValue
    q11EdgeS001G036082E0AtanMagnitude_exact q11EdgeS001G036082E0AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G036082E0AtanArgument = N3.frac (46989877209039669481) (2627336321875000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (2627336321875000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2627336321874999999 rfl
  have hInt7 : (0 : Int) * 2627336321875000000 ≤ (46989877209039669481 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 46989877209039669481 rfl
  have hBridge8 : (0 : Rat) ≤ q11EdgeS001G036082E0AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS001G036082E0AtanPositive.lo = N3.frac (60595151660501204758867008079965726137940183392132616264177248676082147078051328685269779163063334222712125450829597238348774505369984994999539358995636814318043808952219) (((95462799072265625 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_1ad9fb8bbc6cd91e
  have hBridge10 : q11EdgeS001G036082E0AtanPositive.hi = N3.frac (60595151660537583358418548184376810492627818126243425077291663542500964765314868448300337019068119141321313569169911198576167573725923788614471580903697534781384986693733) (((95462799072265625 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_5d977d3ef9495c0c
  have hInt11 : 0 < ((95462799072265625 * 2 ^ 507) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 95462799072265625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt12 : (1665695979589 : Int) * ((95462799072265625 * 2 ^ 507 : Nat) : Int) ≤ (60595151660501204758867008079965726137940183392132616264177248676082147078051328685269779163063334222712125450829597238348774505369984994999539358995636814318043808952219 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 20082118139393103924304241529575485363119100521531766219750281487755560660589685180596506220219183420857780540942258372812690316674289838057543707244211749133473697234944 rfl
  have hInt13 : (60595151660501204758867008079965726137940183392132616264177248676082147078051328685269779163063334222712125450829597238348774505369984994999539358995636814318043808952219 : Int) * 1099511627776 < ((1665695979589 : Int)+1) * ((95462799072265625 * 2 ^ 507 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 19916221686095641337941887456318395879176537760805976141977924804532402354560207756880951817112726507218849962130100405022105506109295103914891059808588250866526302765055 rfl
  have hBridge14 : (rdn q11EdgeS001G036082E0AtanPositive.lo) = N3.frac (1665695979589) 1099511627776 := root129_rdn_cert (1665695979589 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((95462799072265625 * 2 ^ 507) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 95462799072265625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt16 : ((1665695979591 : Int)-1) * ((95462799072265625 * 2 ^ 507 : Nat) : Int) < (60595151660537583358418548184376810492627818126243425077291663542500964765314868448300337019068119141321313569169911198576167573725923788614471580903697534781384986693733 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 20082471523029482470834469223529406642315812302550889763949910275981905590869767328284730087651375478938271970387775287995393618070547546129400312286983023354471207927807 rfl
  have hInt17 : (60595151660537583358418548184376810492627818126243425077291663542500964765314868448300337019068119141321313569169911198576167573725923788614471580903697534781384986693733 : Int) * 1099511627776 ≤ (1665695979591 : Int) * ((95462799072265625 * 2 ^ 507 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 19915868302459262791411659762364474599979825979786852597778296016306057424280125609192727949680534449138358532684583489839402204713037395843034454765816976645528792072192 rfl
  have hBridge18 : (rup q11EdgeS001G036082E0AtanPositive.hi) = N3.frac (1665695979591) 1099511627776 := root129_rup_cert (1665695979591 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS001G036082E0AtanValue.lo = N3.frac (1665695979589) (1099511627776) := rfl
  have hBridge20 : q11EdgeS001G036082E0AtanValue.hi = N3.frac (1665695979591) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1665695979589 : Int) * 1099511627776 = (1665695979589 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn q11EdgeS001G036082E0AtanPositive.lo) = q11EdgeS001G036082E0AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1665695979591 : Int) * 1099511627776 = (1665695979591 : Int) * 1099511627776 := rfl
  have hBridge28 : (rup q11EdgeS001G036082E0AtanPositive.hi) = q11EdgeS001G036082E0AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS001G036082E0 : EV := ⟨⟨((-51752416281 : Rat) / 549755813888), ((-51752416133 : Rat) / 549755813888)⟩, ⟨((481603922027 : Rat) / 549755813888), ((963207844177 : Rat) / 1099511627776)⟩, ⟨((1665695979589 : Rat) / 1099511627776), ((1665695979591 : Rat) / 1099511627776)⟩⟩
theorem q11EdgeS001G036082E0AtU_exact : edge q11EdgeS001G036082E0U q11EdgeS001G036082Y = q11EdgeS001G036082E0 := by
  refine q11Edge082_exact q11EdgeS001G036082E0U q11EdgeS001G036082Y q11EdgeS001G036082E0LogArgument q11EdgeS001G036082E0AtanArgument q11EdgeS001G036082E0LogValue q11EdgeS001G036082E0AtanValue q11EdgeS001G036082E0
    q11EdgeS001G036082E0LogArgument_exact q11EdgeS001G036082E0AtanArgument_exact q11EdgeS001G036082E0LogValue_exact q11EdgeS001G036082E0AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G036082E0U = N3.frac (46989877209039669481) (19598645412518845000) := rfl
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
  have hInt18 : (0 : Int) * 19598645412518845000 ≤ (46989877209039669481 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 46989877209039669481 rfl
  have hBridge19 : (0 : Rat) ≤ q11EdgeS001G036082E0U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt21 : 0 < (3919729082503769 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 3919729082503768 rfl
  have hInt22 : (0 : Int) * 3919729082503769 ≤ (525467264375000 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 525467264375000 rfl
  have hBridge23 : (0 : Rat) ≤ q11EdgeS001G036082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS001G036082E0LogValue.lo = N3.frac (481603922027) (274877906944) := rfl
  have hBridge25 : q11EdgeS001G036082E0LogValue.hi = N3.frac (963207844177) (549755813888) := rfl
  have hInt26 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) * (481603922027 : Int) * (549755813888 : Int) = (481603922027 : Int) * 2 * 274877906944 := rfl
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS001G036082E0LogValue.lo) = N3.frac (481603922027) (549755813888) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1 : Int) * (963207844177 : Int) * (1099511627776 : Int) = (963207844177 : Int) * 2 * 549755813888 := rfl
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS001G036082E0LogValue.hi) = N3.frac (963207844177) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS001G036082E0AtanValue.lo = N3.frac (1665695979589) (1099511627776) := rfl
  have hBridge37 : q11EdgeS001G036082E0AtanValue.hi = N3.frac (1665695979591) (1099511627776) := rfl
  have hInt38 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : ((481603922027 : Int) * 1 - (1 : Int) * 549755813888) * (549755813888 : Int) = (-68151891861 : Int) * 549755813888 * 1 := rfl
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G036082E0LogValue.lo) - (1 : Rat)) = N3.frac (-68151891861) (549755813888) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (19598645412518845000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt44 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (10774469259861615137112719360000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (46989877209039669481 : Int) * (-68151891861 : Int) * (10774469259861615137112719360000 : Int) = (-3202449030112140046128293994141 : Int) * 19598645412518845000 * 549755813888 := rfl
  have hBridge47 : (q11EdgeS001G036082E0U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G036082E0LogValue.lo) - (1 : Rat))) = N3.frac (-3202449030112140046128293994141) (10774469259861615137112719360000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (3919729082503769 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt50 : (538723462993080756855635968 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (525467264375000 : Int) * (1665695979589 : Int) * (538723462993080756855635968 : Int) = (109408588709383458355234375 : Int) * 3919729082503769 * 1099511627776 := rfl
  have hBridge52 : (q11EdgeS001G036082Y * q11EdgeS001G036082E0AtanValue.lo) = N3.frac (109408588709383458355234375) (538723462993080756855635968) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (10774469259861615137112719360000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (538723462993080756855635968 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt55 : (10774469259861615137112719360000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt56 : ((-3202449030112140046128293994141 : Int) * 538723462993080756855635968 + (109408588709383458355234375 : Int) * 10774469259861615137112719360000) * (10774469259861615137112719360000 : Int) = (-1014277255924470879023606494141 : Int) * 10774469259861615137112719360000 * 538723462993080756855635968 := rfl
  have hBridge57 : ((q11EdgeS001G036082E0U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G036082E0LogValue.lo) - (1 : Rat))) + (q11EdgeS001G036082Y * q11EdgeS001G036082E0AtanValue.lo)) = N3.frac (-1014277255924470879023606494141) (10774469259861615137112719360000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt59 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt60 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt61 : ((963207844177 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (-136303783599 : Int) * 1099511627776 * 1 := rfl
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G036082E0LogValue.hi) - (1 : Rat)) = N3.frac (-136303783599) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (19598645412518845000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt64 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt65 : (21548938519723230274225438720000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt66 : (46989877209039669481 : Int) * (-136303783599 : Int) * (21548938519723230274225438720000 : Int) = (-6404898054444525195544708642119 : Int) * 19598645412518845000 * 1099511627776 := rfl
  have hBridge67 : (q11EdgeS001G036082E0U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G036082E0LogValue.hi) - (1 : Rat))) = N3.frac (-6404898054444525195544708642119) (21548938519723230274225438720000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (3919729082503769 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : (538723462993080756855635968 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt71 : (525467264375000 : Int) * (1665695979591 : Int) * (538723462993080756855635968 : Int) = (109408588709514825171328125 : Int) * 3919729082503769 * 1099511627776 := rfl
  have hBridge72 : (q11EdgeS001G036082Y * q11EdgeS001G036082E0AtanValue.hi) = N3.frac (109408588709514825171328125) (538723462993080756855635968) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (21548938519723230274225438720000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (538723462993080756855635968 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (21548938519723230274225438720000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : ((-6404898054444525195544708642119 : Int) * 538723462993080756855635968 + (109408588709514825171328125 : Int) * 21548938519723230274225438720000) * (21548938519723230274225438720000 : Int) = (-2028554506063932188691583642119 : Int) * 21548938519723230274225438720000 * 538723462993080756855635968 := rfl
  have hBridge77 : ((q11EdgeS001G036082E0U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G036082E0LogValue.hi) - (1 : Rat))) + (q11EdgeS001G036082Y * q11EdgeS001G036082E0AtanValue.hi)) = N3.frac (-2028554506063932188691583642119) (21548938519723230274225438720000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (10774469259861615137112719360000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt79 : (-103504832562 : Int) * 10774469259861615137112719360000 ≤ (-1014277255924470879023606494141 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 8703026150981539574240283459584 rfl
  have hInt80 : (-1014277255924470879023606494141 : Int) * 1099511627776 < ((-103504832562 : Int)+1) * 10774469259861615137112719360000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2071443108880075562872435900415 rfl
  have hBridge81 : (rdn ((q11EdgeS001G036082E0U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G036082E0LogValue.lo) - (1 : Rat))) + (q11EdgeS001G036082Y * q11EdgeS001G036082E0AtanValue.lo))) = N3.frac (-103504832562) 1099511627776 := root129_rdn_cert (-103504832562 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (21548938519723230274225438720000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt83 : ((-103504832266 : Int)-1) * 21548938519723230274225438720000 < (-2028554506063932188691583642119 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 21154477285554938080570854342655 rfl
  have hInt84 : (-2028554506063932188691583642119 : Int) * 1099511627776 ≤ (-103504832266 : Int) * 21548938519723230274225438720000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 394461234168292193654584377344 rfl
  have hBridge85 : (rup ((q11EdgeS001G036082E0U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G036082E0LogValue.hi) - (1 : Rat))) + (q11EdgeS001G036082Y * q11EdgeS001G036082E0AtanValue.hi))) = N3.frac (-103504832266) 1099511627776 := root129_rup_cert (-103504832266 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS001G036082E0.g.lo = N3.frac (-51752416281) (549755813888) := rfl
  have hInt87 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (-103504832562 : Int) * 549755813888 = (-51752416281 : Int) * 1099511627776 := rfl
  have hBridge90 : (rdn ((q11EdgeS001G036082E0U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G036082E0LogValue.lo) - (1 : Rat))) + (q11EdgeS001G036082Y * q11EdgeS001G036082E0AtanValue.lo))) = q11EdgeS001G036082E0.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS001G036082E0.g.hi = N3.frac (-51752416133) (549755813888) := rfl
  have hInt92 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (-103504832266 : Int) * 549755813888 = (-51752416133 : Int) * 1099511627776 := rfl
  have hBridge95 : (rup ((q11EdgeS001G036082E0U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G036082E0LogValue.hi) - (1 : Rat))) + (q11EdgeS001G036082Y * q11EdgeS001G036082E0AtanValue.hi))) = q11EdgeS001G036082E0.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS001G036082E0.l.lo = N3.frac (481603922027) (549755813888) := rfl
  have hInt97 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (481603922027 : Int) * 549755813888 = (481603922027 : Int) * 549755813888 := rfl
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS001G036082E0LogValue.lo) = q11EdgeS001G036082E0.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS001G036082E0.l.hi = N3.frac (963207844177) (1099511627776) := rfl
  have hInt102 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (963207844177 : Int) * 1099511627776 = (963207844177 : Int) * 1099511627776 := rfl
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS001G036082E0LogValue.hi) = q11EdgeS001G036082E0.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS001G036082E0.a.lo = N3.frac (1665695979589) (1099511627776) := rfl
  have hInt107 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (1665695979589 : Int) * 1099511627776 = (1665695979589 : Int) * 1099511627776 := rfl
  have hBridge110 : q11EdgeS001G036082E0AtanValue.lo = q11EdgeS001G036082E0.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS001G036082E0.a.hi = N3.frac (1665695979591) (1099511627776) := rfl
  have hInt112 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt113 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt114 : (1665695979591 : Int) * 1099511627776 = (1665695979591 : Int) * 1099511627776 := rfl
  have hBridge115 : q11EdgeS001G036082E0AtanValue.hi = q11EdgeS001G036082E0.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS001G036082E0_exact : edge (q11EdgeS001G036082X) q11EdgeS001G036082Y = q11EdgeS001G036082E0 := by
  rw [q11EdgeS001G036082E0U_exact]
  exact q11EdgeS001G036082E0AtU_exact

end Li2Lean.P0.Q11Data
end
