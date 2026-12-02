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
def q11EdgeS001G036082P04U : Rat := ((32290893149650535731 : Rat) / 19598645412518845000)
def q11EdgeS001G036082P04LogArgument : Rat := ((1049604676550391549363594035575307704361 : Rat) / 384106902005645968101847480134025000000)
def q11EdgeS001G036082P04AtanArgument : Rat := ((32290893149650535731 : Rat) / 2627336321875000000)
theorem q11EdgeS001G036082P04U_exact : q11EdgeS001G036082X - pinnedEdge 4 = q11EdgeS001G036082P04U := by
  have hBridge1 : q11EdgeS001G036082X = N3.frac (46989877209039669481) (19598645412518845000) := rfl
  have hBridge2 : pinnedEdge 4 = N3.frac (24) (32) := by simp only [pinnedEdge, pinnedEdge32Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (19598645412518845000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (32 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (19598645412518845000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((46989877209039669481 : Int) * 32 - (24 : Int) * 19598645412518845000) * (19598645412518845000 : Int) = (32290893149650535731 : Int) * 19598645412518845000 * 32 := rfl
  have hBridge7 : (q11EdgeS001G036082X - pinnedEdge 4) = N3.frac (32290893149650535731) (19598645412518845000) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS001G036082P04U = N3.frac (32290893149650535731) (19598645412518845000) := rfl
  have hInt9 : (19598645412518845000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (19598645412518845000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (32290893149650535731 : Int) * 19598645412518845000 = (32290893149650535731 : Int) * 19598645412518845000 := rfl
  have hBridge12 : (q11EdgeS001G036082X - pinnedEdge 4) = q11EdgeS001G036082P04U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS001G036082P04LogArgument_exact : q11EdgeS001G036082P04U ^ 2 + q11EdgeS001G036082Y ^ 2 = q11EdgeS001G036082P04LogArgument := by
  have hBridge1 : q11EdgeS001G036082P04U = N3.frac (32290893149650535731) (19598645412518845000) := rfl
  have hInt2 : (19598645412518845000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (19598645412518845000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (384106902005645968101847480134025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (32290893149650535731 : Int) * (32290893149650535731 : Int) * (384106902005645968101847480134025000000 : Int) = (1042701780402147895760078410575307704361 : Int) * 19598645412518845000 * 19598645412518845000 := rfl
  have hBridge6 : (q11EdgeS001G036082P04U * q11EdgeS001G036082P04U) = N3.frac (1042701780402147895760078410575307704361) (384106902005645968101847480134025000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G036082P04U ^ 2) = (q11EdgeS001G036082P04U * q11EdgeS001G036082P04U) := pow_two q11EdgeS001G036082P04U
  have hBridge8 : (q11EdgeS001G036082P04U ^ 2) = N3.frac (1042701780402147895760078410575307704361) (384106902005645968101847480134025000000) := hBridge7.trans hBridge6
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
  have hInt20 : ((1042701780402147895760078410575307704361 : Int) * 15364276080225838724073899205361 + (276115845929746144140625000000 : Int) * 384106902005645968101847480134025000000) * (384106902005645968101847480134025000000 : Int) = (1049604676550391549363594035575307704361 : Int) * 384106902005645968101847480134025000000 * 15364276080225838724073899205361 := rfl
  have hBridge21 : ((q11EdgeS001G036082P04U ^ 2) + (q11EdgeS001G036082Y ^ 2)) = N3.frac (1049604676550391549363594035575307704361) (384106902005645968101847480134025000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS001G036082P04LogArgument = N3.frac (1049604676550391549363594035575307704361) (384106902005645968101847480134025000000) := rfl
  have hInt23 : (384106902005645968101847480134025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (384106902005645968101847480134025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1049604676550391549363594035575307704361 : Int) * 384106902005645968101847480134025000000 = (1049604676550391549363594035575307704361 : Int) * 384106902005645968101847480134025000000 := rfl
  have hBridge26 : ((q11EdgeS001G036082P04U ^ 2) + (q11EdgeS001G036082Y ^ 2)) = q11EdgeS001G036082P04LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS001G036082P04AtanArgument_exact : q11EdgeS001G036082P04U / q11EdgeS001G036082Y = q11EdgeS001G036082P04AtanArgument := by
  have hBridge1 : q11EdgeS001G036082P04U = N3.frac (32290893149650535731) (19598645412518845000) := rfl
  have hBridge2 : q11EdgeS001G036082Y = N3.frac (525467264375000) (3919729082503769) := rfl
  have hInt3 : (19598645412518845000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3919729082503769 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2627336321875000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (525467264375000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (32290893149650535731 : Int) * 3919729082503769 * (2627336321875000000 : Int) = (32290893149650535731 : Int) * 19598645412518845000 * (525467264375000 : Int) := rfl
  have hBridge8 : (q11EdgeS001G036082P04U / q11EdgeS001G036082Y) = N3.frac (32290893149650535731) (2627336321875000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS001G036082P04AtanArgument = N3.frac (32290893149650535731) (2627336321875000000) := rfl
  have hInt10 : (2627336321875000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (2627336321875000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (32290893149650535731 : Int) * 2627336321875000000 = (32290893149650535731 : Int) * 2627336321875000000 := rfl
  have hBridge13 : (q11EdgeS001G036082P04U / q11EdgeS001G036082Y) = q11EdgeS001G036082P04AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS001G036082P04LogK : Int := 2
def q11EdgeS001G036082P04LogDown : Rat := ((375563593237 : Rat) / 549755813888)
def q11EdgeS001G036082P04LogUp : Rat := ((751127186475 : Rat) / 1099511627776)
def q11EdgeS001G036082P04LogY : Rat := ((-174192220651 : Rat) / 925319407125)
theorem q11EdgeS001G036082P04LogK_exact : logRed q11EdgeS001G036082P04LogArgument = q11EdgeS001G036082P04LogK := by
  have hBridge1 : q11EdgeS001G036082P04LogArgument = N3.frac (1049604676550391549363594035575307704361) (384106902005645968101847480134025000000) := rfl
  have hInt2 : (384106902005645968101847480134025000000 : Nat) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.natNe0 _ rfl
  have hInt3 : (-93575494734062897661091959888960990759 : Int) * 1049604676550391549363594035575307704361 + (255702973236198876118862760374976825697 : Int) * 384106902005645968101847480134025000000 = 1 := rfl
  have hBridge4 : q11EdgeS001G036082P04LogArgument.num = (1049604676550391549363594035575307704361 : Int) ∧ q11EdgeS001G036082P04LogArgument.den = (384106902005645968101847480134025000000 : Nat) := N3.canonical hInt2 (-93575494734062897661091959888960990759) (255702973236198876118862760374976825697) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 129 ≤ 1049604676550391549363594035575307704361 := Nat.le_of_ble_eq_true rfl
  have hInt6 : (1049604676550391549363594035575307704361 : Nat) < 2 ^ (129 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge7 : Nat.log2 1049604676550391549363594035575307704361 = 129 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 128 ≤ 384106902005645968101847480134025000000 := Nat.le_of_ble_eq_true rfl
  have hInt9 : (384106902005645968101847480134025000000 : Nat) < 2 ^ (128 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge10 : Nat.log2 384106902005645968101847480134025000000 = 128 := N3.log2 hInt8 hInt9
  have hBridge11 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt12 : 0 ≤ (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1 rfl
  have hInt13 : ((2 : Int) ^ 1) = 2 := rfl
  have hBridge14 : pow2z (1 : Int) = (2 : Rat) := by rw [root129_pow2z_nonneg _ hInt12]; exact_mod_cast hInt13
  have hBridge15 : pow2z (1 : Int) = (2 : Rat) := hBridge14
  have hBridge16 : pow2z (1 : Int) = N3.frac (2) (1) := hBridge15.trans hBridge11
  have hInt17 : (384106902005645968101847480134025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (768213804011291936203694960268050000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1049604676550391549363594035575307704361 : Int) * 1 * (768213804011291936203694960268050000000 : Int) = (1049604676550391549363594035575307704361 : Int) * 384106902005645968101847480134025000000 * (2 : Int) := rfl
  have hBridge22 : (q11EdgeS001G036082P04LogArgument / pow2z (1 : Int)) = N3.frac (1049604676550391549363594035575307704361) (768213804011291936203694960268050000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt40 : 0 < (768213804011291936203694960268050000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 768213804011291936203694960268049999999 rfl
  have hInt41 : (4 : Int) * 768213804011291936203694960268050000000 < (1049604676550391549363594035575307704361 : Int) * 3 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 75958813606006903276002265653723113082 rfl
  have hBridge42 : ((4 : Rat) / (3 : Rat)) < (q11EdgeS001G036082P04LogArgument / pow2z (1 : Int)) := by simpa only [hBridge30, hBridge22] using N3.lt hInt39 hInt40 hInt41
  have hInt43 : (129 : Int) - 128 = 1 := rfl
  have he : (Nat.log2 q11EdgeS001G036082P04LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS001G036082P04LogArgument.den : Int) = 1 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 1049604676550391549363594035575307704361 : Int) - (Nat.log2 384106902005645968101847480134025000000 : Int)) = 1
    rw [hBridge7, hBridge10]
    exact hInt43
  exact root129_logRed_upper q11EdgeS001G036082P04LogArgument (1) he hBridge42
theorem q11EdgeS001G036082P04LogDown_exact : rdn (q11EdgeS001G036082P04LogArgument / pow2z q11EdgeS001G036082P04LogK) = q11EdgeS001G036082P04LogDown := by
  have hBridge1 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt2 : 0 ≤ (2 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hInt3 : ((2 : Int) ^ 2) = 4 := rfl
  have hBridge4 : pow2z (2 : Int) = (4 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (2 : Int) = (4 : Rat) := hBridge4
  have hBridge6 : pow2z (2 : Int) = N3.frac (4) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS001G036082P04LogK = pow2z (2 : Int) := by simp only [q11EdgeS001G036082P04LogK]
  have hBridge8 : pow2z q11EdgeS001G036082P04LogK = N3.frac (4) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G036082P04LogArgument = N3.frac (1049604676550391549363594035575307704361) (384106902005645968101847480134025000000) := rfl
  have hInt10 : (384106902005645968101847480134025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1536427608022583872407389920536100000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1049604676550391549363594035575307704361 : Int) * 1 * (1536427608022583872407389920536100000000 : Int) = (1049604676550391549363594035575307704361 : Int) * 384106902005645968101847480134025000000 * (4 : Int) := rfl
  have hBridge15 : (q11EdgeS001G036082P04LogArgument / pow2z q11EdgeS001G036082P04LogK) = N3.frac (1049604676550391549363594035575307704361) (1536427608022583872407389920536100000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (1536427608022583872407389920536100000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : (751127186474 : Int) * 1536427608022583872407389920536100000000 ≤ (1049604676550391549363594035575307704361 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 241854197869342790904199905325483931136 rfl
  have hInt18 : (1049604676550391549363594035575307704361 : Int) * 1099511627776 < ((751127186474 : Int)+1) * 1536427608022583872407389920536100000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1294573410153241081503190015210616068863 rfl
  have hBridge19 : (rdn (q11EdgeS001G036082P04LogArgument / pow2z q11EdgeS001G036082P04LogK)) = N3.frac (751127186474) 1099511627776 := root129_rdn_cert (751127186474 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS001G036082P04LogDown = N3.frac (375563593237) (549755813888) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (751127186474 : Int) * 549755813888 = (375563593237 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn (q11EdgeS001G036082P04LogArgument / pow2z q11EdgeS001G036082P04LogK)) = q11EdgeS001G036082P04LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS001G036082P04LogUp_exact : rup (q11EdgeS001G036082P04LogArgument / pow2z q11EdgeS001G036082P04LogK) = q11EdgeS001G036082P04LogUp := by
  have hBridge1 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt2 : 0 ≤ (2 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hInt3 : ((2 : Int) ^ 2) = 4 := rfl
  have hBridge4 : pow2z (2 : Int) = (4 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (2 : Int) = (4 : Rat) := hBridge4
  have hBridge6 : pow2z (2 : Int) = N3.frac (4) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS001G036082P04LogK = pow2z (2 : Int) := by simp only [q11EdgeS001G036082P04LogK]
  have hBridge8 : pow2z q11EdgeS001G036082P04LogK = N3.frac (4) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G036082P04LogArgument = N3.frac (1049604676550391549363594035575307704361) (384106902005645968101847480134025000000) := rfl
  have hInt10 : (384106902005645968101847480134025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1536427608022583872407389920536100000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1049604676550391549363594035575307704361 : Int) * 1 * (1536427608022583872407389920536100000000 : Int) = (1049604676550391549363594035575307704361 : Int) * 384106902005645968101847480134025000000 * (4 : Int) := rfl
  have hBridge15 : (q11EdgeS001G036082P04LogArgument / pow2z q11EdgeS001G036082P04LogK) = N3.frac (1049604676550391549363594035575307704361) (1536427608022583872407389920536100000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (1536427608022583872407389920536100000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : ((751127186475 : Int)-1) * 1536427608022583872407389920536100000000 < (1049604676550391549363594035575307704361 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 241854197869342790904199905325483931135 rfl
  have hInt18 : (1049604676550391549363594035575307704361 : Int) * 1099511627776 ≤ (751127186475 : Int) * 1536427608022583872407389920536100000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1294573410153241081503190015210616068864 rfl
  have hBridge19 : (rup (q11EdgeS001G036082P04LogArgument / pow2z q11EdgeS001G036082P04LogK)) = N3.frac (751127186475) 1099511627776 := root129_rup_cert (751127186475 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS001G036082P04LogUp = N3.frac (751127186475) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (751127186475 : Int) * 1099511627776 = (751127186475 : Int) * 1099511627776 := rfl
  have hBridge24 : (rup (q11EdgeS001G036082P04LogArgument / pow2z q11EdgeS001G036082P04LogK)) = q11EdgeS001G036082P04LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS001G036082P04LogY_exact : logCoordinate q11EdgeS001G036082P04LogDown = q11EdgeS001G036082P04LogY := by
  have hBridge1 : q11EdgeS001G036082P04LogDown = N3.frac (375563593237) (549755813888) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((375563593237 : Int) * 1 - (1 : Int) * 549755813888) * (549755813888 : Int) = (-174192220651 : Int) * 549755813888 * 1 := rfl
  have hBridge7 : (q11EdgeS001G036082P04LogDown - (1 : Rat)) = N3.frac (-174192220651) (549755813888) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : ((375563593237 : Int) * 1 + (1 : Int) * 549755813888) * (549755813888 : Int) = (925319407125 : Int) * 549755813888 * 1 := rfl
  have hBridge13 : (q11EdgeS001G036082P04LogDown + (1 : Rat)) = N3.frac (925319407125) (549755813888) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (925319407125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (925319407125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (-174192220651 : Int) * 549755813888 * (925319407125 : Int) = (-174192220651 : Int) * 549755813888 * (925319407125 : Int) := rfl
  have hBridge19 : ((q11EdgeS001G036082P04LogDown - (1 : Rat)) / (q11EdgeS001G036082P04LogDown + (1 : Rat))) = N3.frac (-174192220651) (925319407125) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS001G036082P04LogDown = ((q11EdgeS001G036082P04LogDown - (1 : Rat)) / (q11EdgeS001G036082P04LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS001G036082P04LogDown = N3.frac (-174192220651) (925319407125) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS001G036082P04LogY = N3.frac (-174192220651) (925319407125) := rfl
  have hInt23 : (925319407125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (925319407125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (-174192220651 : Int) * 925319407125 = (-174192220651 : Int) * 925319407125 := rfl
  have hBridge26 : logCoordinate q11EdgeS001G036082P04LogDown = q11EdgeS001G036082P04LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS001G036082P04LogH0 : Rat := ((11953551381467902429470734329223524277179250251093371957511493182163053437234816192821071186625968234246431387213405537044 : Rat) / 11810986675052711964328094344272347113200952523313799027504269965861811168576151571438852921009670375846326351165771484375)
def q11EdgeS001G036082P04LogH1 : Rat := ((4698448951987978453029534685891735634574588757714740699430888309184177381663856454741532464930469 : Rat) / 13794400715814714551448474594251546942365822809982242870775595563468655211758646905422210693359375)
def q11EdgeS001G036082P04LogH2 : Rat := ((3306054521589204659806253890677283028095562681815328494650145925354090144 : Rat) / 16110888644925193992750148217698098510497145447283793216800655364990234375)
def q11EdgeS001G036082P04LogH3 : Rat := ((2764294461207301965127176534305960830082370641069 : Rat) / 18816383420818261486966835771233534801503662109375)
def q11EdgeS001G036082P04LogH4 : Rat := ((358943052771915427636892 : Rat) / 3139458685741258836140625)
def q11EdgeS001G036082P04LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS001G036082P04LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS001G036082P04LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS001G036082P04LogP1 : Rat := ((30342929735326670863801 : Rat) / 856216005202161500765625)
def q11EdgeS001G036082P04LogP2 : Rat := ((920693384922971472358677709898726491492167601 : Rat) / 733105847564347850141565030048059797461181640625)
def q11EdgeS001G036082P04LogP3 : Rat := ((27936534686497795476537506149690861939720698291192104202644535911401 : Rat) / 627696960191890675042213566923302539370018653790277657797428131103515625)
def q11EdgeS001G036082P04LogP4 : Rat := ((847676309040918913294623223772002953371024817253741382111103983651233421303465129474095201 : Rat) / 537444183733040826679810698477332997754512577012295176783464762213064488769817411899566650390625)
def q11EdgeS001G036082P04LogP5 : Rat := ((25720982683529658978029350239473820065667922937129126225155902005101258395987775139311431695843486719163578719001 : Rat) / 460168312015040725882912766659961575838998150258979182889776751916693941632837074211903360558818326331675052642822265625)
def q11EdgeS001G036082P04LogP6 : Rat := ((780449970289894479789895679798015348348054550533280886601740796640381135993435602959796038446625827581421349149637490155089517721782801 : Rat) / 394003473834139986789512686425183518949604428505141577407362584741790319245162984465230010064676581061593180038548179451026953756809234619140625)
theorem q11EdgeS001G036082P04LogH6_exact : hsum (q11EdgeS001G036082P04LogY ^ 2) 6 0 = q11EdgeS001G036082P04LogH6 := by
  have hBridge1 : q11EdgeS001G036082P04LogY = N3.frac (-174192220651) (925319407125) := rfl
  have hInt2 : (925319407125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (925319407125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (856216005202161500765625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-174192220651 : Int) * (-174192220651 : Int) * (856216005202161500765625 : Int) = (30342929735326670863801 : Int) * 925319407125 * 925319407125 := rfl
  have hBridge6 : (q11EdgeS001G036082P04LogY * q11EdgeS001G036082P04LogY) = N3.frac (30342929735326670863801) (856216005202161500765625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G036082P04LogY ^ 2) = (q11EdgeS001G036082P04LogY * q11EdgeS001G036082P04LogY) := pow_two q11EdgeS001G036082P04LogY
  have hBridge8 : (q11EdgeS001G036082P04LogY ^ 2) = N3.frac (30342929735326670863801) (856216005202161500765625) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G036082P04LogH6 = N3.frac (0) (1) := rfl
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge14 : (0 : Rat) = q11EdgeS001G036082P04LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS001G036082P04LogH5_exact : hsum (q11EdgeS001G036082P04LogY ^ 2) 5 1 = q11EdgeS001G036082P04LogH5 := by
  have hBridge1 : q11EdgeS001G036082P04LogY = N3.frac (-174192220651) (925319407125) := rfl
  have hInt2 : (925319407125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (925319407125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (856216005202161500765625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-174192220651 : Int) * (-174192220651 : Int) * (856216005202161500765625 : Int) = (30342929735326670863801 : Int) * 925319407125 * 925319407125 := rfl
  have hBridge6 : (q11EdgeS001G036082P04LogY * q11EdgeS001G036082P04LogY) = N3.frac (30342929735326670863801) (856216005202161500765625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G036082P04LogY ^ 2) = (q11EdgeS001G036082P04LogY * q11EdgeS001G036082P04LogY) := pow_two q11EdgeS001G036082P04LogY
  have hBridge8 : (q11EdgeS001G036082P04LogY ^ 2) = N3.frac (30342929735326670863801) (856216005202161500765625) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G036082P04LogH5 = N3.frac (1) (11) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G036082P04LogH6 = N3.frac (0) (1) := rfl
  have hInt19 : (856216005202161500765625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (30342929735326670863801 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 856216005202161500765625 * 1 := rfl
  have hBridge23 : ((q11EdgeS001G036082P04LogY ^ 2) * q11EdgeS001G036082P04LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS001G036082P04LogY ^ 2) * q11EdgeS001G036082P04LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS001G036082P04LogY ^ 2) * q11EdgeS001G036082P04LogH6)) = q11EdgeS001G036082P04LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G036082P04LogY ^ 2) 5 0 q11EdgeS001G036082P04LogH6 q11EdgeS001G036082P04LogH5 q11EdgeS001G036082P04LogH6_exact hBridge32
theorem q11EdgeS001G036082P04LogH4_exact : hsum (q11EdgeS001G036082P04LogY ^ 2) 4 2 = q11EdgeS001G036082P04LogH4 := by
  have hBridge1 : q11EdgeS001G036082P04LogY = N3.frac (-174192220651) (925319407125) := rfl
  have hInt2 : (925319407125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (925319407125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (856216005202161500765625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-174192220651 : Int) * (-174192220651 : Int) * (856216005202161500765625 : Int) = (30342929735326670863801 : Int) * 925319407125 * 925319407125 := rfl
  have hBridge6 : (q11EdgeS001G036082P04LogY * q11EdgeS001G036082P04LogY) = N3.frac (30342929735326670863801) (856216005202161500765625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G036082P04LogY ^ 2) = (q11EdgeS001G036082P04LogY * q11EdgeS001G036082P04LogY) := pow_two q11EdgeS001G036082P04LogY
  have hBridge8 : (q11EdgeS001G036082P04LogY ^ 2) = N3.frac (30342929735326670863801) (856216005202161500765625) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G036082P04LogH4 = N3.frac (358943052771915427636892) (3139458685741258836140625) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G036082P04LogH5 = N3.frac (1) (11) := rfl
  have hInt19 : (856216005202161500765625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (9418376057223776508421875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (30342929735326670863801 : Int) * (1 : Int) * (9418376057223776508421875 : Int) = (30342929735326670863801 : Int) * 856216005202161500765625 * 11 := rfl
  have hBridge23 : ((q11EdgeS001G036082P04LogY ^ 2) * q11EdgeS001G036082P04LogH5) = N3.frac (30342929735326670863801) (9418376057223776508421875) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (9418376057223776508421875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (3139458685741258836140625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 9418376057223776508421875 + (30342929735326670863801 : Int) * 9) * (3139458685741258836140625 : Int) = (358943052771915427636892 : Int) * 9 * 9418376057223776508421875 := rfl
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS001G036082P04LogY ^ 2) * q11EdgeS001G036082P04LogH5)) = N3.frac (358943052771915427636892) (3139458685741258836140625) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (3139458685741258836140625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (3139458685741258836140625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (358943052771915427636892 : Int) * 3139458685741258836140625 = (358943052771915427636892 : Int) * 3139458685741258836140625 := rfl
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS001G036082P04LogY ^ 2) * q11EdgeS001G036082P04LogH5)) = q11EdgeS001G036082P04LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G036082P04LogY ^ 2) 4 1 q11EdgeS001G036082P04LogH5 q11EdgeS001G036082P04LogH4 q11EdgeS001G036082P04LogH5_exact hBridge32
theorem q11EdgeS001G036082P04LogH3_exact : hsum (q11EdgeS001G036082P04LogY ^ 2) 3 3 = q11EdgeS001G036082P04LogH3 := by
  have hBridge1 : q11EdgeS001G036082P04LogY = N3.frac (-174192220651) (925319407125) := rfl
  have hInt2 : (925319407125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (925319407125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (856216005202161500765625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-174192220651 : Int) * (-174192220651 : Int) * (856216005202161500765625 : Int) = (30342929735326670863801 : Int) * 925319407125 * 925319407125 := rfl
  have hBridge6 : (q11EdgeS001G036082P04LogY * q11EdgeS001G036082P04LogY) = N3.frac (30342929735326670863801) (856216005202161500765625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G036082P04LogY ^ 2) = (q11EdgeS001G036082P04LogY * q11EdgeS001G036082P04LogY) := pow_two q11EdgeS001G036082P04LogY
  have hBridge8 : (q11EdgeS001G036082P04LogY ^ 2) = N3.frac (30342929735326670863801) (856216005202161500765625) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G036082P04LogH3 = N3.frac (2764294461207301965127176534305960830082370641069) (18816383420818261486966835771233534801503662109375) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G036082P04LogH4 = N3.frac (358943052771915427636892) (3139458685741258836140625) := rfl
  have hInt19 : (856216005202161500765625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (3139458685741258836140625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (2688054774402608783852405110176219257357666015625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (30342929735326670863801 : Int) * (358943052771915427636892 : Int) * (2688054774402608783852405110176219257357666015625 : Int) = (10891383829241883039253060589963081817814946492 : Int) * 856216005202161500765625 * 3139458685741258836140625 := rfl
  have hBridge23 : ((q11EdgeS001G036082P04LogY ^ 2) * q11EdgeS001G036082P04LogH4) = N3.frac (10891383829241883039253060589963081817814946492) (2688054774402608783852405110176219257357666015625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (2688054774402608783852405110176219257357666015625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (18816383420818261486966835771233534801503662109375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 2688054774402608783852405110176219257357666015625 + (10891383829241883039253060589963081817814946492 : Int) * 7) * (18816383420818261486966835771233534801503662109375 : Int) = (2764294461207301965127176534305960830082370641069 : Int) * 7 * 2688054774402608783852405110176219257357666015625 := rfl
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS001G036082P04LogY ^ 2) * q11EdgeS001G036082P04LogH4)) = N3.frac (2764294461207301965127176534305960830082370641069) (18816383420818261486966835771233534801503662109375) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (18816383420818261486966835771233534801503662109375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (18816383420818261486966835771233534801503662109375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (2764294461207301965127176534305960830082370641069 : Int) * 18816383420818261486966835771233534801503662109375 = (2764294461207301965127176534305960830082370641069 : Int) * 18816383420818261486966835771233534801503662109375 := rfl
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS001G036082P04LogY ^ 2) * q11EdgeS001G036082P04LogH4)) = q11EdgeS001G036082P04LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G036082P04LogY ^ 2) 3 2 q11EdgeS001G036082P04LogH4 q11EdgeS001G036082P04LogH3 q11EdgeS001G036082P04LogH4_exact hBridge32
theorem q11EdgeS001G036082P04LogH2_exact : hsum (q11EdgeS001G036082P04LogY ^ 2) 2 4 = q11EdgeS001G036082P04LogH2 := by
  have hBridge1 : q11EdgeS001G036082P04LogY = N3.frac (-174192220651) (925319407125) := rfl
  have hInt2 : (925319407125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (925319407125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (856216005202161500765625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-174192220651 : Int) * (-174192220651 : Int) * (856216005202161500765625 : Int) = (30342929735326670863801 : Int) * 925319407125 * 925319407125 := rfl
  have hBridge6 : (q11EdgeS001G036082P04LogY * q11EdgeS001G036082P04LogY) = N3.frac (30342929735326670863801) (856216005202161500765625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G036082P04LogY ^ 2) = (q11EdgeS001G036082P04LogY * q11EdgeS001G036082P04LogY) := pow_two q11EdgeS001G036082P04LogY
  have hBridge8 : (q11EdgeS001G036082P04LogY ^ 2) = N3.frac (30342929735326670863801) (856216005202161500765625) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G036082P04LogH2 = N3.frac (3306054521589204659806253890677283028095562681815328494650145925354090144) (16110888644925193992750148217698098510497145447283793216800655364990234375) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G036082P04LogH3 = N3.frac (2764294461207301965127176534305960830082370641069) (18816383420818261486966835771233534801503662109375) := rfl
  have hInt19 : (856216005202161500765625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (18816383420818261486966835771233534801503662109375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (16110888644925193992750148217698098510497145447283793216800655364990234375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (30342929735326670863801 : Int) * (2764294461207301965127176534305960830082370641069 : Int) * (16110888644925193992750148217698098510497145447283793216800655364990234375 : Int) = (83876792604165861256224247137663325996133592358569851290014852356043269 : Int) * 856216005202161500765625 * 18816383420818261486966835771233534801503662109375 := rfl
  have hBridge23 : ((q11EdgeS001G036082P04LogY ^ 2) * q11EdgeS001G036082P04LogH3) = N3.frac (83876792604165861256224247137663325996133592358569851290014852356043269) (16110888644925193992750148217698098510497145447283793216800655364990234375) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (16110888644925193992750148217698098510497145447283793216800655364990234375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (16110888644925193992750148217698098510497145447283793216800655364990234375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 16110888644925193992750148217698098510497145447283793216800655364990234375 + (83876792604165861256224247137663325996133592358569851290014852356043269 : Int) * 5) * (16110888644925193992750148217698098510497145447283793216800655364990234375 : Int) = (3306054521589204659806253890677283028095562681815328494650145925354090144 : Int) * 5 * 16110888644925193992750148217698098510497145447283793216800655364990234375 := rfl
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS001G036082P04LogY ^ 2) * q11EdgeS001G036082P04LogH3)) = N3.frac (3306054521589204659806253890677283028095562681815328494650145925354090144) (16110888644925193992750148217698098510497145447283793216800655364990234375) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (16110888644925193992750148217698098510497145447283793216800655364990234375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (16110888644925193992750148217698098510497145447283793216800655364990234375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (3306054521589204659806253890677283028095562681815328494650145925354090144 : Int) * 16110888644925193992750148217698098510497145447283793216800655364990234375 = (3306054521589204659806253890677283028095562681815328494650145925354090144 : Int) * 16110888644925193992750148217698098510497145447283793216800655364990234375 := rfl
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS001G036082P04LogY ^ 2) * q11EdgeS001G036082P04LogH3)) = q11EdgeS001G036082P04LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G036082P04LogY ^ 2) 2 3 q11EdgeS001G036082P04LogH3 q11EdgeS001G036082P04LogH2 q11EdgeS001G036082P04LogH3_exact hBridge32
theorem q11EdgeS001G036082P04LogH1_exact : hsum (q11EdgeS001G036082P04LogY ^ 2) 1 5 = q11EdgeS001G036082P04LogH1 := by
  have hBridge1 : q11EdgeS001G036082P04LogY = N3.frac (-174192220651) (925319407125) := rfl
  have hInt2 : (925319407125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (925319407125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (856216005202161500765625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-174192220651 : Int) * (-174192220651 : Int) * (856216005202161500765625 : Int) = (30342929735326670863801 : Int) * 925319407125 * 925319407125 := rfl
  have hBridge6 : (q11EdgeS001G036082P04LogY * q11EdgeS001G036082P04LogY) = N3.frac (30342929735326670863801) (856216005202161500765625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G036082P04LogY ^ 2) = (q11EdgeS001G036082P04LogY * q11EdgeS001G036082P04LogY) := pow_two q11EdgeS001G036082P04LogY
  have hBridge8 : (q11EdgeS001G036082P04LogY ^ 2) = N3.frac (30342929735326670863801) (856216005202161500765625) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G036082P04LogH1 = N3.frac (4698448951987978453029534685891735634574588757714740699430888309184177381663856454741532464930469) (13794400715814714551448474594251546942365822809982242870775595563468655211758646905422210693359375) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G036082P04LogH2 = N3.frac (3306054521589204659806253890677283028095562681815328494650145925354090144) (16110888644925193992750148217698098510497145447283793216800655364990234375) := rfl
  have hInt19 : (856216005202161500765625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (16110888644925193992750148217698098510497145447283793216800655364990234375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (13794400715814714551448474594251546942365822809982242870775595563468655211758646905422210693359375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (30342929735326670863801 : Int) * (3306054521589204659806253890677283028095562681815328494650145925354090144 : Int) * (13794400715814714551448474594251546942365822809982242870775595563468655211758646905422210693359375 : Int) = (100315380049740269213376487807886653785981154387326409172356454694625644410974152934128900477344 : Int) * 856216005202161500765625 * 16110888644925193992750148217698098510497145447283793216800655364990234375 := rfl
  have hBridge23 : ((q11EdgeS001G036082P04LogY ^ 2) * q11EdgeS001G036082P04LogH2) = N3.frac (100315380049740269213376487807886653785981154387326409172356454694625644410974152934128900477344) (13794400715814714551448474594251546942365822809982242870775595563468655211758646905422210693359375) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (13794400715814714551448474594251546942365822809982242870775595563468655211758646905422210693359375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (13794400715814714551448474594251546942365822809982242870775595563468655211758646905422210693359375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 13794400715814714551448474594251546942365822809982242870775595563468655211758646905422210693359375 + (100315380049740269213376487807886653785981154387326409172356454694625644410974152934128900477344 : Int) * 3) * (13794400715814714551448474594251546942365822809982242870775595563468655211758646905422210693359375 : Int) = (4698448951987978453029534685891735634574588757714740699430888309184177381663856454741532464930469 : Int) * 3 * 13794400715814714551448474594251546942365822809982242870775595563468655211758646905422210693359375 := rfl
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS001G036082P04LogY ^ 2) * q11EdgeS001G036082P04LogH2)) = N3.frac (4698448951987978453029534685891735634574588757714740699430888309184177381663856454741532464930469) (13794400715814714551448474594251546942365822809982242870775595563468655211758646905422210693359375) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (13794400715814714551448474594251546942365822809982242870775595563468655211758646905422210693359375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (13794400715814714551448474594251546942365822809982242870775595563468655211758646905422210693359375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (4698448951987978453029534685891735634574588757714740699430888309184177381663856454741532464930469 : Int) * 13794400715814714551448474594251546942365822809982242870775595563468655211758646905422210693359375 = (4698448951987978453029534685891735634574588757714740699430888309184177381663856454741532464930469 : Int) * 13794400715814714551448474594251546942365822809982242870775595563468655211758646905422210693359375 := rfl
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS001G036082P04LogY ^ 2) * q11EdgeS001G036082P04LogH2)) = q11EdgeS001G036082P04LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G036082P04LogY ^ 2) 1 4 q11EdgeS001G036082P04LogH2 q11EdgeS001G036082P04LogH1 q11EdgeS001G036082P04LogH2_exact hBridge32
theorem q11EdgeS001G036082P04LogH0_exact : hsum (q11EdgeS001G036082P04LogY ^ 2) 0 6 = q11EdgeS001G036082P04LogH0 := by
  have hBridge1 : q11EdgeS001G036082P04LogY = N3.frac (-174192220651) (925319407125) := rfl
  have hInt2 : (925319407125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (925319407125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (856216005202161500765625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-174192220651 : Int) * (-174192220651 : Int) * (856216005202161500765625 : Int) = (30342929735326670863801 : Int) * 925319407125 * 925319407125 := rfl
  have hBridge6 : (q11EdgeS001G036082P04LogY * q11EdgeS001G036082P04LogY) = N3.frac (30342929735326670863801) (856216005202161500765625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G036082P04LogY ^ 2) = (q11EdgeS001G036082P04LogY * q11EdgeS001G036082P04LogY) := pow_two q11EdgeS001G036082P04LogY
  have hBridge8 : (q11EdgeS001G036082P04LogY ^ 2) = N3.frac (30342929735326670863801) (856216005202161500765625) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G036082P04LogH0 = N3.frac (11953551381467902429470734329223524277179250251093371957511493182163053437234816192821071186625968234246431387213405537044) (11810986675052711964328094344272347113200952523313799027504269965861811168576151571438852921009670375846326351165771484375) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G036082P04LogH1 = N3.frac (4698448951987978453029534685891735634574588757714740699430888309184177381663856454741532464930469) (13794400715814714551448474594251546942365822809982242870775595563468655211758646905422210693359375) := rfl
  have hInt19 : (856216005202161500765625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (13794400715814714551448474594251546942365822809982242870775595563468655211758646905422210693359375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (11810986675052711964328094344272347113200952523313799027504269965861811168576151571438852921009670375846326351165771484375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (30342929735326670863801 : Int) * (4698448951987978453029534685891735634574588757714740699430888309184177381663856454741532464930469 : Int) * (11810986675052711964328094344272347113200952523313799027504269965861811168576151571438852921009670375846326351165771484375 : Int) = (142564706415190465142639984951177163978297727779572930007223216301242268658664621382218265616297858400105036047634052669 : Int) * 856216005202161500765625 * 13794400715814714551448474594251546942365822809982242870775595563468655211758646905422210693359375 := rfl
  have hBridge23 : ((q11EdgeS001G036082P04LogY ^ 2) * q11EdgeS001G036082P04LogH1) = N3.frac (142564706415190465142639984951177163978297727779572930007223216301242268658664621382218265616297858400105036047634052669) (11810986675052711964328094344272347113200952523313799027504269965861811168576151571438852921009670375846326351165771484375) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (11810986675052711964328094344272347113200952523313799027504269965861811168576151571438852921009670375846326351165771484375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11810986675052711964328094344272347113200952523313799027504269965861811168576151571438852921009670375846326351165771484375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 11810986675052711964328094344272347113200952523313799027504269965861811168576151571438852921009670375846326351165771484375 + (142564706415190465142639984951177163978297727779572930007223216301242268658664621382218265616297858400105036047634052669 : Int) * 1) * (11810986675052711964328094344272347113200952523313799027504269965861811168576151571438852921009670375846326351165771484375 : Int) = (11953551381467902429470734329223524277179250251093371957511493182163053437234816192821071186625968234246431387213405537044 : Int) * 1 * 11810986675052711964328094344272347113200952523313799027504269965861811168576151571438852921009670375846326351165771484375 := rfl
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS001G036082P04LogY ^ 2) * q11EdgeS001G036082P04LogH1)) = N3.frac (11953551381467902429470734329223524277179250251093371957511493182163053437234816192821071186625968234246431387213405537044) (11810986675052711964328094344272347113200952523313799027504269965861811168576151571438852921009670375846326351165771484375) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11810986675052711964328094344272347113200952523313799027504269965861811168576151571438852921009670375846326351165771484375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11810986675052711964328094344272347113200952523313799027504269965861811168576151571438852921009670375846326351165771484375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11953551381467902429470734329223524277179250251093371957511493182163053437234816192821071186625968234246431387213405537044 : Int) * 11810986675052711964328094344272347113200952523313799027504269965861811168576151571438852921009670375846326351165771484375 = (11953551381467902429470734329223524277179250251093371957511493182163053437234816192821071186625968234246431387213405537044 : Int) * 11810986675052711964328094344272347113200952523313799027504269965861811168576151571438852921009670375846326351165771484375 := rfl
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS001G036082P04LogY ^ 2) * q11EdgeS001G036082P04LogH1)) = q11EdgeS001G036082P04LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G036082P04LogY ^ 2) 0 5 q11EdgeS001G036082P04LogH1 q11EdgeS001G036082P04LogH0 q11EdgeS001G036082P04LogH1_exact hBridge32
theorem q11EdgeS001G036082P04LogP0_exact : (q11EdgeS001G036082P04LogY ^ 2) ^ (0 : Nat) = q11EdgeS001G036082P04LogP0 := by
  have hBridge1 : q11EdgeS001G036082P04LogP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS001G036082P04LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS001G036082P04LogP1_exact : (q11EdgeS001G036082P04LogY ^ 2) ^ (1 : Nat) = q11EdgeS001G036082P04LogP1 := by
  have hBridge1 : q11EdgeS001G036082P04LogP1 = N3.frac (30342929735326670863801) (856216005202161500765625) := rfl
  have hBridge2 : q11EdgeS001G036082P04LogP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS001G036082P04LogY = N3.frac (-174192220651) (925319407125) := rfl
  have hInt4 : (925319407125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (925319407125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (856216005202161500765625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-174192220651 : Int) * (-174192220651 : Int) * (856216005202161500765625 : Int) = (30342929735326670863801 : Int) * 925319407125 * 925319407125 := rfl
  have hBridge8 : (q11EdgeS001G036082P04LogY * q11EdgeS001G036082P04LogY) = N3.frac (30342929735326670863801) (856216005202161500765625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G036082P04LogY ^ 2) = (q11EdgeS001G036082P04LogY * q11EdgeS001G036082P04LogY) := pow_two q11EdgeS001G036082P04LogY
  have hBridge10 : (q11EdgeS001G036082P04LogY ^ 2) = N3.frac (30342929735326670863801) (856216005202161500765625) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (856216005202161500765625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (856216005202161500765625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) * (30342929735326670863801 : Int) * (856216005202161500765625 : Int) = (30342929735326670863801 : Int) * 1 * 856216005202161500765625 := rfl
  have hBridge15 : (q11EdgeS001G036082P04LogP0 * (q11EdgeS001G036082P04LogY ^ 2)) = N3.frac (30342929735326670863801) (856216005202161500765625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (856216005202161500765625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (856216005202161500765625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (30342929735326670863801 : Int) * 856216005202161500765625 = (30342929735326670863801 : Int) * 856216005202161500765625 := rfl
  have hBridge19 : (q11EdgeS001G036082P04LogP0 * (q11EdgeS001G036082P04LogY ^ 2)) = q11EdgeS001G036082P04LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G036082P04LogY ^ 2) 0 q11EdgeS001G036082P04LogP0 q11EdgeS001G036082P04LogP1 q11EdgeS001G036082P04LogP0_exact hBridge19
theorem q11EdgeS001G036082P04LogP2_exact : (q11EdgeS001G036082P04LogY ^ 2) ^ (2 : Nat) = q11EdgeS001G036082P04LogP2 := by
  have hBridge1 : q11EdgeS001G036082P04LogP2 = N3.frac (920693384922971472358677709898726491492167601) (733105847564347850141565030048059797461181640625) := rfl
  have hBridge2 : q11EdgeS001G036082P04LogP1 = N3.frac (30342929735326670863801) (856216005202161500765625) := rfl
  have hBridge3 : q11EdgeS001G036082P04LogY = N3.frac (-174192220651) (925319407125) := rfl
  have hInt4 : (925319407125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (925319407125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (856216005202161500765625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-174192220651 : Int) * (-174192220651 : Int) * (856216005202161500765625 : Int) = (30342929735326670863801 : Int) * 925319407125 * 925319407125 := rfl
  have hBridge8 : (q11EdgeS001G036082P04LogY * q11EdgeS001G036082P04LogY) = N3.frac (30342929735326670863801) (856216005202161500765625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G036082P04LogY ^ 2) = (q11EdgeS001G036082P04LogY * q11EdgeS001G036082P04LogY) := pow_two q11EdgeS001G036082P04LogY
  have hBridge10 : (q11EdgeS001G036082P04LogY ^ 2) = N3.frac (30342929735326670863801) (856216005202161500765625) := hBridge9.trans hBridge8
  have hInt11 : (856216005202161500765625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (856216005202161500765625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (733105847564347850141565030048059797461181640625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (30342929735326670863801 : Int) * (30342929735326670863801 : Int) * (733105847564347850141565030048059797461181640625 : Int) = (920693384922971472358677709898726491492167601 : Int) * 856216005202161500765625 * 856216005202161500765625 := rfl
  have hBridge15 : (q11EdgeS001G036082P04LogP1 * (q11EdgeS001G036082P04LogY ^ 2)) = N3.frac (920693384922971472358677709898726491492167601) (733105847564347850141565030048059797461181640625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (733105847564347850141565030048059797461181640625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (733105847564347850141565030048059797461181640625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (920693384922971472358677709898726491492167601 : Int) * 733105847564347850141565030048059797461181640625 = (920693384922971472358677709898726491492167601 : Int) * 733105847564347850141565030048059797461181640625 := rfl
  have hBridge19 : (q11EdgeS001G036082P04LogP1 * (q11EdgeS001G036082P04LogY ^ 2)) = q11EdgeS001G036082P04LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G036082P04LogY ^ 2) 1 q11EdgeS001G036082P04LogP1 q11EdgeS001G036082P04LogP2 q11EdgeS001G036082P04LogP1_exact hBridge19
theorem q11EdgeS001G036082P04LogP3_exact : (q11EdgeS001G036082P04LogY ^ 2) ^ (3 : Nat) = q11EdgeS001G036082P04LogP3 := by
  have hBridge1 : q11EdgeS001G036082P04LogP3 = N3.frac (27936534686497795476537506149690861939720698291192104202644535911401) (627696960191890675042213566923302539370018653790277657797428131103515625) := rfl
  have hBridge2 : q11EdgeS001G036082P04LogP2 = N3.frac (920693384922971472358677709898726491492167601) (733105847564347850141565030048059797461181640625) := rfl
  have hBridge3 : q11EdgeS001G036082P04LogY = N3.frac (-174192220651) (925319407125) := rfl
  have hInt4 : (925319407125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (925319407125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (856216005202161500765625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-174192220651 : Int) * (-174192220651 : Int) * (856216005202161500765625 : Int) = (30342929735326670863801 : Int) * 925319407125 * 925319407125 := rfl
  have hBridge8 : (q11EdgeS001G036082P04LogY * q11EdgeS001G036082P04LogY) = N3.frac (30342929735326670863801) (856216005202161500765625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G036082P04LogY ^ 2) = (q11EdgeS001G036082P04LogY * q11EdgeS001G036082P04LogY) := pow_two q11EdgeS001G036082P04LogY
  have hBridge10 : (q11EdgeS001G036082P04LogY ^ 2) = N3.frac (30342929735326670863801) (856216005202161500765625) := hBridge9.trans hBridge8
  have hInt11 : (733105847564347850141565030048059797461181640625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (856216005202161500765625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (627696960191890675042213566923302539370018653790277657797428131103515625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (920693384922971472358677709898726491492167601 : Int) * (30342929735326670863801 : Int) * (627696960191890675042213566923302539370018653790277657797428131103515625 : Int) = (27936534686497795476537506149690861939720698291192104202644535911401 : Int) * 733105847564347850141565030048059797461181640625 * 856216005202161500765625 := rfl
  have hBridge15 : (q11EdgeS001G036082P04LogP2 * (q11EdgeS001G036082P04LogY ^ 2)) = N3.frac (27936534686497795476537506149690861939720698291192104202644535911401) (627696960191890675042213566923302539370018653790277657797428131103515625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (627696960191890675042213566923302539370018653790277657797428131103515625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (627696960191890675042213566923302539370018653790277657797428131103515625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (27936534686497795476537506149690861939720698291192104202644535911401 : Int) * 627696960191890675042213566923302539370018653790277657797428131103515625 = (27936534686497795476537506149690861939720698291192104202644535911401 : Int) * 627696960191890675042213566923302539370018653790277657797428131103515625 := rfl
  have hBridge19 : (q11EdgeS001G036082P04LogP2 * (q11EdgeS001G036082P04LogY ^ 2)) = q11EdgeS001G036082P04LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G036082P04LogY ^ 2) 2 q11EdgeS001G036082P04LogP2 q11EdgeS001G036082P04LogP3 q11EdgeS001G036082P04LogP2_exact hBridge19
theorem q11EdgeS001G036082P04LogP4_exact : (q11EdgeS001G036082P04LogY ^ 2) ^ (4 : Nat) = q11EdgeS001G036082P04LogP4 := by
  have hBridge1 : q11EdgeS001G036082P04LogP4 = N3.frac (847676309040918913294623223772002953371024817253741382111103983651233421303465129474095201) (537444183733040826679810698477332997754512577012295176783464762213064488769817411899566650390625) := rfl
  have hBridge2 : q11EdgeS001G036082P04LogP3 = N3.frac (27936534686497795476537506149690861939720698291192104202644535911401) (627696960191890675042213566923302539370018653790277657797428131103515625) := rfl
  have hBridge3 : q11EdgeS001G036082P04LogY = N3.frac (-174192220651) (925319407125) := rfl
  have hInt4 : (925319407125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (925319407125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (856216005202161500765625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-174192220651 : Int) * (-174192220651 : Int) * (856216005202161500765625 : Int) = (30342929735326670863801 : Int) * 925319407125 * 925319407125 := rfl
  have hBridge8 : (q11EdgeS001G036082P04LogY * q11EdgeS001G036082P04LogY) = N3.frac (30342929735326670863801) (856216005202161500765625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G036082P04LogY ^ 2) = (q11EdgeS001G036082P04LogY * q11EdgeS001G036082P04LogY) := pow_two q11EdgeS001G036082P04LogY
  have hBridge10 : (q11EdgeS001G036082P04LogY ^ 2) = N3.frac (30342929735326670863801) (856216005202161500765625) := hBridge9.trans hBridge8
  have hInt11 : (627696960191890675042213566923302539370018653790277657797428131103515625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (856216005202161500765625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (537444183733040826679810698477332997754512577012295176783464762213064488769817411899566650390625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (27936534686497795476537506149690861939720698291192104202644535911401 : Int) * (30342929735326670863801 : Int) * (537444183733040826679810698477332997754512577012295176783464762213064488769817411899566650390625 : Int) = (847676309040918913294623223772002953371024817253741382111103983651233421303465129474095201 : Int) * 627696960191890675042213566923302539370018653790277657797428131103515625 * 856216005202161500765625 := rfl
  have hBridge15 : (q11EdgeS001G036082P04LogP3 * (q11EdgeS001G036082P04LogY ^ 2)) = N3.frac (847676309040918913294623223772002953371024817253741382111103983651233421303465129474095201) (537444183733040826679810698477332997754512577012295176783464762213064488769817411899566650390625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (537444183733040826679810698477332997754512577012295176783464762213064488769817411899566650390625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (537444183733040826679810698477332997754512577012295176783464762213064488769817411899566650390625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (847676309040918913294623223772002953371024817253741382111103983651233421303465129474095201 : Int) * 537444183733040826679810698477332997754512577012295176783464762213064488769817411899566650390625 = (847676309040918913294623223772002953371024817253741382111103983651233421303465129474095201 : Int) * 537444183733040826679810698477332997754512577012295176783464762213064488769817411899566650390625 := rfl
  have hBridge19 : (q11EdgeS001G036082P04LogP3 * (q11EdgeS001G036082P04LogY ^ 2)) = q11EdgeS001G036082P04LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G036082P04LogY ^ 2) 3 q11EdgeS001G036082P04LogP3 q11EdgeS001G036082P04LogP4 q11EdgeS001G036082P04LogP3_exact hBridge19
theorem q11EdgeS001G036082P04LogP5_exact : (q11EdgeS001G036082P04LogY ^ 2) ^ (5 : Nat) = q11EdgeS001G036082P04LogP5 := by
  have hBridge1 : q11EdgeS001G036082P04LogP5 = N3.frac (25720982683529658978029350239473820065667922937129126225155902005101258395987775139311431695843486719163578719001) (460168312015040725882912766659961575838998150258979182889776751916693941632837074211903360558818326331675052642822265625) := rfl
  have hBridge2 : q11EdgeS001G036082P04LogP4 = N3.frac (847676309040918913294623223772002953371024817253741382111103983651233421303465129474095201) (537444183733040826679810698477332997754512577012295176783464762213064488769817411899566650390625) := rfl
  have hBridge3 : q11EdgeS001G036082P04LogY = N3.frac (-174192220651) (925319407125) := rfl
  have hInt4 : (925319407125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (925319407125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (856216005202161500765625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-174192220651 : Int) * (-174192220651 : Int) * (856216005202161500765625 : Int) = (30342929735326670863801 : Int) * 925319407125 * 925319407125 := rfl
  have hBridge8 : (q11EdgeS001G036082P04LogY * q11EdgeS001G036082P04LogY) = N3.frac (30342929735326670863801) (856216005202161500765625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G036082P04LogY ^ 2) = (q11EdgeS001G036082P04LogY * q11EdgeS001G036082P04LogY) := pow_two q11EdgeS001G036082P04LogY
  have hBridge10 : (q11EdgeS001G036082P04LogY ^ 2) = N3.frac (30342929735326670863801) (856216005202161500765625) := hBridge9.trans hBridge8
  have hInt11 : (537444183733040826679810698477332997754512577012295176783464762213064488769817411899566650390625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (856216005202161500765625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (460168312015040725882912766659961575838998150258979182889776751916693941632837074211903360558818326331675052642822265625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (847676309040918913294623223772002953371024817253741382111103983651233421303465129474095201 : Int) * (30342929735326670863801 : Int) * (460168312015040725882912766659961575838998150258979182889776751916693941632837074211903360558818326331675052642822265625 : Int) = (25720982683529658978029350239473820065667922937129126225155902005101258395987775139311431695843486719163578719001 : Int) * 537444183733040826679810698477332997754512577012295176783464762213064488769817411899566650390625 * 856216005202161500765625 := rfl
  have hBridge15 : (q11EdgeS001G036082P04LogP4 * (q11EdgeS001G036082P04LogY ^ 2)) = N3.frac (25720982683529658978029350239473820065667922937129126225155902005101258395987775139311431695843486719163578719001) (460168312015040725882912766659961575838998150258979182889776751916693941632837074211903360558818326331675052642822265625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (460168312015040725882912766659961575838998150258979182889776751916693941632837074211903360558818326331675052642822265625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (460168312015040725882912766659961575838998150258979182889776751916693941632837074211903360558818326331675052642822265625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (25720982683529658978029350239473820065667922937129126225155902005101258395987775139311431695843486719163578719001 : Int) * 460168312015040725882912766659961575838998150258979182889776751916693941632837074211903360558818326331675052642822265625 = (25720982683529658978029350239473820065667922937129126225155902005101258395987775139311431695843486719163578719001 : Int) * 460168312015040725882912766659961575838998150258979182889776751916693941632837074211903360558818326331675052642822265625 := rfl
  have hBridge19 : (q11EdgeS001G036082P04LogP4 * (q11EdgeS001G036082P04LogY ^ 2)) = q11EdgeS001G036082P04LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G036082P04LogY ^ 2) 4 q11EdgeS001G036082P04LogP4 q11EdgeS001G036082P04LogP5 q11EdgeS001G036082P04LogP4_exact hBridge19
theorem q11EdgeS001G036082P04LogP6_exact : (q11EdgeS001G036082P04LogY ^ 2) ^ (6 : Nat) = q11EdgeS001G036082P04LogP6 := by
  have hBridge1 : q11EdgeS001G036082P04LogP6 = N3.frac (780449970289894479789895679798015348348054550533280886601740796640381135993435602959796038446625827581421349149637490155089517721782801) (394003473834139986789512686425183518949604428505141577407362584741790319245162984465230010064676581061593180038548179451026953756809234619140625) := rfl
  have hBridge2 : q11EdgeS001G036082P04LogP5 = N3.frac (25720982683529658978029350239473820065667922937129126225155902005101258395987775139311431695843486719163578719001) (460168312015040725882912766659961575838998150258979182889776751916693941632837074211903360558818326331675052642822265625) := rfl
  have hBridge3 : q11EdgeS001G036082P04LogY = N3.frac (-174192220651) (925319407125) := rfl
  have hInt4 : (925319407125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (925319407125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (856216005202161500765625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-174192220651 : Int) * (-174192220651 : Int) * (856216005202161500765625 : Int) = (30342929735326670863801 : Int) * 925319407125 * 925319407125 := rfl
  have hBridge8 : (q11EdgeS001G036082P04LogY * q11EdgeS001G036082P04LogY) = N3.frac (30342929735326670863801) (856216005202161500765625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G036082P04LogY ^ 2) = (q11EdgeS001G036082P04LogY * q11EdgeS001G036082P04LogY) := pow_two q11EdgeS001G036082P04LogY
  have hBridge10 : (q11EdgeS001G036082P04LogY ^ 2) = N3.frac (30342929735326670863801) (856216005202161500765625) := hBridge9.trans hBridge8
  have hInt11 : (460168312015040725882912766659961575838998150258979182889776751916693941632837074211903360558818326331675052642822265625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (856216005202161500765625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (394003473834139986789512686425183518949604428505141577407362584741790319245162984465230010064676581061593180038548179451026953756809234619140625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (25720982683529658978029350239473820065667922937129126225155902005101258395987775139311431695843486719163578719001 : Int) * (30342929735326670863801 : Int) * (394003473834139986789512686425183518949604428505141577407362584741790319245162984465230010064676581061593180038548179451026953756809234619140625 : Int) = (780449970289894479789895679798015348348054550533280886601740796640381135993435602959796038446625827581421349149637490155089517721782801 : Int) * 460168312015040725882912766659961575838998150258979182889776751916693941632837074211903360558818326331675052642822265625 * 856216005202161500765625 := rfl
  have hBridge15 : (q11EdgeS001G036082P04LogP5 * (q11EdgeS001G036082P04LogY ^ 2)) = N3.frac (780449970289894479789895679798015348348054550533280886601740796640381135993435602959796038446625827581421349149637490155089517721782801) (394003473834139986789512686425183518949604428505141577407362584741790319245162984465230010064676581061593180038548179451026953756809234619140625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (394003473834139986789512686425183518949604428505141577407362584741790319245162984465230010064676581061593180038548179451026953756809234619140625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (394003473834139986789512686425183518949604428505141577407362584741790319245162984465230010064676581061593180038548179451026953756809234619140625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (780449970289894479789895679798015348348054550533280886601740796640381135993435602959796038446625827581421349149637490155089517721782801 : Int) * 394003473834139986789512686425183518949604428505141577407362584741790319245162984465230010064676581061593180038548179451026953756809234619140625 = (780449970289894479789895679798015348348054550533280886601740796640381135993435602959796038446625827581421349149637490155089517721782801 : Int) * 394003473834139986789512686425183518949604428505141577407362584741790319245162984465230010064676581061593180038548179451026953756809234619140625 := rfl
  have hBridge19 : (q11EdgeS001G036082P04LogP5 * (q11EdgeS001G036082P04LogY ^ 2)) = q11EdgeS001G036082P04LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G036082P04LogY ^ 2) 5 q11EdgeS001G036082P04LogP5 q11EdgeS001G036082P04LogP6 q11EdgeS001G036082P04LogP5_exact hBridge19
def q11EdgeS001G036082P04LogPositive : QI := ⟨((276320457551 : Rat) / 274877906944), ((552640915953 : Rat) / 549755813888)⟩
theorem q11EdgeS001G036082P04LogPositive_exact : logPos q11EdgeS001G036082P04LogArgument q11EdgeS001G036082P04LogK = q11EdgeS001G036082P04LogPositive := by
  refine q11LogPos082_exact q11EdgeS001G036082P04LogArgument q11EdgeS001G036082P04LogK q11EdgeS001G036082P04LogDown q11EdgeS001G036082P04LogUp q11EdgeS001G036082P04LogY q11EdgeS001G036082P04LogH0 q11EdgeS001G036082P04LogP6 q11EdgeS001G036082P04LogPositive
    q11EdgeS001G036082P04LogDown_exact q11EdgeS001G036082P04LogUp_exact q11EdgeS001G036082P04LogY_exact q11EdgeS001G036082P04LogH0_exact q11EdgeS001G036082P04LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G036082P04LogDown = N3.frac (375563593237) (549755813888) := rfl
  have hBridge5 : q11EdgeS001G036082P04LogUp = N3.frac (751127186475) (1099511627776) := rfl
  have hBridge6 : q11EdgeS001G036082P04LogY = N3.frac (-174192220651) (925319407125) := rfl
  have hBridge7 : q11EdgeS001G036082P04LogH0 = N3.frac (11953551381467902429470734329223524277179250251093371957511493182163053437234816192821071186625968234246431387213405537044) (11810986675052711964328094344272347113200952523313799027504269965861811168576151571438852921009670375846326351165771484375) := rfl
  have hBridge8 : q11EdgeS001G036082P04LogP6 = N3.frac (780449970289894479789895679798015348348054550533280886601740796640381135993435602959796038446625827581421349149637490155089517721782801) (394003473834139986789512686425183518949604428505141577407362584741790319245162984465230010064676581061593180038548179451026953756809234619140625) := rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : 0 < (549755813888 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 549755813887 rfl
  have hInt11 : (0 : Int) * 549755813888 < (375563593237 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 375563593236 rfl
  have hBridge12 : (0 : Rat) < q11EdgeS001G036082P04LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (925319407125 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 925319407124 rfl
  have hInt14 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt15 : (-174192220651 : Int) * 1 < (0 : Int) * 925319407125 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 174192220650 rfl
  have hBridge16 : q11EdgeS001G036082P04LogY < (0 : Rat) := by simpa only [hBridge6, hBridge1] using N3.lt hInt13 hInt14 hInt15
  have hBridge17 : (-q11EdgeS001G036082P04LogY) = N3.frac (174192220651) (925319407125) := (congrArg (fun a : Rat => -a) hBridge6).trans (N3.neg (-174192220651) (925319407125))
  have hInt18 : (925319407125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (11810986675052711964328094344272347113200952523313799027504269965861811168576151571438852921009670375846326351165771484375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (10928935187721050462955466407623153870319310649857997256461652653217195100185588002497936468058742648569798619369976222515106201171875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (-174192220651 : Int) * (11953551381467902429470734329223524277179250251093371957511493182163053437234816192821071186625968234246431387213405537044 : Int) * (10928935187721050462955466407623153870319310649857997256461652653217195100185588002497936468058742648569798619369976222515106201171875 : Int) = (-2082215659803722732268505119423104618390263243617203802026457817255828741798711081559315794302929058866371230910809557333913602295644 : Int) * 925319407125 * 11810986675052711964328094344272347113200952523313799027504269965861811168576151571438852921009670375846326351165771484375 := rfl
  have hBridge22 : (q11EdgeS001G036082P04LogY * q11EdgeS001G036082P04LogH0) = N3.frac (-2082215659803722732268505119423104618390263243617203802026457817255828741798711081559315794302929058866371230910809557333913602295644) (10928935187721050462955466407623153870319310649857997256461652653217195100185588002497936468058742648569798619369976222515106201171875) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (10928935187721050462955466407623153870319310649857997256461652653217195100185588002497936468058742648569798619369976222515106201171875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (10928935187721050462955466407623153870319310649857997256461652653217195100185588002497936468058742648569798619369976222515106201171875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (2 : Int) * (-2082215659803722732268505119423104618390263243617203802026457817255828741798711081559315794302929058866371230910809557333913602295644 : Int) * (10928935187721050462955466407623153870319310649857997256461652653217195100185588002497936468058742648569798619369976222515106201171875 : Int) = (-4164431319607445464537010238846209236780526487234407604052915634511657483597422163118631588605858117732742461821619114667827204591288 : Int) * 1 * 10928935187721050462955466407623153870319310649857997256461652653217195100185588002497936468058742648569798619369976222515106201171875 := rfl
  have hBridge27 : ((2 : Rat) * (q11EdgeS001G036082P04LogY * q11EdgeS001G036082P04LogH0)) = N3.frac (-4164431319607445464537010238846209236780526487234407604052915634511657483597422163118631588605858117732742461821619114667827204591288) (10928935187721050462955466407623153870319310649857997256461652653217195100185588002497936468058742648569798619369976222515106201171875) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge22).trans (N3.mul hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (925319407125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (394003473834139986789512686425183518949604428505141577407362584741790319245162984465230010064676581061593180038548179451026953756809234619140625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (364579060813396863160327211170616849423769172537652054420768041523180989414998690309362218089804316892785404461212786055372368822645512409508228302001953125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (174192220651 : Int) * (780449970289894479789895679798015348348054550533280886601740796640381135993435602959796038446625827581421349149637490155089517721782801 : Int) * (364579060813396863160327211170616849423769172537652054420768041523180989414998690309362218089804316892785404461212786055372368822645512409508228302001953125 : Int) = (135948313431803693659068368375647532671328946613077893917891342409089790337706572638332020211050325444498429319275764901757193481649964500888823451 : Int) * 925319407125 * 394003473834139986789512686425183518949604428505141577407362584741790319245162984465230010064676581061593180038548179451026953756809234619140625 := rfl
  have hBridge32 : ((-q11EdgeS001G036082P04LogY) * q11EdgeS001G036082P04LogP6) = N3.frac (135948313431803693659068368375647532671328946613077893917891342409089790337706572638332020211050325444498429319275764901757193481649964500888823451) (364579060813396863160327211170616849423769172537652054420768041523180989414998690309362218089804316892785404461212786055372368822645512409508228302001953125) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge8).trans (N3.mul hInt28 hInt29 hInt30 hInt31)
  have hInt33 : (925319407125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (925319407125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (856216005202161500765625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (-174192220651 : Int) * (-174192220651 : Int) * (856216005202161500765625 : Int) = (30342929735326670863801 : Int) * 925319407125 * 925319407125 := rfl
  have hBridge37 : (q11EdgeS001G036082P04LogY * q11EdgeS001G036082P04LogY) = N3.frac (30342929735326670863801) (856216005202161500765625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt33 hInt34 hInt35 hInt36)
  have hBridge38 : (q11EdgeS001G036082P04LogY ^ 2) = (q11EdgeS001G036082P04LogY * q11EdgeS001G036082P04LogY) := pow_two q11EdgeS001G036082P04LogY
  have hBridge39 : (q11EdgeS001G036082P04LogY ^ 2) = N3.frac (30342929735326670863801) (856216005202161500765625) := hBridge38.trans hBridge37
  have hInt40 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (856216005202161500765625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : (856216005202161500765625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt43 : ((1 : Int) * 856216005202161500765625 - (30342929735326670863801 : Int) * 1) * (856216005202161500765625 : Int) = (825873075466834829901824 : Int) * 1 * 856216005202161500765625 := rfl
  have hBridge44 : ((1 : Rat) - (q11EdgeS001G036082P04LogY ^ 2)) = N3.frac (825873075466834829901824) (856216005202161500765625) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge39).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (364579060813396863160327211170616849423769172537652054420768041523180989414998690309362218089804316892785404461212786055372368822645512409508228302001953125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (856216005202161500765625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (351658960327047809900221565042667745550692604780182565692469911453039357383059363029706457252103501187990262918722080087296000000000000000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt48 : (825873075466834829901824 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (135948313431803693659068368375647532671328946613077893917891342409089790337706572638332020211050325444498429319275764901757193481649964500888823451 : Int) * 856216005202161500765625 * (351658960327047809900221565042667745550692604780182565692469911453039357383059363029706457252103501187990262918722080087296000000000000000000000000000000000 : Int) = (135948313431803693659068368375647532671328946613077893917891342409089790337706572638332020211050325444498429319275764901757193481649964500888823451 : Int) * 364579060813396863160327211170616849423769172537652054420768041523180989414998690309362218089804316892785404461212786055372368822645512409508228302001953125 * (825873075466834829901824 : Int) := rfl
  have hBridge50 : (((-q11EdgeS001G036082P04LogY) * q11EdgeS001G036082P04LogP6) / ((1 : Rat) - (q11EdgeS001G036082P04LogY ^ 2))) = N3.frac (135948313431803693659068368375647532671328946613077893917891342409089790337706572638332020211050325444498429319275764901757193481649964500888823451) (351658960327047809900221565042667745550692604780182565692469911453039357383059363029706457252103501187990262918722080087296000000000000000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge32 hBridge44).trans (N3.div hInt45 hInt48 hInt46 hInt47 hInt49)
  have hInt51 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt52 : (351658960327047809900221565042667745550692604780182565692469911453039357383059363029706457252103501187990262918722080087296000000000000000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt53 : (175829480163523904950110782521333872775346302390091282846234955726519678691529681514853228626051750593995131459361040043648000000000000000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (2 : Int) * (135948313431803693659068368375647532671328946613077893917891342409089790337706572638332020211050325444498429319275764901757193481649964500888823451 : Int) * (175829480163523904950110782521333872775346302390091282846234955726519678691529681514853228626051750593995131459361040043648000000000000000000000000000000000 : Int) = (135948313431803693659068368375647532671328946613077893917891342409089790337706572638332020211050325444498429319275764901757193481649964500888823451 : Int) * 1 * 351658960327047809900221565042667745550692604780182565692469911453039357383059363029706457252103501187990262918722080087296000000000000000000000000000000000 := rfl
  have hBridge55 : ((2 : Rat) * (((-q11EdgeS001G036082P04LogY) * q11EdgeS001G036082P04LogP6) / ((1 : Rat) - (q11EdgeS001G036082P04LogY ^ 2)))) = N3.frac (135948313431803693659068368375647532671328946613077893917891342409089790337706572638332020211050325444498429319275764901757193481649964500888823451) (175829480163523904950110782521333872775346302390091282846234955726519678691529681514853228626051750593995131459361040043648000000000000000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge50).trans (N3.mul hInt51 hInt52 hInt53 hInt54)
  have hInt56 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge57 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt56
  have hBridge58 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge60 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge61 : (q11EdgeS001G036082P04LogK : Rat) = (2 : Rat) := by simp only [q11EdgeS001G036082P04LogK, Int.cast_ofNat]
  have hBridge62 : (q11EdgeS001G036082P04LogK : Rat) = N3.frac (2) (1) := hBridge61.trans hBridge60
  have hInt63 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt64 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt65 : (0 : Int) * 1 ≤ (2 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hBridge66 : (0 : Rat) ≤ (q11EdgeS001G036082P04LogK : Rat) := by simpa only [hBridge1, hBridge62] using N3.le hInt63 hInt64 hInt65
  have hInt67 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt68 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : ((751127186475 : Int) * 549755813888 - (375563593237 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 549755813888 := rfl
  have hBridge71 : (q11EdgeS001G036082P04LogUp - q11EdgeS001G036082P04LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt67 hInt68 hInt69 hInt70)
  have hInt72 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt73 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (751127186474 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (375563593237 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : (1 : Int) * 549755813888 * (751127186474 : Int) = (1 : Int) * 1099511627776 * (375563593237 : Int) := rfl
  have hBridge77 : ((q11EdgeS001G036082P04LogUp - q11EdgeS001G036082P04LogDown) / q11EdgeS001G036082P04LogDown) = N3.frac (1) (751127186474) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge71 hBridge4).trans (N3.div hInt72 hInt75 hInt73 hInt74 hInt76)
  have hInt78 : (10928935187721050462955466407623153870319310649857997256461652653217195100185588002497936468058742648569798619369976222515106201171875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt79 : (175829480163523904950110782521333872775346302390091282846234955726519678691529681514853228626051750593995131459361040043648000000000000000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt80 : (386824856359752590890243721546934520105761865258200822261716902598343293121365299332677102977313851306789289210594288096025600000000000000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt81 : ((-4164431319607445464537010238846209236780526487234407604052915634511657483597422163118631588605858117732742461821619114667827204591288 : Int) * 175829480163523904950110782521333872775346302390091282846234955726519678691529681514853228626051750593995131459361040043648000000000000000000000000000000000 - (135948313431803693659068368375647532671328946613077893917891342409089790337706572638332020211050325444498429319275764901757193481649964500888823451 : Int) * 10928935187721050462955466407623153870319310649857997256461652653217195100185588002497936468058742648569798619369976222515106201171875) * (386824856359752590890243721546934520105761865258200822261716902598343293121365299332677102977313851306789289210594288096025600000000000000000000000000000000 : Int) = (-147398216077426733782200455687094506659580878082029247364955828335121396284202873584420877178135293146543415192779691605602827761581574806503659730087656277 : Int) * 10928935187721050462955466407623153870319310649857997256461652653217195100185588002497936468058742648569798619369976222515106201171875 * 175829480163523904950110782521333872775346302390091282846234955726519678691529681514853228626051750593995131459361040043648000000000000000000000000000000000 := rfl
  have hBridge82 : (((2 : Rat) * (q11EdgeS001G036082P04LogY * q11EdgeS001G036082P04LogH0)) - ((2 : Rat) * (((-q11EdgeS001G036082P04LogY) * q11EdgeS001G036082P04LogP6) / ((1 : Rat) - (q11EdgeS001G036082P04LogY ^ 2))))) = N3.frac (-147398216077426733782200455687094506659580878082029247364955828335121396284202873584420877178135293146543415192779691605602827761581574806503659730087656277) (386824856359752590890243721546934520105761865258200822261716902598343293121365299332677102977313851306789289210594288096025600000000000000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge27 hBridge55).trans (N3.sub hInt78 hInt79 hInt80 hInt81)
  have hInt83 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt84 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt85 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt86 : (2 : Int) * (693147180559945309417 : Int) * (500000000000000000000 : Int) = (693147180559945309417 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge87 : ((q11EdgeS001G036082P04LogK : Rat) * L2.lo) = N3.frac (693147180559945309417) (500000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge58).trans (N3.mul hInt83 hInt84 hInt85 hInt86)
  have hInt88 : (386824856359752590890243721546934520105761865258200822261716902598343293121365299332677102977313851306789289210594288096025600000000000000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt90 : (386824856359752590890243721546934520105761865258200822261716902598343293121365299332677102977313851306789289210594288096025600000000000000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt91 : ((-147398216077426733782200455687094506659580878082029247364955828335121396284202873584420877178135293146543415192779691605602827761581574806503659730087656277 : Int) * 500000000000000000000 + (693147180559945309417 : Int) * 386824856359752590890243721546934520105761865258200822261716902598343293121365299332677102977313851306789289210594288096025600000000000000000000000000000000) * (386824856359752590890243721546934520105761865258200822261716902598343293121365299332677102977313851306789289210594288096025600000000000000000000000000000000 : Int) = (388854901035109941733428284062041166148623078725412966696869401689753041871949009457040394917099514961103558951276138909828036578798213993402490669912343723 : Int) * 386824856359752590890243721546934520105761865258200822261716902598343293121365299332677102977313851306789289210594288096025600000000000000000000000000000000 * 500000000000000000000 := rfl
  have hBridge92 : ((((2 : Rat) * (q11EdgeS001G036082P04LogY * q11EdgeS001G036082P04LogH0)) - ((2 : Rat) * (((-q11EdgeS001G036082P04LogY) * q11EdgeS001G036082P04LogP6) / ((1 : Rat) - (q11EdgeS001G036082P04LogY ^ 2))))) + ((q11EdgeS001G036082P04LogK : Rat) * L2.lo)) = N3.frac (388854901035109941733428284062041166148623078725412966696869401689753041871949009457040394917099514961103558951276138909828036578798213993402490669912343723) (386824856359752590890243721546934520105761865258200822261716902598343293121365299332677102977313851306789289210594288096025600000000000000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge82 hBridge87).trans (N3.add hInt88 hInt89 hInt90 hInt91)
  have hInt93 : (10928935187721050462955466407623153870319310649857997256461652653217195100185588002497936468058742648569798619369976222515106201171875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (175829480163523904950110782521333872775346302390091282846234955726519678691529681514853228626051750593995131459361040043648000000000000000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt95 : (276303468828394707778745515390667514361258475184429158758369216141673780800975213809055073555224179504849492293281634354304000000000000000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt96 : ((-4164431319607445464537010238846209236780526487234407604052915634511657483597422163118631588605858117732742461821619114667827204591288 : Int) * 175829480163523904950110782521333872775346302390091282846234955726519678691529681514853228626051750593995131459361040043648000000000000000000000000000000000 + (135948313431803693659068368375647532671328946613077893917891342409089790337706572638332020211050325444498429319275764901757193481649964500888823451 : Int) * 10928935187721050462955466407623153870319310649857997256461652653217195100185588002497936468058742648569798619369976222515106201171875) * (276303468828394707778745515390667514361258475184429158758369216141673780800975213809055073555224179504849492293281634354304000000000000000000000000000000000 : Int) = (-105284439628038681915903002562281204147665524520129915905295067925999635488719854356079969692481717298515702312133287571992472995607088205174154232983452209 : Int) * 10928935187721050462955466407623153870319310649857997256461652653217195100185588002497936468058742648569798619369976222515106201171875 * 175829480163523904950110782521333872775346302390091282846234955726519678691529681514853228626051750593995131459361040043648000000000000000000000000000000000 := rfl
  have hBridge97 : (((2 : Rat) * (q11EdgeS001G036082P04LogY * q11EdgeS001G036082P04LogH0)) + ((2 : Rat) * (((-q11EdgeS001G036082P04LogY) * q11EdgeS001G036082P04LogP6) / ((1 : Rat) - (q11EdgeS001G036082P04LogY ^ 2))))) = N3.frac (-105284439628038681915903002562281204147665524520129915905295067925999635488719854356079969692481717298515702312133287571992472995607088205174154232983452209) (276303468828394707778745515390667514361258475184429158758369216141673780800975213809055073555224179504849492293281634354304000000000000000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge27 hBridge55).trans (N3.add hInt93 hInt94 hInt95 hInt96)
  have hInt98 : (276303468828394707778745515390667514361258475184429158758369216141673780800975213809055073555224179504849492293281634354304000000000000000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (751127186474 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt100 : (1934124281798762954451218607734672600528809326291004111308584512991716465606826496663385514886569256533946446052971440480128000000000000000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt101 : ((-105284439628038681915903002562281204147665524520129915905295067925999635488719854356079969692481717298515702312133287571992472995607088205174154232983452209 : Int) * 751127186474 + (1 : Int) * 276303468828394707778745515390667514361258475184429158758369216141673780800975213809055073555224179504849492293281634354304000000000000000000000000000000000) * (1934124281798762954451218607734672600528809326291004111308584512991716465606826496663385514886569256533946446052971440480128000000000000000000000000000000000 : Int) = (-736991077393695810986011823009751685478449452845093332837312994279132414026139991758014496290731549129593566107722258832875310969249617436219079630884165463 : Int) * 276303468828394707778745515390667514361258475184429158758369216141673780800975213809055073555224179504849492293281634354304000000000000000000000000000000000 * 751127186474 := rfl
  have hBridge102 : ((((2 : Rat) * (q11EdgeS001G036082P04LogY * q11EdgeS001G036082P04LogH0)) + ((2 : Rat) * (((-q11EdgeS001G036082P04LogY) * q11EdgeS001G036082P04LogP6) / ((1 : Rat) - (q11EdgeS001G036082P04LogY ^ 2))))) + ((q11EdgeS001G036082P04LogUp - q11EdgeS001G036082P04LogDown) / q11EdgeS001G036082P04LogDown)) = N3.frac (-736991077393695810986011823009751685478449452845093332837312994279132414026139991758014496290731549129593566107722258832875310969249617436219079630884165463) (1934124281798762954451218607734672600528809326291004111308584512991716465606826496663385514886569256533946446052971440480128000000000000000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge97 hBridge77).trans (N3.add hInt98 hInt99 hInt100 hInt101)
  have hInt103 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt105 : (250000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt106 : (2 : Int) * (693147180559945309418 : Int) * (250000000000000000000 : Int) = (346573590279972654709 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge107 : ((q11EdgeS001G036082P04LogK : Rat) * L2.hi) = N3.frac (346573590279972654709) (250000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge59).trans (N3.mul hInt103 hInt104 hInt105 hInt106)
  have hInt108 : (1934124281798762954451218607734672600528809326291004111308584512991716465606826496663385514886569256533946446052971440480128000000000000000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (250000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt110 : (1934124281798762954451218607734672600528809326291004111308584512991716465606826496663385514886569256533946446052971440480128000000000000000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt111 : ((-736991077393695810986011823009751685478449452845093332837312994279132414026139991758014496290731549129593566107722258832875310969249617436219079630884165463 : Int) * 250000000000000000000 + (346573590279972654709 : Int) * 1934124281798762954451218607734672600528809326291004111308584512991716465606826496663385514886569256533946446052971440480128000000000000000000000000000000000) * (1934124281798762954451218607734672600528809326291004111308584512991716465606826496663385514886569256533946446052971440480128000000000000000000000000000000000 : Int) = (1944274508168987566596000124299524204471472768407587082672870774497821784977236592475275297116656144401968075642330032257346903624755269444271928369115834537 : Int) * 1934124281798762954451218607734672600528809326291004111308584512991716465606826496663385514886569256533946446052971440480128000000000000000000000000000000000 * 250000000000000000000 := rfl
  have hBridge112 : (((((2 : Rat) * (q11EdgeS001G036082P04LogY * q11EdgeS001G036082P04LogH0)) + ((2 : Rat) * (((-q11EdgeS001G036082P04LogY) * q11EdgeS001G036082P04LogP6) / ((1 : Rat) - (q11EdgeS001G036082P04LogY ^ 2))))) + ((q11EdgeS001G036082P04LogUp - q11EdgeS001G036082P04LogDown) / q11EdgeS001G036082P04LogDown)) + ((q11EdgeS001G036082P04LogK : Rat) * L2.hi)) = N3.frac (1944274508168987566596000124299524204471472768407587082672870774497821784977236592475275297116656144401968075642330032257346903624755269444271928369115834537) (1934124281798762954451218607734672600528809326291004111308584512991716465606826496663385514886569256533946446052971440480128000000000000000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge102 hBridge107).trans (N3.add hInt108 hInt109 hInt110 hInt111)
  have hInt113 : 0 < (386824856359752590890243721546934520105761865258200822261716902598343293121365299332677102977313851306789289210594288096025600000000000000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt114 : (1105281830204 : Int) * 386824856359752590890243721546934520105761865258200822261716902598343293121365299332677102977313851306789289210594288096025600000000000000000000000000000000 ≤ (388854901035109941733428284062041166148623078725412966696869401689753041871949009457040394917099514961103558951276138909828036578798213993402490669912343723 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 82366658642809442997463496950919952086358501083989027968693888603059600103654316955933207375056758154477831929688916559271957727553841207973754110946050048 rfl
  have hInt115 : (388854901035109941733428284062041166148623078725412966696869401689753041871949009457040394917099514961103558951276138909828036578798213993402490669912343723 : Int) * 1099511627776 < ((1105281830204 : Int)+1) * 386824856359752590890243721546934520105761865258200822261716902598343293121365299332677102977313851306789289210594288096025600000000000000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 304458197716943147892780224596014568019403364174211794293023013995283693017710982376743895602257093152311457280905371536753642272446158792026245889053949951 rfl
  have hBridge116 : (rdn ((((2 : Rat) * (q11EdgeS001G036082P04LogY * q11EdgeS001G036082P04LogH0)) - ((2 : Rat) * (((-q11EdgeS001G036082P04LogY) * q11EdgeS001G036082P04LogP6) / ((1 : Rat) - (q11EdgeS001G036082P04LogY ^ 2))))) + ((q11EdgeS001G036082P04LogK : Rat) * L2.lo))) = N3.frac (1105281830204) 1099511627776 := root129_rdn_cert (1105281830204 : Int) hInt113 hBridge92 hInt114 hInt115
  have hInt117 : 0 < (1934124281798762954451218607734672600528809326291004111308584512991716465606826496663385514886569256533946446052971440480128000000000000000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt118 : ((1105281831906 : Int)-1) * 1934124281798762954451218607734672600528809326291004111308584512991716465606826496663385514886569256533946446052971440480128000000000000000000000000000000000 < (1944274508168987566596000124299524204471472768407587082672870774497821784977236592475275297116656144401968075642330032257346903624755269444271928369115834537 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1786161771180323322665655742847837456513237429080412911001212570410151193161382933387720550985810194892060134163533150684220996304902880309024197673549299711 rfl
  have hInt119 : (1944274508168987566596000124299524204471472768407587082672870774497821784977236592475275297116656144401968075642330032257346903624755269444271928369115834537 : Int) * 1099511627776 ≤ (1105281831906 : Int) * 1934124281798762954451218607734672600528809326291004111308584512991716465606826496663385514886569256533946446052971440480128000000000000000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 147962510618439631785562864886835144015571897210591200307371942581565272445443563275664963900759061641886311889438289795907003695097119690975802326450700288 rfl
  have hBridge120 : (rup (((((2 : Rat) * (q11EdgeS001G036082P04LogY * q11EdgeS001G036082P04LogH0)) + ((2 : Rat) * (((-q11EdgeS001G036082P04LogY) * q11EdgeS001G036082P04LogP6) / ((1 : Rat) - (q11EdgeS001G036082P04LogY ^ 2))))) + ((q11EdgeS001G036082P04LogUp - q11EdgeS001G036082P04LogDown) / q11EdgeS001G036082P04LogDown)) + ((q11EdgeS001G036082P04LogK : Rat) * L2.hi))) = N3.frac (1105281831906) 1099511627776 := root129_rup_cert (1105281831906 : Int) hInt117 hBridge112 hInt118 hInt119
  have hBridge121 : q11EdgeS001G036082P04LogPositive.lo = N3.frac (276320457551) (274877906944) := rfl
  have hBridge122 : q11EdgeS001G036082P04LogPositive.hi = N3.frac (552640915953) (549755813888) := rfl
  have hInt123 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt124 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt125 : (1105281830204 : Int) * 274877906944 = (276320457551 : Int) * 1099511627776 := rfl
  have hBridge126 : (rdn ((((2 : Rat) * (q11EdgeS001G036082P04LogY * q11EdgeS001G036082P04LogH0)) - ((2 : Rat) * (((-q11EdgeS001G036082P04LogY) * q11EdgeS001G036082P04LogP6) / ((1 : Rat) - (q11EdgeS001G036082P04LogY ^ 2))))) + ((q11EdgeS001G036082P04LogK : Rat) * L2.lo))) = q11EdgeS001G036082P04LogPositive.lo := by simpa only [hBridge116, hBridge121] using N3.eq hInt123 hInt124 hInt125
  have hInt127 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt128 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt129 : (1105281831906 : Int) * 549755813888 = (552640915953 : Int) * 1099511627776 := rfl
  have hBridge130 : (rup (((((2 : Rat) * (q11EdgeS001G036082P04LogY * q11EdgeS001G036082P04LogH0)) + ((2 : Rat) * (((-q11EdgeS001G036082P04LogY) * q11EdgeS001G036082P04LogP6) / ((1 : Rat) - (q11EdgeS001G036082P04LogY ^ 2))))) + ((q11EdgeS001G036082P04LogUp - q11EdgeS001G036082P04LogDown) / q11EdgeS001G036082P04LogDown)) + ((q11EdgeS001G036082P04LogK : Rat) * L2.hi))) = q11EdgeS001G036082P04LogPositive.hi := by simpa only [hBridge120, hBridge122] using N3.eq hInt127 hInt128 hInt129
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge66, abs_of_neg hBridge16]
  exact ⟨hBridge126, hBridge130⟩
def q11EdgeS001G036082P04LogValue : QI := ⟨((276320457551 : Rat) / 274877906944), ((552640915953 : Rat) / 549755813888)⟩
theorem q11EdgeS001G036082P04LogValue_exact : logI q11EdgeS001G036082P04LogArgument = q11EdgeS001G036082P04LogValue := by
  refine q11LogI082_exact q11EdgeS001G036082P04LogArgument q11EdgeS001G036082P04LogK q11EdgeS001G036082P04LogPositive q11EdgeS001G036082P04LogValue q11EdgeS001G036082P04LogK_exact q11EdgeS001G036082P04LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G036082P04LogArgument = N3.frac (1049604676550391549363594035575307704361) (384106902005645968101847480134025000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (384106902005645968101847480134025000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 384106902005645968101847480134024999999 rfl
  have hInt7 : (0 : Int) * 384106902005645968101847480134025000000 < (1049604676550391549363594035575307704361 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1049604676550391549363594035575307704360 rfl
  have hBridge8 : (0 : Rat) < q11EdgeS001G036082P04LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS001G036082P04LogPositive.lo = N3.frac (276320457551) (274877906944) := rfl
  have hBridge10 : q11EdgeS001G036082P04LogPositive.hi = N3.frac (552640915953) (549755813888) := rfl
  have hBridge11 : q11EdgeS001G036082P04LogValue.lo = N3.frac (276320457551) (274877906944) := rfl
  have hBridge12 : q11EdgeS001G036082P04LogValue.hi = N3.frac (552640915953) (549755813888) := rfl
  have hInt13 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (276320457551 : Int) * 274877906944 = (276320457551 : Int) * 274877906944 := rfl
  have hBridge16 : q11EdgeS001G036082P04LogPositive.lo = q11EdgeS001G036082P04LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (552640915953 : Int) * 549755813888 = (552640915953 : Int) * 549755813888 := rfl
  have hBridge20 : q11EdgeS001G036082P04LogPositive.hi = q11EdgeS001G036082P04LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS001G036082P04AtanMagnitude : Rat := ((32290893149650535731 : Rat) / 2627336321875000000)
def q11EdgeS001G036082P04AtanReduced : Rat := ((2627336321875000000 : Rat) / 32290893149650535731)
def q11EdgeS001G036082P04AtanRatio : Rat := ((2627336321875000000 : Rat) / 32290893149650535731)
def q11EdgeS001G036082P04AtanDown : Rat := ((89461348207 : Rat) / 1099511627776)
def q11EdgeS001G036082P04AtanUp : Rat := ((5591334263 : Rat) / 68719476736)
def q11EdgeS001G036082P04AtanIndex : Nat := 0
theorem q11EdgeS001G036082P04AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS001G036082P04AtanArgument = q11EdgeS001G036082P04AtanMagnitude := by
  have hBridge1 : q11EdgeS001G036082P04AtanArgument = N3.frac (32290893149650535731) (2627336321875000000) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (2627336321875000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2627336321874999999 rfl
  have hInt5 : (0 : Int) * 2627336321875000000 ≤ (32290893149650535731 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 32290893149650535731 rfl
  have hBridge6 : (0 : Rat) ≤ q11EdgeS001G036082P04AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS001G036082P04AtanMagnitude = N3.frac (32290893149650535731) (2627336321875000000) := rfl
  have hInt8 : (2627336321875000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (2627336321875000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (32290893149650535731 : Int) * 2627336321875000000 = (32290893149650535731 : Int) * 2627336321875000000 := rfl
  have hBridge11 : q11EdgeS001G036082P04AtanArgument = q11EdgeS001G036082P04AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS001G036082P04AtanReduced_exact : q11AtanPArg082 q11EdgeS001G036082P04AtanMagnitude = q11EdgeS001G036082P04AtanReduced := by
  have hBridge1 : q11EdgeS001G036082P04AtanMagnitude = N3.frac (32290893149650535731) (2627336321875000000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (2627336321875000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2627336321874999999 rfl
  have hInt5 : (1 : Int) * 2627336321875000000 < (32290893149650535731 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 29663556827775535730 rfl
  have hBridge6 : (1 : Rat) < q11EdgeS001G036082P04AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (2627336321875000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (32290893149650535731 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (32290893149650535731 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) * 2627336321875000000 * (32290893149650535731 : Int) = (2627336321875000000 : Int) * 1 * (32290893149650535731 : Int) := rfl
  have hBridge12 : ((1 : Rat) / q11EdgeS001G036082P04AtanMagnitude) = N3.frac (2627336321875000000) (32290893149650535731) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS001G036082P04AtanReduced = N3.frac (2627336321875000000) (32290893149650535731) := rfl
  have hInt14 : (32290893149650535731 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (32290893149650535731 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (2627336321875000000 : Int) * 32290893149650535731 = (2627336321875000000 : Int) * 32290893149650535731 := rfl
  have hBridge17 : ((1 : Rat) / q11EdgeS001G036082P04AtanMagnitude) = q11EdgeS001G036082P04AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS001G036082P04AtanIndex_exact : atIdx q11EdgeS001G036082P04AtanReduced = q11EdgeS001G036082P04AtanIndex := by
  have hBridge1 : q11EdgeS001G036082P04AtanReduced = N3.frac (2627336321875000000) (32290893149650535731) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (32290893149650535731 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 32290893149650535730 rfl
  have hInt11 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt12 : (2627336321875000000 : Int) * 8 < (1 : Int) * 32290893149650535731 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 11272202574650535730 rfl
  have hBridge13 : q11EdgeS001G036082P04AtanReduced < ((1 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge9] using N3.lt hInt10 hInt11 hInt12
  simp only [atIdx, if_pos hBridge13, q11EdgeS001G036082P04AtanIndex]
theorem q11EdgeS001G036082P04AtanRatio_exact : (q11EdgeS001G036082P04AtanReduced - (q11EdgeS001G036082P04AtanIndex : Rat) / 4) / (1 + q11EdgeS001G036082P04AtanReduced * ((q11EdgeS001G036082P04AtanIndex : Rat) / 4)) = q11EdgeS001G036082P04AtanRatio := by
  have hBridge1 : q11EdgeS001G036082P04AtanReduced = N3.frac (2627336321875000000) (32290893149650535731) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge3 : (q11EdgeS001G036082P04AtanIndex : Rat) = (0 : Rat) := by simp only [q11EdgeS001G036082P04AtanIndex, Nat.cast_zero]
  have hBridge4 : (q11EdgeS001G036082P04AtanIndex : Rat) = N3.frac (0) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (0 : Int) * 1 * (1 : Int) = (0 : Int) * 1 * (4 : Int) := rfl
  have hBridge11 : ((q11EdgeS001G036082P04AtanIndex : Rat) / (4 : Rat)) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (32290893149650535731 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (32290893149650535731 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : ((2627336321875000000 : Int) * 1 - (0 : Int) * 32290893149650535731) * (32290893149650535731 : Int) = (2627336321875000000 : Int) * 32290893149650535731 * 1 := rfl
  have hBridge16 : (q11EdgeS001G036082P04AtanReduced - ((q11EdgeS001G036082P04AtanIndex : Rat) / (4 : Rat))) = N3.frac (2627336321875000000) (32290893149650535731) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (32290893149650535731 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (2627336321875000000 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 32290893149650535731 * 1 := rfl
  have hBridge22 : (q11EdgeS001G036082P04AtanReduced * ((q11EdgeS001G036082P04AtanIndex : Rat) / (4 : Rat))) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : ((1 : Int) * 1 + (0 : Int) * 1) * (1 : Int) = (1 : Int) * 1 * 1 := rfl
  have hBridge27 : ((1 : Rat) + (q11EdgeS001G036082P04AtanReduced * ((q11EdgeS001G036082P04AtanIndex : Rat) / (4 : Rat)))) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (32290893149650535731 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (32290893149650535731 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (2627336321875000000 : Int) * 1 * (32290893149650535731 : Int) = (2627336321875000000 : Int) * 32290893149650535731 * (1 : Int) := rfl
  have hBridge33 : ((q11EdgeS001G036082P04AtanReduced - ((q11EdgeS001G036082P04AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS001G036082P04AtanReduced * ((q11EdgeS001G036082P04AtanIndex : Rat) / (4 : Rat))))) = N3.frac (2627336321875000000) (32290893149650535731) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS001G036082P04AtanRatio = N3.frac (2627336321875000000) (32290893149650535731) := rfl
  have hInt35 : (32290893149650535731 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (32290893149650535731 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (2627336321875000000 : Int) * 32290893149650535731 = (2627336321875000000 : Int) * 32290893149650535731 := rfl
  have hBridge38 : ((q11EdgeS001G036082P04AtanReduced - ((q11EdgeS001G036082P04AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS001G036082P04AtanReduced * ((q11EdgeS001G036082P04AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS001G036082P04AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS001G036082P04AtanDown_exact : rdn q11EdgeS001G036082P04AtanRatio = q11EdgeS001G036082P04AtanDown := by
  have hBridge1 : q11EdgeS001G036082P04AtanRatio = N3.frac (2627336321875000000) (32290893149650535731) := rfl
  have hInt2 : 0 < (32290893149650535731 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : (89461348207 : Int) * 32290893149650535731 ≤ (2627336321875000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3872389004913715683 rfl
  have hInt4 : (2627336321875000000 : Int) * 1099511627776 < ((89461348207 : Int)+1) * 32290893149650535731 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 28418504144736820047 rfl
  have hBridge5 : (rdn q11EdgeS001G036082P04AtanRatio) = N3.frac (89461348207) 1099511627776 := root129_rdn_cert (89461348207 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS001G036082P04AtanDown = N3.frac (89461348207) (1099511627776) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (89461348207 : Int) * 1099511627776 = (89461348207 : Int) * 1099511627776 := rfl
  have hBridge10 : (rdn q11EdgeS001G036082P04AtanRatio) = q11EdgeS001G036082P04AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS001G036082P04AtanUp_exact : rup q11EdgeS001G036082P04AtanRatio = q11EdgeS001G036082P04AtanUp := by
  have hBridge1 : q11EdgeS001G036082P04AtanRatio = N3.frac (2627336321875000000) (32290893149650535731) := rfl
  have hInt2 : 0 < (32290893149650535731 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : ((89461348208 : Int)-1) * 32290893149650535731 < (2627336321875000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 3872389004913715682 rfl
  have hInt4 : (2627336321875000000 : Int) * 1099511627776 ≤ (89461348208 : Int) * 32290893149650535731 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 28418504144736820048 rfl
  have hBridge5 : (rup q11EdgeS001G036082P04AtanRatio) = N3.frac (89461348208) 1099511627776 := root129_rup_cert (89461348208 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS001G036082P04AtanUp = N3.frac (5591334263) (68719476736) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (89461348208 : Int) * 68719476736 = (5591334263 : Int) * 1099511627776 := rfl
  have hBridge10 : (rup q11EdgeS001G036082P04AtanRatio) = q11EdgeS001G036082P04AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS001G036082P04AtanH0 : Rat := ((115945833046864694298997019190817663226185502355658974114165817432141243930620009341379925463177107360632267098091813121529 : Rat) / (45 * 2 ^ 400))
def q11EdgeS001G036082P04AtanH1 : Rat := ((31913138275561902466465695495077886384466816692335130043763878078324489484116291334435878142590759 : Rat) / (45 * 2 ^ 320))
def q11EdgeS001G036082P04AtanH2 : Rat := ((15826814410055376739281918072766373299092772575959695551870718172898211769 : Rat) / (45 * 2 ^ 240))
def q11EdgeS001G036082P04AtanH3 : Rat := ((13086153537055093343423737431677880847800043129949 : Rat) / (63 * 2 ^ 160))
def q11EdgeS001G036082P04AtanH4 : Rat := ((1202377638213981272975845 : Rat) / (9 * 2 ^ 80))
def q11EdgeS001G036082P04AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS001G036082P04AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS001G036082P04AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS001G036082P04AtanP1 : Rat := ((8003332823014102114849 : Rat) / (1 * 2 ^ 80))
def q11EdgeS001G036082P04AtanP2 : Rat := ((64053336275934877166289633647097214386292801 : Rat) / (1 * 2 ^ 160))
def q11EdgeS001G036082P04AtanP3 : Rat := ((512640168640749474940063905685102058654574475184650699131043902049 : Rat) / (1 * 2 ^ 240))
def q11EdgeS001G036082P04AtanP4 : Rat := ((4102829888077994878642211991404194836724397929602747069813659084163852779934956104425601 : Rat) / (1 * 2 ^ 320))
def q11EdgeS001G036082P04AtanP5 : Rat := ((32836313110497891374550702603777632687325686711270769237370365998145092905227040804650598718536006462477849249 : Rat) / (1 * 2 ^ 400))
def q11EdgeS001G036082P04AtanP6 : Rat := ((262799942504016061368932190718261331963603480064742274818575061890999752208843010560135754572508551144934495793243268766227906398401 : Rat) / (1 * 2 ^ 480))
theorem q11EdgeS001G036082P04AtanH6_exact : hsum (-q11EdgeS001G036082P04AtanDown ^ 2) 6 0 = q11EdgeS001G036082P04AtanH6 := by
  have hBridge1 : q11EdgeS001G036082P04AtanDown = N3.frac (89461348207) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (89461348207 : Int) * (89461348207 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (8003332823014102114849 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS001G036082P04AtanDown * q11EdgeS001G036082P04AtanDown) = N3.frac (8003332823014102114849) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G036082P04AtanDown ^ 2) = (q11EdgeS001G036082P04AtanDown * q11EdgeS001G036082P04AtanDown) := pow_two q11EdgeS001G036082P04AtanDown
  have hBridge8 : (q11EdgeS001G036082P04AtanDown ^ 2) = N3.frac (8003332823014102114849) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G036082P04AtanDown ^ 2)) = N3.frac (-8003332823014102114849) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (8003332823014102114849) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G036082P04AtanH6 = N3.frac (0) (1) := rfl
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge15 : (0 : Rat) = q11EdgeS001G036082P04AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS001G036082P04AtanH5_exact : hsum (-q11EdgeS001G036082P04AtanDown ^ 2) 5 1 = q11EdgeS001G036082P04AtanH5 := by
  have hBridge1 : q11EdgeS001G036082P04AtanDown = N3.frac (89461348207) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (89461348207 : Int) * (89461348207 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (8003332823014102114849 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS001G036082P04AtanDown * q11EdgeS001G036082P04AtanDown) = N3.frac (8003332823014102114849) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G036082P04AtanDown ^ 2) = (q11EdgeS001G036082P04AtanDown * q11EdgeS001G036082P04AtanDown) := pow_two q11EdgeS001G036082P04AtanDown
  have hBridge8 : (q11EdgeS001G036082P04AtanDown ^ 2) = N3.frac (8003332823014102114849) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G036082P04AtanDown ^ 2)) = N3.frac (-8003332823014102114849) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (8003332823014102114849) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G036082P04AtanH5 = N3.frac (1) (11) := rfl
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G036082P04AtanH6 = N3.frac (0) (1) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (-8003332823014102114849 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS001G036082P04AtanDown ^ 2)) * q11EdgeS001G036082P04AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS001G036082P04AtanDown ^ 2)) * q11EdgeS001G036082P04AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS001G036082P04AtanDown ^ 2)) * q11EdgeS001G036082P04AtanH6)) = q11EdgeS001G036082P04AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G036082P04AtanDown ^ 2) 5 0 q11EdgeS001G036082P04AtanH6 q11EdgeS001G036082P04AtanH5 q11EdgeS001G036082P04AtanH6_exact hBridge33
private theorem root158SharedFracBridge_7edae33a463a411d : q11EdgeS001G036082P04AtanH4 = N3.frac (1202377638213981272975845) (((9 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS001G036082P04AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G036082P04AtanH4_exact : hsum (-q11EdgeS001G036082P04AtanDown ^ 2) 4 2 = q11EdgeS001G036082P04AtanH4 := by
  have hBridge1 : q11EdgeS001G036082P04AtanDown = N3.frac (89461348207) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (89461348207 : Int) * (89461348207 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (8003332823014102114849 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS001G036082P04AtanDown * q11EdgeS001G036082P04AtanDown) = N3.frac (8003332823014102114849) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G036082P04AtanDown ^ 2) = (q11EdgeS001G036082P04AtanDown * q11EdgeS001G036082P04AtanDown) := pow_two q11EdgeS001G036082P04AtanDown
  have hBridge8 : (q11EdgeS001G036082P04AtanDown ^ 2) = N3.frac (8003332823014102114849) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G036082P04AtanDown ^ 2)) = N3.frac (-8003332823014102114849) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (8003332823014102114849) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G036082P04AtanH4 = N3.frac (1202377638213981272975845) (((9 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_7edae33a463a411d
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G036082P04AtanH5 = N3.frac (1) (11) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt23 : (-8003332823014102114849 : Int) * (1 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (-727575711183100192259 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS001G036082P04AtanDown ^ 2)) * q11EdgeS001G036082P04AtanH5) = N3.frac (-727575711183100192259) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt27 : (((9 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 8)
  have hInt28 : ((1 : Int) * ((1 * 2 ^ 80 : Nat) : Int) + (-727575711183100192259 : Int) * 9) * (((9 * 2 ^ 80 : Nat) : Int) : Int) = (1202377638213981272975845 : Int) * 9 * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS001G036082P04AtanDown ^ 2)) * q11EdgeS001G036082P04AtanH5)) = N3.frac (1202377638213981272975845) (((9 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((9 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 8)
  have hInt31 : (((9 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 8)
  have hInt32 : (1202377638213981272975845 : Int) * ((9 * 2 ^ 80 : Nat) : Int) = (1202377638213981272975845 : Int) * ((9 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS001G036082P04AtanDown ^ 2)) * q11EdgeS001G036082P04AtanH5)) = q11EdgeS001G036082P04AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G036082P04AtanDown ^ 2) 4 1 q11EdgeS001G036082P04AtanH5 q11EdgeS001G036082P04AtanH4 q11EdgeS001G036082P04AtanH5_exact hBridge33
private theorem root158SharedFracBridge_da7f0fb943cee978 : q11EdgeS001G036082P04AtanH3 = N3.frac (13086153537055093343423737431677880847800043129949) (((63 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS001G036082P04AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G036082P04AtanH3_exact : hsum (-q11EdgeS001G036082P04AtanDown ^ 2) 3 3 = q11EdgeS001G036082P04AtanH3 := by
  have hBridge1 : q11EdgeS001G036082P04AtanDown = N3.frac (89461348207) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (89461348207 : Int) * (89461348207 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (8003332823014102114849 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS001G036082P04AtanDown * q11EdgeS001G036082P04AtanDown) = N3.frac (8003332823014102114849) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G036082P04AtanDown ^ 2) = (q11EdgeS001G036082P04AtanDown * q11EdgeS001G036082P04AtanDown) := pow_two q11EdgeS001G036082P04AtanDown
  have hBridge8 : (q11EdgeS001G036082P04AtanDown ^ 2) = N3.frac (8003332823014102114849) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G036082P04AtanDown ^ 2)) = N3.frac (-8003332823014102114849) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (8003332823014102114849) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G036082P04AtanH3 = N3.frac (13086153537055093343423737431677880847800043129949) (((63 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_da7f0fb943cee978
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G036082P04AtanH4 = N3.frac (1202377638213981272975845) (((9 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_7edae33a463a411d
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((9 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 8)
  have hInt22 : (((9 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 8)
  have hInt23 : (-8003332823014102114849 : Int) * (1202377638213981272975845 : Int) * (((9 * 2 ^ 160 : Nat) : Int) : Int) = (-9623028417576131487060866109809475586192822405 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((9 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS001G036082P04AtanDown ^ 2)) * q11EdgeS001G036082P04AtanH4) = N3.frac (-9623028417576131487060866109809475586192822405) (((9 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((9 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 8)
  have hInt27 : (((63 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 63 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 62)
  have hInt28 : ((1 : Int) * ((9 * 2 ^ 160 : Nat) : Int) + (-9623028417576131487060866109809475586192822405 : Int) * 7) * (((63 * 2 ^ 160 : Nat) : Int) : Int) = (13086153537055093343423737431677880847800043129949 : Int) * 7 * ((9 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS001G036082P04AtanDown ^ 2)) * q11EdgeS001G036082P04AtanH4)) = N3.frac (13086153537055093343423737431677880847800043129949) (((63 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((63 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 63 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 62)
  have hInt31 : (((63 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 63 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 62)
  have hInt32 : (13086153537055093343423737431677880847800043129949 : Int) * ((63 * 2 ^ 160 : Nat) : Int) = (13086153537055093343423737431677880847800043129949 : Int) * ((63 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS001G036082P04AtanDown ^ 2)) * q11EdgeS001G036082P04AtanH4)) = q11EdgeS001G036082P04AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G036082P04AtanDown ^ 2) 3 2 q11EdgeS001G036082P04AtanH4 q11EdgeS001G036082P04AtanH3 q11EdgeS001G036082P04AtanH4_exact hBridge33
private theorem root158SharedFracBridge_9ca36d01b637e946 : q11EdgeS001G036082P04AtanH2 = N3.frac (15826814410055376739281918072766373299092772575959695551870718172898211769) (((45 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS001G036082P04AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G036082P04AtanH2_exact : hsum (-q11EdgeS001G036082P04AtanDown ^ 2) 2 4 = q11EdgeS001G036082P04AtanH2 := by
  have hBridge1 : q11EdgeS001G036082P04AtanDown = N3.frac (89461348207) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (89461348207 : Int) * (89461348207 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (8003332823014102114849 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS001G036082P04AtanDown * q11EdgeS001G036082P04AtanDown) = N3.frac (8003332823014102114849) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G036082P04AtanDown ^ 2) = (q11EdgeS001G036082P04AtanDown * q11EdgeS001G036082P04AtanDown) := pow_two q11EdgeS001G036082P04AtanDown
  have hBridge8 : (q11EdgeS001G036082P04AtanDown ^ 2) = N3.frac (8003332823014102114849) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G036082P04AtanDown ^ 2)) = N3.frac (-8003332823014102114849) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (8003332823014102114849) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G036082P04AtanH2 = N3.frac (15826814410055376739281918072766373299092772575959695551870718172898211769) (((45 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_9ca36d01b637e946
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G036082P04AtanH3 = N3.frac (13086153537055093343423737431677880847800043129949) (((63 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_da7f0fb943cee978
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((63 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 63 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 62)
  have hInt22 : (((9 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 8)
  have hInt23 : (-8003332823014102114849 : Int) * (13086153537055093343423737431677880847800043129949 : Int) * (((9 * 2 ^ 240 : Nat) : Int) : Int) = (-14961834590016445393551886783978668670916499184175014244747527747073243 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((63 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS001G036082P04AtanDown ^ 2)) * q11EdgeS001G036082P04AtanH3) = N3.frac (-14961834590016445393551886783978668670916499184175014244747527747073243) (((9 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((9 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 8)
  have hInt27 : (((45 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 44)
  have hInt28 : ((1 : Int) * ((9 * 2 ^ 240 : Nat) : Int) + (-14961834590016445393551886783978668670916499184175014244747527747073243 : Int) * 5) * (((45 * 2 ^ 240 : Nat) : Int) : Int) = (15826814410055376739281918072766373299092772575959695551870718172898211769 : Int) * 5 * ((9 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS001G036082P04AtanDown ^ 2)) * q11EdgeS001G036082P04AtanH3)) = N3.frac (15826814410055376739281918072766373299092772575959695551870718172898211769) (((45 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((45 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 44)
  have hInt31 : (((45 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 44)
  have hInt32 : (15826814410055376739281918072766373299092772575959695551870718172898211769 : Int) * ((45 * 2 ^ 240 : Nat) : Int) = (15826814410055376739281918072766373299092772575959695551870718172898211769 : Int) * ((45 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS001G036082P04AtanDown ^ 2)) * q11EdgeS001G036082P04AtanH3)) = q11EdgeS001G036082P04AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G036082P04AtanDown ^ 2) 2 3 q11EdgeS001G036082P04AtanH3 q11EdgeS001G036082P04AtanH2 q11EdgeS001G036082P04AtanH3_exact hBridge33
private theorem root158SharedFracBridge_601485da88d9819a : q11EdgeS001G036082P04AtanH1 = N3.frac (31913138275561902466465695495077886384466816692335130043763878078324489484116291334435878142590759) (((45 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS001G036082P04AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G036082P04AtanH1_exact : hsum (-q11EdgeS001G036082P04AtanDown ^ 2) 1 5 = q11EdgeS001G036082P04AtanH1 := by
  have hBridge1 : q11EdgeS001G036082P04AtanDown = N3.frac (89461348207) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (89461348207 : Int) * (89461348207 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (8003332823014102114849 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS001G036082P04AtanDown * q11EdgeS001G036082P04AtanDown) = N3.frac (8003332823014102114849) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G036082P04AtanDown ^ 2) = (q11EdgeS001G036082P04AtanDown * q11EdgeS001G036082P04AtanDown) := pow_two q11EdgeS001G036082P04AtanDown
  have hBridge8 : (q11EdgeS001G036082P04AtanDown ^ 2) = N3.frac (8003332823014102114849) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G036082P04AtanDown ^ 2)) = N3.frac (-8003332823014102114849) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (8003332823014102114849) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G036082P04AtanH1 = N3.frac (31913138275561902466465695495077886384466816692335130043763878078324489484116291334435878142590759) (((45 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_601485da88d9819a
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G036082P04AtanH2 = N3.frac (15826814410055376739281918072766373299092772575959695551870718172898211769) (((45 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_9ca36d01b637e946
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((45 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 44)
  have hInt22 : (((45 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 44)
  have hInt23 : (-8003332823014102114849 : Int) * (15826814410055376739281918072766373299092772575959695551870718172898211769 : Int) * (((45 * 2 ^ 320 : Nat) : Int) : Int) = (-126667263251748769459630097465395334573751143014661505441746039008806402593316915908553161457881 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((45 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS001G036082P04AtanDown ^ 2)) * q11EdgeS001G036082P04AtanH2) = N3.frac (-126667263251748769459630097465395334573751143014661505441746039008806402593316915908553161457881) (((45 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((45 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 44)
  have hInt27 : (((45 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 44)
  have hInt28 : ((1 : Int) * ((45 * 2 ^ 320 : Nat) : Int) + (-126667263251748769459630097465395334573751143014661505441746039008806402593316915908553161457881 : Int) * 3) * (((45 * 2 ^ 320 : Nat) : Int) : Int) = (31913138275561902466465695495077886384466816692335130043763878078324489484116291334435878142590759 : Int) * 3 * ((45 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS001G036082P04AtanDown ^ 2)) * q11EdgeS001G036082P04AtanH2)) = N3.frac (31913138275561902466465695495077886384466816692335130043763878078324489484116291334435878142590759) (((45 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((45 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 44)
  have hInt31 : (((45 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 44)
  have hInt32 : (31913138275561902466465695495077886384466816692335130043763878078324489484116291334435878142590759 : Int) * ((45 * 2 ^ 320 : Nat) : Int) = (31913138275561902466465695495077886384466816692335130043763878078324489484116291334435878142590759 : Int) * ((45 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS001G036082P04AtanDown ^ 2)) * q11EdgeS001G036082P04AtanH2)) = q11EdgeS001G036082P04AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G036082P04AtanDown ^ 2) 1 4 q11EdgeS001G036082P04AtanH2 q11EdgeS001G036082P04AtanH1 q11EdgeS001G036082P04AtanH2_exact hBridge33
private theorem root158SharedFracBridge_59ba995940fcf727 : q11EdgeS001G036082P04AtanH0 = N3.frac (115945833046864694298997019190817663226185502355658974114165817432141243930620009341379925463177107360632267098091813121529) (((45 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS001G036082P04AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G036082P04AtanH0_exact : hsum (-q11EdgeS001G036082P04AtanDown ^ 2) 0 6 = q11EdgeS001G036082P04AtanH0 := by
  have hBridge1 : q11EdgeS001G036082P04AtanDown = N3.frac (89461348207) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (89461348207 : Int) * (89461348207 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (8003332823014102114849 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS001G036082P04AtanDown * q11EdgeS001G036082P04AtanDown) = N3.frac (8003332823014102114849) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G036082P04AtanDown ^ 2) = (q11EdgeS001G036082P04AtanDown * q11EdgeS001G036082P04AtanDown) := pow_two q11EdgeS001G036082P04AtanDown
  have hBridge8 : (q11EdgeS001G036082P04AtanDown ^ 2) = N3.frac (8003332823014102114849) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G036082P04AtanDown ^ 2)) = N3.frac (-8003332823014102114849) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (8003332823014102114849) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G036082P04AtanH0 = N3.frac (115945833046864694298997019190817663226185502355658974114165817432141243930620009341379925463177107360632267098091813121529) (((45 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_59ba995940fcf727
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G036082P04AtanH1 = N3.frac (31913138275561902466465695495077886384466816692335130043763878078324489484116291334435878142590759) (((45 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_601485da88d9819a
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((45 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 44)
  have hInt22 : (((45 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 44)
  have hInt23 : (-8003332823014102114849 : Int) * (31913138275561902466465695495077886384466816692335130043763878078324489484116291334435878142590759 : Int) * (((45 * 2 ^ 400 : Nat) : Int) : Int) = (-255411467046192235519343549317871118651258321656083963213853612187899060137844416954115434429095053983375640681824080391 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((45 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS001G036082P04AtanDown ^ 2)) * q11EdgeS001G036082P04AtanH1) = N3.frac (-255411467046192235519343549317871118651258321656083963213853612187899060137844416954115434429095053983375640681824080391) (((45 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((45 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 44)
  have hInt27 : (((45 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 44)
  have hInt28 : ((1 : Int) * ((45 * 2 ^ 400 : Nat) : Int) + (-255411467046192235519343549317871118651258321656083963213853612187899060137844416954115434429095053983375640681824080391 : Int) * 1) * (((45 * 2 ^ 400 : Nat) : Int) : Int) = (115945833046864694298997019190817663226185502355658974114165817432141243930620009341379925463177107360632267098091813121529 : Int) * 1 * ((45 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS001G036082P04AtanDown ^ 2)) * q11EdgeS001G036082P04AtanH1)) = N3.frac (115945833046864694298997019190817663226185502355658974114165817432141243930620009341379925463177107360632267098091813121529) (((45 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((45 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 44)
  have hInt31 : (((45 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 44)
  have hInt32 : (115945833046864694298997019190817663226185502355658974114165817432141243930620009341379925463177107360632267098091813121529 : Int) * ((45 * 2 ^ 400 : Nat) : Int) = (115945833046864694298997019190817663226185502355658974114165817432141243930620009341379925463177107360632267098091813121529 : Int) * ((45 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS001G036082P04AtanDown ^ 2)) * q11EdgeS001G036082P04AtanH1)) = q11EdgeS001G036082P04AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G036082P04AtanDown ^ 2) 0 5 q11EdgeS001G036082P04AtanH1 q11EdgeS001G036082P04AtanH0 q11EdgeS001G036082P04AtanH1_exact hBridge33
theorem q11EdgeS001G036082P04AtanP0_exact : (q11EdgeS001G036082P04AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS001G036082P04AtanP0 := by
  have hBridge1 : q11EdgeS001G036082P04AtanP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS001G036082P04AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_5971d52ea4ef2efd : q11EdgeS001G036082P04AtanP1 = N3.frac (8003332823014102114849) (((1 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS001G036082P04AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G036082P04AtanP1_exact : (q11EdgeS001G036082P04AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS001G036082P04AtanP1 := by
  have hBridge1 : q11EdgeS001G036082P04AtanP1 = N3.frac (8003332823014102114849) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_5971d52ea4ef2efd
  have hBridge2 : q11EdgeS001G036082P04AtanP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS001G036082P04AtanDown = N3.frac (89461348207) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (89461348207 : Int) * (89461348207 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (8003332823014102114849 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS001G036082P04AtanDown * q11EdgeS001G036082P04AtanDown) = N3.frac (8003332823014102114849) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G036082P04AtanDown ^ 2) = (q11EdgeS001G036082P04AtanDown * q11EdgeS001G036082P04AtanDown) := pow_two q11EdgeS001G036082P04AtanDown
  have hBridge10 : (q11EdgeS001G036082P04AtanDown ^ 2) = N3.frac (8003332823014102114849) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (8003332823014102114849 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (8003332823014102114849 : Int) * 1 * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G036082P04AtanP0 * (q11EdgeS001G036082P04AtanDown ^ 2)) = N3.frac (8003332823014102114849) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (8003332823014102114849 : Int) * ((1 * 2 ^ 80 : Nat) : Int) = (8003332823014102114849 : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G036082P04AtanP0 * (q11EdgeS001G036082P04AtanDown ^ 2)) = q11EdgeS001G036082P04AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G036082P04AtanDown ^ 2) 0 q11EdgeS001G036082P04AtanP0 q11EdgeS001G036082P04AtanP1 q11EdgeS001G036082P04AtanP0_exact hBridge19
private theorem root158SharedFracBridge_a5c481f3ee3d0145 : q11EdgeS001G036082P04AtanP2 = N3.frac (64053336275934877166289633647097214386292801) (((1 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS001G036082P04AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G036082P04AtanP2_exact : (q11EdgeS001G036082P04AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS001G036082P04AtanP2 := by
  have hBridge1 : q11EdgeS001G036082P04AtanP2 = N3.frac (64053336275934877166289633647097214386292801) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_a5c481f3ee3d0145
  have hBridge2 : q11EdgeS001G036082P04AtanP1 = N3.frac (8003332823014102114849) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_5971d52ea4ef2efd
  have hBridge3 : q11EdgeS001G036082P04AtanDown = N3.frac (89461348207) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (89461348207 : Int) * (89461348207 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (8003332823014102114849 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS001G036082P04AtanDown * q11EdgeS001G036082P04AtanDown) = N3.frac (8003332823014102114849) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G036082P04AtanDown ^ 2) = (q11EdgeS001G036082P04AtanDown * q11EdgeS001G036082P04AtanDown) := pow_two q11EdgeS001G036082P04AtanDown
  have hBridge10 : (q11EdgeS001G036082P04AtanDown ^ 2) = N3.frac (8003332823014102114849) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (8003332823014102114849 : Int) * (8003332823014102114849 : Int) * (((1 * 2 ^ 160 : Nat) : Int) : Int) = (64053336275934877166289633647097214386292801 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G036082P04AtanP1 * (q11EdgeS001G036082P04AtanDown ^ 2)) = N3.frac (64053336275934877166289633647097214386292801) (((1 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (64053336275934877166289633647097214386292801 : Int) * ((1 * 2 ^ 160 : Nat) : Int) = (64053336275934877166289633647097214386292801 : Int) * ((1 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G036082P04AtanP1 * (q11EdgeS001G036082P04AtanDown ^ 2)) = q11EdgeS001G036082P04AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G036082P04AtanDown ^ 2) 1 q11EdgeS001G036082P04AtanP1 q11EdgeS001G036082P04AtanP2 q11EdgeS001G036082P04AtanP1_exact hBridge19
private theorem root158SharedFracBridge_9a90ad8a07a493af : q11EdgeS001G036082P04AtanP3 = N3.frac (512640168640749474940063905685102058654574475184650699131043902049) (((1 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS001G036082P04AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G036082P04AtanP3_exact : (q11EdgeS001G036082P04AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS001G036082P04AtanP3 := by
  have hBridge1 : q11EdgeS001G036082P04AtanP3 = N3.frac (512640168640749474940063905685102058654574475184650699131043902049) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_9a90ad8a07a493af
  have hBridge2 : q11EdgeS001G036082P04AtanP2 = N3.frac (64053336275934877166289633647097214386292801) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_a5c481f3ee3d0145
  have hBridge3 : q11EdgeS001G036082P04AtanDown = N3.frac (89461348207) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (89461348207 : Int) * (89461348207 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (8003332823014102114849 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS001G036082P04AtanDown * q11EdgeS001G036082P04AtanDown) = N3.frac (8003332823014102114849) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G036082P04AtanDown ^ 2) = (q11EdgeS001G036082P04AtanDown * q11EdgeS001G036082P04AtanDown) := pow_two q11EdgeS001G036082P04AtanDown
  have hBridge10 : (q11EdgeS001G036082P04AtanDown ^ 2) = N3.frac (8003332823014102114849) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (64053336275934877166289633647097214386292801 : Int) * (8003332823014102114849 : Int) * (((1 * 2 ^ 240 : Nat) : Int) : Int) = (512640168640749474940063905685102058654574475184650699131043902049 : Int) * ((1 * 2 ^ 160 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G036082P04AtanP2 * (q11EdgeS001G036082P04AtanDown ^ 2)) = N3.frac (512640168640749474940063905685102058654574475184650699131043902049) (((1 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (512640168640749474940063905685102058654574475184650699131043902049 : Int) * ((1 * 2 ^ 240 : Nat) : Int) = (512640168640749474940063905685102058654574475184650699131043902049 : Int) * ((1 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G036082P04AtanP2 * (q11EdgeS001G036082P04AtanDown ^ 2)) = q11EdgeS001G036082P04AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G036082P04AtanDown ^ 2) 2 q11EdgeS001G036082P04AtanP2 q11EdgeS001G036082P04AtanP3 q11EdgeS001G036082P04AtanP2_exact hBridge19
private theorem root158SharedFracBridge_f0b0c86ec4399740 : q11EdgeS001G036082P04AtanP4 = N3.frac (4102829888077994878642211991404194836724397929602747069813659084163852779934956104425601) (((1 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS001G036082P04AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G036082P04AtanP4_exact : (q11EdgeS001G036082P04AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS001G036082P04AtanP4 := by
  have hBridge1 : q11EdgeS001G036082P04AtanP4 = N3.frac (4102829888077994878642211991404194836724397929602747069813659084163852779934956104425601) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_f0b0c86ec4399740
  have hBridge2 : q11EdgeS001G036082P04AtanP3 = N3.frac (512640168640749474940063905685102058654574475184650699131043902049) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_9a90ad8a07a493af
  have hBridge3 : q11EdgeS001G036082P04AtanDown = N3.frac (89461348207) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (89461348207 : Int) * (89461348207 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (8003332823014102114849 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS001G036082P04AtanDown * q11EdgeS001G036082P04AtanDown) = N3.frac (8003332823014102114849) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G036082P04AtanDown ^ 2) = (q11EdgeS001G036082P04AtanDown * q11EdgeS001G036082P04AtanDown) := pow_two q11EdgeS001G036082P04AtanDown
  have hBridge10 : (q11EdgeS001G036082P04AtanDown ^ 2) = N3.frac (8003332823014102114849) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (512640168640749474940063905685102058654574475184650699131043902049 : Int) * (8003332823014102114849 : Int) * (((1 * 2 ^ 320 : Nat) : Int) : Int) = (4102829888077994878642211991404194836724397929602747069813659084163852779934956104425601 : Int) * ((1 * 2 ^ 240 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G036082P04AtanP3 * (q11EdgeS001G036082P04AtanDown ^ 2)) = N3.frac (4102829888077994878642211991404194836724397929602747069813659084163852779934956104425601) (((1 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (4102829888077994878642211991404194836724397929602747069813659084163852779934956104425601 : Int) * ((1 * 2 ^ 320 : Nat) : Int) = (4102829888077994878642211991404194836724397929602747069813659084163852779934956104425601 : Int) * ((1 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G036082P04AtanP3 * (q11EdgeS001G036082P04AtanDown ^ 2)) = q11EdgeS001G036082P04AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G036082P04AtanDown ^ 2) 3 q11EdgeS001G036082P04AtanP3 q11EdgeS001G036082P04AtanP4 q11EdgeS001G036082P04AtanP3_exact hBridge19
private theorem root158SharedFracBridge_c16032e1e16a500f : q11EdgeS001G036082P04AtanP5 = N3.frac (32836313110497891374550702603777632687325686711270769237370365998145092905227040804650598718536006462477849249) (((1 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS001G036082P04AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G036082P04AtanP5_exact : (q11EdgeS001G036082P04AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS001G036082P04AtanP5 := by
  have hBridge1 : q11EdgeS001G036082P04AtanP5 = N3.frac (32836313110497891374550702603777632687325686711270769237370365998145092905227040804650598718536006462477849249) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_c16032e1e16a500f
  have hBridge2 : q11EdgeS001G036082P04AtanP4 = N3.frac (4102829888077994878642211991404194836724397929602747069813659084163852779934956104425601) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_f0b0c86ec4399740
  have hBridge3 : q11EdgeS001G036082P04AtanDown = N3.frac (89461348207) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (89461348207 : Int) * (89461348207 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (8003332823014102114849 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS001G036082P04AtanDown * q11EdgeS001G036082P04AtanDown) = N3.frac (8003332823014102114849) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G036082P04AtanDown ^ 2) = (q11EdgeS001G036082P04AtanDown * q11EdgeS001G036082P04AtanDown) := pow_two q11EdgeS001G036082P04AtanDown
  have hBridge10 : (q11EdgeS001G036082P04AtanDown ^ 2) = N3.frac (8003332823014102114849) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (4102829888077994878642211991404194836724397929602747069813659084163852779934956104425601 : Int) * (8003332823014102114849 : Int) * (((1 * 2 ^ 400 : Nat) : Int) : Int) = (32836313110497891374550702603777632687325686711270769237370365998145092905227040804650598718536006462477849249 : Int) * ((1 * 2 ^ 320 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G036082P04AtanP4 * (q11EdgeS001G036082P04AtanDown ^ 2)) = N3.frac (32836313110497891374550702603777632687325686711270769237370365998145092905227040804650598718536006462477849249) (((1 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (32836313110497891374550702603777632687325686711270769237370365998145092905227040804650598718536006462477849249 : Int) * ((1 * 2 ^ 400 : Nat) : Int) = (32836313110497891374550702603777632687325686711270769237370365998145092905227040804650598718536006462477849249 : Int) * ((1 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G036082P04AtanP4 * (q11EdgeS001G036082P04AtanDown ^ 2)) = q11EdgeS001G036082P04AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G036082P04AtanDown ^ 2) 4 q11EdgeS001G036082P04AtanP4 q11EdgeS001G036082P04AtanP5 q11EdgeS001G036082P04AtanP4_exact hBridge19
private theorem root158SharedFracBridge_c8aca3f14c6f90a2 : q11EdgeS001G036082P04AtanP6 = N3.frac (262799942504016061368932190718261331963603480064742274818575061890999752208843010560135754572508551144934495793243268766227906398401) (((1 * 2 ^ 480 : Nat) : Int)) := by simp only [q11EdgeS001G036082P04AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G036082P04AtanP6_exact : (q11EdgeS001G036082P04AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS001G036082P04AtanP6 := by
  have hBridge1 : q11EdgeS001G036082P04AtanP6 = N3.frac (262799942504016061368932190718261331963603480064742274818575061890999752208843010560135754572508551144934495793243268766227906398401) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_c8aca3f14c6f90a2
  have hBridge2 : q11EdgeS001G036082P04AtanP5 = N3.frac (32836313110497891374550702603777632687325686711270769237370365998145092905227040804650598718536006462477849249) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_c16032e1e16a500f
  have hBridge3 : q11EdgeS001G036082P04AtanDown = N3.frac (89461348207) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (89461348207 : Int) * (89461348207 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (8003332823014102114849 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS001G036082P04AtanDown * q11EdgeS001G036082P04AtanDown) = N3.frac (8003332823014102114849) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G036082P04AtanDown ^ 2) = (q11EdgeS001G036082P04AtanDown * q11EdgeS001G036082P04AtanDown) := pow_two q11EdgeS001G036082P04AtanDown
  have hBridge10 : (q11EdgeS001G036082P04AtanDown ^ 2) = N3.frac (8003332823014102114849) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (32836313110497891374550702603777632687325686711270769237370365998145092905227040804650598718536006462477849249 : Int) * (8003332823014102114849 : Int) * (((1 * 2 ^ 480 : Nat) : Int) : Int) = (262799942504016061368932190718261331963603480064742274818575061890999752208843010560135754572508551144934495793243268766227906398401 : Int) * ((1 * 2 ^ 400 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G036082P04AtanP5 * (q11EdgeS001G036082P04AtanDown ^ 2)) = N3.frac (262799942504016061368932190718261331963603480064742274818575061890999752208843010560135754572508551144934495793243268766227906398401) (((1 * 2 ^ 480 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (262799942504016061368932190718261331963603480064742274818575061890999752208843010560135754572508551144934495793243268766227906398401 : Int) * ((1 * 2 ^ 480 : Nat) : Int) = (262799942504016061368932190718261331963603480064742274818575061890999752208843010560135754572508551144934495793243268766227906398401 : Int) * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G036082P04AtanP5 * (q11EdgeS001G036082P04AtanDown ^ 2)) = q11EdgeS001G036082P04AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G036082P04AtanDown ^ 2) 5 q11EdgeS001G036082P04AtanP5 q11EdgeS001G036082P04AtanP6 q11EdgeS001G036082P04AtanP5_exact hBridge19
def q11EdgeS001G036082P04AtanSeries : QI := ⟨((163017260096852125826411214483547864776949274726118698528861604501636246561635644606660996970509890057704089716899309317153586419651516782079716744618685343549 : Rat) / (585 * 2 ^ 520)), ((163017260098680464667690931761338683361520782608922346201818862025128466587839192831294613400255977791453002689220919656670322172192399744033560907484476627139 : Rat) / (585 * 2 ^ 520))⟩
def q11EdgeS001G036082P04AtanShifted : QI := ⟨((163017260096852125826411214483547864776949274726118698528861604501636246561635644606660996970509890057704089716899309317153586419651516782079716744618685343549 : Rat) / (585 * 2 ^ 520)), ((163017260098680464667690931761338683361520782608922346201818862025128466587839192831294613400255977791453002689220919656670322172192399744033560907484476627139 : Rat) / (585 * 2 ^ 520))⟩
def q11EdgeS001G036082P04AtanPositive : QI := ⟨((57050102851923049458347953145832904445325001595764114965983140631786140868793873812402386026341292271002993692151660981036939321503137770924111962798026131075644909730031241 : Rat) / (11157989501953125 * 2 ^ 520)), ((57050102851957922254431775088271637265697250012692600555071843914141483813653244063746923252741003111418531649281883065581522291320316949483093573483667932436078288261978487 : Rat) / (11157989501953125 * 2 ^ 520))⟩
def q11EdgeS001G036082P04AtanValue : QI := ⟨((1637844114885 : Rat) / 1099511627776), ((1637844114887 : Rat) / 1099511627776)⟩
private theorem root158SharedFracBridge_5615cb381cbce1f8 : q11EdgeS001G036082P04AtanSeries.lo = N3.frac (163017260096852125826411214483547864776949274726118698528861604501636246561635644606660996970509890057704089716899309317153586419651516782079716744618685343549) (((585 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS001G036082P04AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_69b33945d575cf59 : q11EdgeS001G036082P04AtanSeries.hi = N3.frac (163017260098680464667690931761338683361520782608922346201818862025128466587839192831294613400255977791453002689220919656670322172192399744033560907484476627139) (((585 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS001G036082P04AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G036082P04AtanSeries_exact : atser q11EdgeS001G036082P04AtanRatio = q11EdgeS001G036082P04AtanSeries := by
  refine q11Atser082_exact q11EdgeS001G036082P04AtanRatio q11EdgeS001G036082P04AtanDown q11EdgeS001G036082P04AtanUp q11EdgeS001G036082P04AtanH0 q11EdgeS001G036082P04AtanP6 q11EdgeS001G036082P04AtanSeries
    q11EdgeS001G036082P04AtanDown_exact q11EdgeS001G036082P04AtanUp_exact q11EdgeS001G036082P04AtanH0_exact q11EdgeS001G036082P04AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G036082P04AtanDown = N3.frac (89461348207) (1099511627776) := rfl
  have hBridge5 : q11EdgeS001G036082P04AtanUp = N3.frac (5591334263) (68719476736) := rfl
  have hBridge6 : q11EdgeS001G036082P04AtanH0 = N3.frac (115945833046864694298997019190817663226185502355658974114165817432141243930620009341379925463177107360632267098091813121529) (((45 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_59ba995940fcf727
  have hBridge7 : q11EdgeS001G036082P04AtanP6 = N3.frac (262799942504016061368932190718261331963603480064742274818575061890999752208843010560135754572508551144934495793243268766227906398401) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_c8aca3f14c6f90a2
  have hInt8 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt9 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt10 : (0 : Int) * 1099511627776 ≤ (89461348207 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 89461348207 rfl
  have hBridge11 : (0 : Rat) ≤ q11EdgeS001G036082P04AtanDown := by simpa only [hBridge1, hBridge4] using N3.le hInt8 hInt9 hInt10
  have hInt12 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((45 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 44)
  have hInt14 : (((45 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 44)
  have hInt15 : (89461348207 : Int) * (115945833046864694298997019190817663226185502355658974114165817432141243930620009341379925463177107360632267098091813121529 : Int) * (((45 * 2 ^ 440 : Nat) : Int) : Int) = (10372670543356250166297180104684800346923840226614826240171787564633578416883322005090782245740992958100545970542221118921077477248503 : Int) * 1099511627776 * ((45 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS001G036082P04AtanDown * q11EdgeS001G036082P04AtanH0) = N3.frac (10372670543356250166297180104684800346923840226614826240171787564633578416883322005090782245740992958100545970542221118921077477248503) (((45 * 2 ^ 440 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hInt17 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt19 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (89461348207 : Int) * (262799942504016061368932190718261331963603480064742274818575061890999752208843010560135754572508551144934495793243268766227906398401 : Int) * (((1 * 2 ^ 520 : Nat) : Int) : Int) = (23510437165131360362046723805617710452419549980548891551257831363397304711706021952318482853001879923462053452365312744954402016227955129017007 : Int) * 1099511627776 * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge21 : (q11EdgeS001G036082P04AtanDown * q11EdgeS001G036082P04AtanP6) = N3.frac (23510437165131360362046723805617710452419549980548891551257831363397304711706021952318482853001879923462053452365312744954402016227955129017007) (((1 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt23 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt26 : (13 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (23510437165131360362046723805617710452419549980548891551257831363397304711706021952318482853001879923462053452365312744954402016227955129017007 : Int) * 1 * (((13 * 2 ^ 520 : Nat) : Int) : Int) = (23510437165131360362046723805617710452419549980548891551257831363397304711706021952318482853001879923462053452365312744954402016227955129017007 : Int) * ((1 * 2 ^ 520 : Nat) : Int) * (13 : Int) := rfl
  have hBridge28 : ((q11EdgeS001G036082P04AtanDown * q11EdgeS001G036082P04AtanP6) / (13 : Rat)) = N3.frac (23510437165131360362046723805617710452419549980548891551257831363397304711706021952318482853001879923462053452365312744954402016227955129017007) (((13 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge21 hBridge22).trans (N3.div hInt23 hInt26 hInt24 hInt25 hInt27)
  have hInt29 : (((45 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 44)
  have hInt30 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt31 : (((585 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 585 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 584)
  have hInt32 : ((10372670543356250166297180104684800346923840226614826240171787564633578416883322005090782245740992958100545970542221118921077477248503 : Int) * ((13 * 2 ^ 520 : Nat) : Int) - (23510437165131360362046723805617710452419549980548891551257831363397304711706021952318482853001879923462053452365312744954402016227955129017007 : Int) * ((45 * 2 ^ 440 : Nat) : Int)) * (((585 * 2 ^ 520 : Nat) : Int) : Int) = (163017260096852125826411214483547864776949274726118698528861604501636246561635644606660996970509890057704089716899309317153586419651516782079716744618685343549 : Int) * ((45 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge33 : ((q11EdgeS001G036082P04AtanDown * q11EdgeS001G036082P04AtanH0) - ((q11EdgeS001G036082P04AtanDown * q11EdgeS001G036082P04AtanP6) / (13 : Rat))) = N3.frac (163017260096852125826411214483547864776949274726118698528861604501636246561635644606660996970509890057704089716899309317153586419651516782079716744618685343549) (((585 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge28).trans (N3.sub hInt29 hInt30 hInt31 hInt32)
  have hInt34 : (((45 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 44)
  have hInt35 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt36 : (((585 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 585 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 584)
  have hInt37 : ((10372670543356250166297180104684800346923840226614826240171787564633578416883322005090782245740992958100545970542221118921077477248503 : Int) * ((13 * 2 ^ 520 : Nat) : Int) + (23510437165131360362046723805617710452419549980548891551257831363397304711706021952318482853001879923462053452365312744954402016227955129017007 : Int) * ((45 * 2 ^ 440 : Nat) : Int)) * (((585 * 2 ^ 520 : Nat) : Int) : Int) = (163017260096854241765756076305980448982091780320059416288359853901875859766458350364085050512485598721160859886092420901964299297798562678261177260580296874179 : Int) * ((45 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge38 : ((q11EdgeS001G036082P04AtanDown * q11EdgeS001G036082P04AtanH0) + ((q11EdgeS001G036082P04AtanDown * q11EdgeS001G036082P04AtanP6) / (13 : Rat))) = N3.frac (163017260096854241765756076305980448982091780320059416288359853901875859766458350364085050512485598721160859886092420901964299297798562678261177260580296874179) (((585 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge28).trans (N3.add hInt34 hInt35 hInt36 hInt37)
  have hInt39 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((5591334263 : Int) * 1099511627776 - (89461348207 : Int) * 68719476736) * (1099511627776 : Int) = (1 : Int) * 68719476736 * 1099511627776 := rfl
  have hBridge43 : (q11EdgeS001G036082P04AtanUp - q11EdgeS001G036082P04AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (((585 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 585 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 584)
  have hInt45 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (((585 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 585 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 584)
  have hInt47 : ((163017260096854241765756076305980448982091780320059416288359853901875859766458350364085050512485598721160859886092420901964299297798562678261177260580296874179 : Int) * 1099511627776 + (1 : Int) * ((585 * 2 ^ 520 : Nat) : Int)) * (((585 * 2 ^ 520 : Nat) : Int) : Int) = (163017260098680464667690931761338683361520782608922346201818862025128466587839192831294613400255977791453002689220919656670322172192399744033560907484476627139 : Int) * ((585 * 2 ^ 520 : Nat) : Int) * 1099511627776 := rfl
  have hBridge48 : (((q11EdgeS001G036082P04AtanDown * q11EdgeS001G036082P04AtanH0) + ((q11EdgeS001G036082P04AtanDown * q11EdgeS001G036082P04AtanP6) / (13 : Rat))) + (q11EdgeS001G036082P04AtanUp - q11EdgeS001G036082P04AtanDown)) = N3.frac (163017260098680464667690931761338683361520782608922346201818862025128466587839192831294613400255977791453002689220919656670322172192399744033560907484476627139) (((585 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge38 hBridge43).trans (N3.add hInt44 hInt45 hInt46 hInt47)
  have hInt49 : (2 : Nat) * 6 + 1 = 13 := rfl
  have hBridge50 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt49
  have hBridge51 : q11EdgeS001G036082P04AtanSeries.lo = N3.frac (163017260096852125826411214483547864776949274726118698528861604501636246561635644606660996970509890057704089716899309317153586419651516782079716744618685343549) (((585 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_5615cb381cbce1f8
  have hBridge52 : q11EdgeS001G036082P04AtanSeries.hi = N3.frac (163017260098680464667690931761338683361520782608922346201818862025128466587839192831294613400255977791453002689220919656670322172192399744033560907484476627139) (((585 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_69b33945d575cf59
  have hInt53 : (((585 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 585 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 584)
  have hInt54 : (((585 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 585 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 584)
  have hInt55 : (163017260096852125826411214483547864776949274726118698528861604501636246561635644606660996970509890057704089716899309317153586419651516782079716744618685343549 : Int) * ((585 * 2 ^ 520 : Nat) : Int) = (163017260096852125826411214483547864776949274726118698528861604501636246561635644606660996970509890057704089716899309317153586419651516782079716744618685343549 : Int) * ((585 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge56 : ((q11EdgeS001G036082P04AtanDown * q11EdgeS001G036082P04AtanH0) - ((q11EdgeS001G036082P04AtanDown * q11EdgeS001G036082P04AtanP6) / (13 : Rat))) = q11EdgeS001G036082P04AtanSeries.lo := by simpa only [hBridge33, hBridge51] using N3.eq hInt53 hInt54 hInt55
  have hInt57 : (((585 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 585 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 584)
  have hInt58 : (((585 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 585 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 584)
  have hInt59 : (163017260098680464667690931761338683361520782608922346201818862025128466587839192831294613400255977791453002689220919656670322172192399744033560907484476627139 : Int) * ((585 * 2 ^ 520 : Nat) : Int) = (163017260098680464667690931761338683361520782608922346201818862025128466587839192831294613400255977791453002689220919656670322172192399744033560907484476627139 : Int) * ((585 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge60 : (((q11EdgeS001G036082P04AtanDown * q11EdgeS001G036082P04AtanH0) + ((q11EdgeS001G036082P04AtanDown * q11EdgeS001G036082P04AtanP6) / (13 : Rat))) + (q11EdgeS001G036082P04AtanUp - q11EdgeS001G036082P04AtanDown)) = q11EdgeS001G036082P04AtanSeries.hi := by simpa only [hBridge48, hBridge52] using N3.eq hInt57 hInt58 hInt59
  simp only [q11QIFields082, q11AtserFinish082, abs_of_nonneg hBridge11, nAtan, hBridge50]
  exact ⟨hBridge56, hBridge60⟩
private theorem root158SharedFracBridge_26586e0cb93aaa8e : q11EdgeS001G036082P04AtanShifted.lo = N3.frac (163017260096852125826411214483547864776949274726118698528861604501636246561635644606660996970509890057704089716899309317153586419651516782079716744618685343549) (((585 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS001G036082P04AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_4fc0eca5094f1819 : q11EdgeS001G036082P04AtanShifted.hi = N3.frac (163017260098680464667690931761338683361520782608922346201818862025128466587839192831294613400255977791453002689220919656670322172192399744033560907484476627139) (((585 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS001G036082P04AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G036082P04AtanShifted_exact : atanS q11EdgeS001G036082P04AtanReduced = q11EdgeS001G036082P04AtanShifted := by
  refine q11AtanS082_exact q11EdgeS001G036082P04AtanReduced q11EdgeS001G036082P04AtanRatio q11EdgeS001G036082P04AtanIndex q11EdgeS001G036082P04AtanSeries q11EdgeS001G036082P04AtanShifted
    q11EdgeS001G036082P04AtanIndex_exact q11EdgeS001G036082P04AtanRatio_exact q11EdgeS001G036082P04AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G036082P04AtanSeries.lo = N3.frac (163017260096852125826411214483547864776949274726118698528861604501636246561635644606660996970509890057704089716899309317153586419651516782079716744618685343549) (((585 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_5615cb381cbce1f8
  have hBridge5 : q11EdgeS001G036082P04AtanSeries.hi = N3.frac (163017260098680464667690931761338683361520782608922346201818862025128466587839192831294613400255977791453002689220919656670322172192399744033560907484476627139) (((585 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_69b33945d575cf59
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (((585 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 585 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 584)
  have hInt8 : (((585 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 585 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 584)
  have hInt9 : ((0 : Int) * ((585 * 2 ^ 520 : Nat) : Int) + (163017260096852125826411214483547864776949274726118698528861604501636246561635644606660996970509890057704089716899309317153586419651516782079716744618685343549 : Int) * 1) * (((585 * 2 ^ 520 : Nat) : Int) : Int) = (163017260096852125826411214483547864776949274726118698528861604501636246561635644606660996970509890057704089716899309317153586419651516782079716744618685343549 : Int) * 1 * ((585 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge10 : ((0 : Rat) + q11EdgeS001G036082P04AtanSeries.lo) = N3.frac (163017260096852125826411214483547864776949274726118698528861604501636246561635644606660996970509890057704089716899309317153586419651516782079716744618685343549) (((585 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge4).trans (N3.add hInt6 hInt7 hInt8 hInt9)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((585 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 585 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 584)
  have hInt13 : (((585 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 585 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 584)
  have hInt14 : ((0 : Int) * ((585 * 2 ^ 520 : Nat) : Int) + (163017260098680464667690931761338683361520782608922346201818862025128466587839192831294613400255977791453002689220919656670322172192399744033560907484476627139 : Int) * 1) * (((585 * 2 ^ 520 : Nat) : Int) : Int) = (163017260098680464667690931761338683361520782608922346201818862025128466587839192831294613400255977791453002689220919656670322172192399744033560907484476627139 : Int) * 1 * ((585 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge15 : ((0 : Rat) + q11EdgeS001G036082P04AtanSeries.hi) = N3.frac (163017260098680464667690931761338683361520782608922346201818862025128466587839192831294613400255977791453002689220919656670322172192399744033560907484476627139) (((585 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge5).trans (N3.add hInt11 hInt12 hInt13 hInt14)
  have hBridge16 : q11EdgeS001G036082P04AtanShifted.lo = N3.frac (163017260096852125826411214483547864776949274726118698528861604501636246561635644606660996970509890057704089716899309317153586419651516782079716744618685343549) (((585 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_26586e0cb93aaa8e
  have hBridge17 : q11EdgeS001G036082P04AtanShifted.hi = N3.frac (163017260098680464667690931761338683361520782608922346201818862025128466587839192831294613400255977791453002689220919656670322172192399744033560907484476627139) (((585 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_4fc0eca5094f1819
  have hInt18 : (((585 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 585 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 584)
  have hInt19 : (((585 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 585 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 584)
  have hInt20 : (163017260096852125826411214483547864776949274726118698528861604501636246561635644606660996970509890057704089716899309317153586419651516782079716744618685343549 : Int) * ((585 * 2 ^ 520 : Nat) : Int) = (163017260096852125826411214483547864776949274726118698528861604501636246561635644606660996970509890057704089716899309317153586419651516782079716744618685343549 : Int) * ((585 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge21 : ((0 : Rat) + q11EdgeS001G036082P04AtanSeries.lo) = q11EdgeS001G036082P04AtanShifted.lo := by simpa only [hBridge10, hBridge16] using N3.eq hInt18 hInt19 hInt20
  have hInt22 : (((585 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 585 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 584)
  have hInt23 : (((585 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 585 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 584)
  have hInt24 : (163017260098680464667690931761338683361520782608922346201818862025128466587839192831294613400255977791453002689220919656670322172192399744033560907484476627139 : Int) * ((585 * 2 ^ 520 : Nat) : Int) = (163017260098680464667690931761338683361520782608922346201818862025128466587839192831294613400255977791453002689220919656670322172192399744033560907484476627139 : Int) * ((585 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge25 : ((0 : Rat) + q11EdgeS001G036082P04AtanSeries.hi) = q11EdgeS001G036082P04AtanShifted.hi := by simpa only [hBridge15, hBridge17] using N3.eq hInt22 hInt23 hInt24
  simp only [q11QIFields082, q11EdgeS001G036082P04AtanIndex, atTab, add, pt]
  exact ⟨hBridge21, hBridge25⟩
private theorem root158SharedFracBridge_10d74704b5044e2d : q11EdgeS001G036082P04AtanPositive.lo = N3.frac (57050102851923049458347953145832904445325001595764114965983140631786140868793873812402386026341292271002993692151660981036939321503137770924111962798026131075644909730031241) (((11157989501953125 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS001G036082P04AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_eee1d696c44014bf : q11EdgeS001G036082P04AtanPositive.hi = N3.frac (57050102851957922254431775088271637265697250012692600555071843914141483813653244063746923252741003111418531649281883065581522291320316949483093573483667932436078288261978487) (((11157989501953125 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS001G036082P04AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G036082P04AtanPositive_exact : atanP q11EdgeS001G036082P04AtanMagnitude = q11EdgeS001G036082P04AtanPositive := by
  refine q11AtanP082_exact q11EdgeS001G036082P04AtanMagnitude q11EdgeS001G036082P04AtanReduced q11EdgeS001G036082P04AtanShifted q11EdgeS001G036082P04AtanPositive
    q11EdgeS001G036082P04AtanReduced_exact q11EdgeS001G036082P04AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G036082P04AtanMagnitude = N3.frac (32290893149650535731) (2627336321875000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (2627336321875000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2627336321874999999 rfl
  have hInt7 : (1 : Int) * 2627336321875000000 < (32290893149650535731 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 29663556827775535730 rfl
  have hBridge8 : (1 : Rat) < q11EdgeS001G036082P04AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS001G036082P04AtanShifted.lo = N3.frac (163017260096852125826411214483547864776949274726118698528861604501636246561635644606660996970509890057704089716899309317153586419651516782079716744618685343549) (((585 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_26586e0cb93aaa8e
  have hBridge24 : q11EdgeS001G036082P04AtanShifted.hi = N3.frac (163017260098680464667690931761338683361520782608922346201818862025128466587839192831294613400255977791453002689220919656670322172192399744033560907484476627139) (((585 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_4fc0eca5094f1819
  have hInt25 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (((585 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 585 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 584)
  have hInt32 : (((11157989501953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11157989501953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 11157989501953124)
  have hInt33 : ((157079632679489661923 : Int) * ((585 * 2 ^ 520 : Nat) : Int) - (163017260098680464667690931761338683361520782608922346201818862025128466587839192831294613400255977791453002689220919656670322172192399744033560907484476627139 : Int) * 100000000000000000000) * (((11157989501953125 * 2 ^ 520 : Nat) : Int) : Int) = (57050102851923049458347953145832904445325001595764114965983140631786140868793873812402386026341292271002993692151660981036939321503137770924111962798026131075644909730031241 : Int) * 100000000000000000000 * ((585 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS001G036082P04AtanShifted.hi) = N3.frac (57050102851923049458347953145832904445325001595764114965983140631786140868793873812402386026341292271002993692151660981036939321503137770924111962798026131075644909730031241) (((11157989501953125 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (((585 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 585 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 584)
  have hInt42 : (((11157989501953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11157989501953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 11157989501953124)
  have hInt43 : ((314159265358979323847 : Int) * ((585 * 2 ^ 520 : Nat) : Int) - (163017260096852125826411214483547864776949274726118698528861604501636246561635644606660996970509890057704089716899309317153586419651516782079716744618685343549 : Int) * 200000000000000000000) * (((11157989501953125 * 2 ^ 520 : Nat) : Int) : Int) = (57050102851957922254431775088271637265697250012692600555071843914141483813653244063746923252741003111418531649281883065581522291320316949483093573483667932436078288261978487 : Int) * 200000000000000000000 * ((585 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS001G036082P04AtanShifted.lo) = N3.frac (57050102851957922254431775088271637265697250012692600555071843914141483813653244063746923252741003111418531649281883065581522291320316949483093573483667932436078288261978487) (((11157989501953125 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS001G036082P04AtanPositive.lo = N3.frac (57050102851923049458347953145832904445325001595764114965983140631786140868793873812402386026341292271002993692151660981036939321503137770924111962798026131075644909730031241) (((11157989501953125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_10d74704b5044e2d
  have hBridge46 : q11EdgeS001G036082P04AtanPositive.hi = N3.frac (57050102851957922254431775088271637265697250012692600555071843914141483813653244063746923252741003111418531649281883065581522291320316949483093573483667932436078288261978487) (((11157989501953125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_eee1d696c44014bf
  have hInt47 : (((11157989501953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11157989501953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 11157989501953124)
  have hInt48 : (((11157989501953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11157989501953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 11157989501953124)
  have hInt49 : (57050102851923049458347953145832904445325001595764114965983140631786140868793873812402386026341292271002993692151660981036939321503137770924111962798026131075644909730031241 : Int) * ((11157989501953125 * 2 ^ 520 : Nat) : Int) = (57050102851923049458347953145832904445325001595764114965983140631786140868793873812402386026341292271002993692151660981036939321503137770924111962798026131075644909730031241 : Int) * ((11157989501953125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS001G036082P04AtanShifted.hi) = q11EdgeS001G036082P04AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((11157989501953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11157989501953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 11157989501953124)
  have hInt52 : (((11157989501953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11157989501953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 11157989501953124)
  have hInt53 : (57050102851957922254431775088271637265697250012692600555071843914141483813653244063746923252741003111418531649281883065581522291320316949483093573483667932436078288261978487 : Int) * ((11157989501953125 * 2 ^ 520 : Nat) : Int) = (57050102851957922254431775088271637265697250012692600555071843914141483813653244063746923252741003111418531649281883065581522291320316949483093573483667932436078288261978487 : Int) * ((11157989501953125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS001G036082P04AtanShifted.lo) = q11EdgeS001G036082P04AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS001G036082P04AtanValue_exact : atanI q11EdgeS001G036082P04AtanArgument = q11EdgeS001G036082P04AtanValue := by
  refine q11AtanI082_exact q11EdgeS001G036082P04AtanArgument q11EdgeS001G036082P04AtanMagnitude q11EdgeS001G036082P04AtanPositive q11EdgeS001G036082P04AtanValue
    q11EdgeS001G036082P04AtanMagnitude_exact q11EdgeS001G036082P04AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G036082P04AtanArgument = N3.frac (32290893149650535731) (2627336321875000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (2627336321875000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2627336321874999999 rfl
  have hInt7 : (0 : Int) * 2627336321875000000 ≤ (32290893149650535731 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 32290893149650535731 rfl
  have hBridge8 : (0 : Rat) ≤ q11EdgeS001G036082P04AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS001G036082P04AtanPositive.lo = N3.frac (57050102851923049458347953145832904445325001595764114965983140631786140868793873812402386026341292271002993692151660981036939321503137770924111962798026131075644909730031241) (((11157989501953125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_10d74704b5044e2d
  have hBridge10 : q11EdgeS001G036082P04AtanPositive.hi = N3.frac (57050102851957922254431775088271637265697250012692600555071843914141483813653244063746923252741003111418531649281883065581522291320316949483093573483667932436078288261978487) (((11157989501953125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_eee1d696c44014bf
  have hInt11 : 0 < ((11157989501953125 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 11157989501953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 11157989501953124)
  have hInt12 : (1637844114885 : Int) * ((11157989501953125 * 2 ^ 520 : Nat) : Int) ≤ (57050102851923049458347953145832904445325001595764114965983140631786140868793873812402386026341292271002993692151660981036939321503137770924111962798026131075644909730031241 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 14547696593658668540969354929601909189536852105674399099020864218287835345817268267851793468078767300049426761947742949311492103632026472252568740063280486235230503243350016 rfl
  have hInt13 : (57050102851923049458347953145832904445325001595764114965983140631786140868793873812402386026341292271002993692151660981036939321503137770924111962798026131075644909730031241 : Int) * 1099511627776 < ((1637844114885 : Int)+1) * ((11157989501953125 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 23750973518726191338184964523281000891397859833029458937933644788436930072117424024282466612134311338615947442344709881496349797954832626471375032732418713764769496756649983 rfl
  have hBridge14 : (rdn q11EdgeS001G036082P04AtanPositive.lo) = N3.frac (1637844114885) 1099511627776 := root129_rdn_cert (1637844114885 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((11157989501953125 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 11157989501953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 11157989501953124)
  have hInt16 : ((1637844114887 : Int)-1) * ((11157989501953125 * 2 ^ 520 : Nat) : Int) < (57050102851957922254431775088271637265697250012692600555071843914141483813653244063746923252741003111418531649281883065581522291320316949483093573483667932436078288261978487 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 14592071268497390731972333954965270262680444408448951497663615764606666389984954379891839548866796148348242339653602905278605948085596163348957412346536596699720171663654911 rfl
  have hInt17 : (57050102851957922254431775088271637265697250012692600555071843914141483813653244063746923252741003111418531649281883065581522291320316949483093573483667932436078288261978487 : Int) * 1099511627776 ≤ (1637844114887 : Int) * ((11157989501953125 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 23706598843887469147181985497917639818254267530254906539290893242118099027949737912242420531346282490317131864638849925529235953501262935374986360449162603300279828336345088 rfl
  have hBridge18 : (rup q11EdgeS001G036082P04AtanPositive.hi) = N3.frac (1637844114887) 1099511627776 := root129_rup_cert (1637844114887 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS001G036082P04AtanValue.lo = N3.frac (1637844114885) (1099511627776) := rfl
  have hBridge20 : q11EdgeS001G036082P04AtanValue.hi = N3.frac (1637844114887) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1637844114885 : Int) * 1099511627776 = (1637844114885 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn q11EdgeS001G036082P04AtanPositive.lo) = q11EdgeS001G036082P04AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1637844114887 : Int) * 1099511627776 = (1637844114887 : Int) * 1099511627776 := rfl
  have hBridge28 : (rup q11EdgeS001G036082P04AtanPositive.hi) = q11EdgeS001G036082P04AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS001G036082P04 : EV := ⟨⟨((-85183032653 : Rat) / 137438953472), ((-681464259821 : Rat) / 1099511627776)⟩, ⟨((276320457551 : Rat) / 549755813888), ((552640915953 : Rat) / 1099511627776)⟩, ⟨((1637844114885 : Rat) / 1099511627776), ((1637844114887 : Rat) / 1099511627776)⟩⟩
theorem q11EdgeS001G036082P04AtU_exact : edge q11EdgeS001G036082P04U q11EdgeS001G036082Y = q11EdgeS001G036082P04 := by
  refine q11Edge082_exact q11EdgeS001G036082P04U q11EdgeS001G036082Y q11EdgeS001G036082P04LogArgument q11EdgeS001G036082P04AtanArgument q11EdgeS001G036082P04LogValue q11EdgeS001G036082P04AtanValue q11EdgeS001G036082P04
    q11EdgeS001G036082P04LogArgument_exact q11EdgeS001G036082P04AtanArgument_exact q11EdgeS001G036082P04LogValue_exact q11EdgeS001G036082P04AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G036082P04U = N3.frac (32290893149650535731) (19598645412518845000) := rfl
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
  have hInt18 : (0 : Int) * 19598645412518845000 ≤ (32290893149650535731 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 32290893149650535731 rfl
  have hBridge19 : (0 : Rat) ≤ q11EdgeS001G036082P04U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt21 : 0 < (3919729082503769 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 3919729082503768 rfl
  have hInt22 : (0 : Int) * 3919729082503769 ≤ (525467264375000 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 525467264375000 rfl
  have hBridge23 : (0 : Rat) ≤ q11EdgeS001G036082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS001G036082P04LogValue.lo = N3.frac (276320457551) (274877906944) := rfl
  have hBridge25 : q11EdgeS001G036082P04LogValue.hi = N3.frac (552640915953) (549755813888) := rfl
  have hInt26 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) * (276320457551 : Int) * (549755813888 : Int) = (276320457551 : Int) * 2 * 274877906944 := rfl
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS001G036082P04LogValue.lo) = N3.frac (276320457551) (549755813888) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1 : Int) * (552640915953 : Int) * (1099511627776 : Int) = (552640915953 : Int) * 2 * 549755813888 := rfl
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS001G036082P04LogValue.hi) = N3.frac (552640915953) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS001G036082P04AtanValue.lo = N3.frac (1637844114885) (1099511627776) := rfl
  have hBridge37 : q11EdgeS001G036082P04AtanValue.hi = N3.frac (1637844114887) (1099511627776) := rfl
  have hInt38 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : ((276320457551 : Int) * 1 - (1 : Int) * 549755813888) * (549755813888 : Int) = (-273435356337 : Int) * 549755813888 * 1 := rfl
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G036082P04LogValue.lo) - (1 : Rat)) = N3.frac (-273435356337) (549755813888) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (19598645412518845000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt44 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (10774469259861615137112719360000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (32290893149650535731 : Int) * (-273435356337 : Int) * (10774469259861615137112719360000 : Int) = (-8829471874814686504628935777347 : Int) * 19598645412518845000 * 549755813888 := rfl
  have hBridge47 : (q11EdgeS001G036082P04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G036082P04LogValue.lo) - (1 : Rat))) = N3.frac (-8829471874814686504628935777347) (10774469259861615137112719360000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (3919729082503769 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt50 : (538723462993080756855635968 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (525467264375000 : Int) * (1637844114885 : Int) * (538723462993080756855635968 : Int) = (107579183315164270965234375 : Int) * 3919729082503769 * 1099511627776 := rfl
  have hBridge52 : (q11EdgeS001G036082Y * q11EdgeS001G036082P04AtanValue.lo) = N3.frac (107579183315164270965234375) (538723462993080756855635968) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (10774469259861615137112719360000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (538723462993080756855635968 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt55 : (10774469259861615137112719360000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt56 : ((-8829471874814686504628935777347 : Int) * 538723462993080756855635968 + (107579183315164270965234375 : Int) * 10774469259861615137112719360000) * (10774469259861615137112719360000 : Int) = (-6677888208511401085324248277347 : Int) * 10774469259861615137112719360000 * 538723462993080756855635968 := rfl
  have hBridge57 : ((q11EdgeS001G036082P04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G036082P04LogValue.lo) - (1 : Rat))) + (q11EdgeS001G036082Y * q11EdgeS001G036082P04AtanValue.lo)) = N3.frac (-6677888208511401085324248277347) (10774469259861615137112719360000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt59 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt60 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt61 : ((552640915953 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (-546870711823 : Int) * 1099511627776 * 1 := rfl
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G036082P04LogValue.hi) - (1 : Rat)) = N3.frac (-546870711823) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (19598645412518845000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt64 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt65 : (21548938519723230274225438720000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt66 : (32290893149650535731 : Int) * (-546870711823 : Int) * (21548938519723230274225438720000 : Int) = (-17658943722149822938905265647613 : Int) * 19598645412518845000 * 1099511627776 := rfl
  have hBridge67 : (q11EdgeS001G036082P04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G036082P04LogValue.hi) - (1 : Rat))) = N3.frac (-17658943722149822938905265647613) (21548938519723230274225438720000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (3919729082503769 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : (538723462993080756855635968 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt71 : (525467264375000 : Int) * (1637844114887 : Int) * (538723462993080756855635968 : Int) = (107579183315295637781328125 : Int) * 3919729082503769 * 1099511627776 := rfl
  have hBridge72 : (q11EdgeS001G036082Y * q11EdgeS001G036082P04AtanValue.hi) = N3.frac (107579183315295637781328125) (538723462993080756855635968) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (21548938519723230274225438720000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (538723462993080756855635968 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (21548938519723230274225438720000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : ((-17658943722149822938905265647613 : Int) * 538723462993080756855635968 + (107579183315295637781328125 : Int) * 21548938519723230274225438720000) * (21548938519723230274225438720000 : Int) = (-13355776389537997427652140647613 : Int) * 21548938519723230274225438720000 * 538723462993080756855635968 := rfl
  have hBridge77 : ((q11EdgeS001G036082P04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G036082P04LogValue.hi) - (1 : Rat))) + (q11EdgeS001G036082Y * q11EdgeS001G036082P04AtanValue.hi)) = N3.frac (-13355776389537997427652140647613) (21548938519723230274225438720000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (10774469259861615137112719360000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt79 : (-681464261224 : Int) * 10774469259861615137112719360000 ≤ (-6677888208511401085324248277347 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 5766530708657474886678219849728 rfl
  have hInt80 : (-6677888208511401085324248277347 : Int) * 1099511627776 < ((-681464261224 : Int)+1) * 10774469259861615137112719360000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 5007938551204140250434499510271 rfl
  have hBridge81 : (rdn ((q11EdgeS001G036082P04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G036082P04LogValue.lo) - (1 : Rat))) + (q11EdgeS001G036082Y * q11EdgeS001G036082P04AtanValue.lo))) = N3.frac (-681464261224) 1099511627776 := root129_rdn_cert (-681464261224 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (21548938519723230274225438720000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt83 : ((-681464259821 : Int)-1) * 21548938519723230274225438720000 < (-13355776389537997427652140647613 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 19783658842794724340154668941311 rfl
  have hInt84 : (-13355776389537997427652140647613 : Int) * 1099511627776 ≤ (-681464259821 : Int) * 21548938519723230274225438720000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1765279676928505934070769778688 rfl
  have hBridge85 : (rup ((q11EdgeS001G036082P04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G036082P04LogValue.hi) - (1 : Rat))) + (q11EdgeS001G036082Y * q11EdgeS001G036082P04AtanValue.hi))) = N3.frac (-681464259821) 1099511627776 := root129_rup_cert (-681464259821 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS001G036082P04.g.lo = N3.frac (-85183032653) (137438953472) := rfl
  have hInt87 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (-681464261224 : Int) * 137438953472 = (-85183032653 : Int) * 1099511627776 := rfl
  have hBridge90 : (rdn ((q11EdgeS001G036082P04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G036082P04LogValue.lo) - (1 : Rat))) + (q11EdgeS001G036082Y * q11EdgeS001G036082P04AtanValue.lo))) = q11EdgeS001G036082P04.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS001G036082P04.g.hi = N3.frac (-681464259821) (1099511627776) := rfl
  have hInt92 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (-681464259821 : Int) * 1099511627776 = (-681464259821 : Int) * 1099511627776 := rfl
  have hBridge95 : (rup ((q11EdgeS001G036082P04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G036082P04LogValue.hi) - (1 : Rat))) + (q11EdgeS001G036082Y * q11EdgeS001G036082P04AtanValue.hi))) = q11EdgeS001G036082P04.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS001G036082P04.l.lo = N3.frac (276320457551) (549755813888) := rfl
  have hInt97 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (276320457551 : Int) * 549755813888 = (276320457551 : Int) * 549755813888 := rfl
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS001G036082P04LogValue.lo) = q11EdgeS001G036082P04.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS001G036082P04.l.hi = N3.frac (552640915953) (1099511627776) := rfl
  have hInt102 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (552640915953 : Int) * 1099511627776 = (552640915953 : Int) * 1099511627776 := rfl
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS001G036082P04LogValue.hi) = q11EdgeS001G036082P04.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS001G036082P04.a.lo = N3.frac (1637844114885) (1099511627776) := rfl
  have hInt107 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (1637844114885 : Int) * 1099511627776 = (1637844114885 : Int) * 1099511627776 := rfl
  have hBridge110 : q11EdgeS001G036082P04AtanValue.lo = q11EdgeS001G036082P04.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS001G036082P04.a.hi = N3.frac (1637844114887) (1099511627776) := rfl
  have hInt112 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt113 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt114 : (1637844114887 : Int) * 1099511627776 = (1637844114887 : Int) * 1099511627776 := rfl
  have hBridge115 : q11EdgeS001G036082P04AtanValue.hi = q11EdgeS001G036082P04.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS001G036082P04_exact : edge (q11EdgeS001G036082X - pinnedEdge 4) q11EdgeS001G036082Y = q11EdgeS001G036082P04 := by
  rw [q11EdgeS001G036082P04U_exact]
  exact q11EdgeS001G036082P04AtU_exact

end Li2Lean.P0.Q11Data
end
